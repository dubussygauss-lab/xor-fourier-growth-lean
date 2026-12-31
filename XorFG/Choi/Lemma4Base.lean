import XorFG.Choi.Lemma5

/-!
# Lemma 4 of Choi, part 0: Euclidean norms, flattenings and bilinear bounds

Infrastructure for `Lemma4*.lean`:
* `frob` calculus (triangle inequality, scaling, reindexing);
* `glue`, `sum_split`: a sum over `σ → Fin n` is a double sum over the two sides of a split;
* `OpLe`: bilinear bound for a matrix on two finite index types; `flat_iff_op` identifies
  `FlatLe` with `OpLe` of the glued matrix;
* the block-diagonal lemma `opLe_block` (equalities across a split are free);
* the two join lemmas `opLe_joinA`, `opLe_joinB` used by the expansion-tree induction;
* `Bdd A P l`: Frobenius bound `P √l`, all nonempty proper flattenings `P`, all slices `P`.
-/

noncomputable section

open Finset

namespace XorFG.Choi.L4

variable {n : ℕ}

/-! ## 1. Euclidean norms -/

section Frob

variable {β : Type*} [Fintype β]

lemma frob_nn (M : β → ℝ) : 0 ≤ frob M := Real.sqrt_nonneg _

lemma frob_sq (M : β → ℝ) : frob M ^ 2 = ∑ t, M t ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma frob_le_of_sq (M : β → ℝ) {P : ℝ} (hP : 0 ≤ P) (h : ∑ t, M t ^ 2 ≤ P ^ 2) : frob M ≤ P := by
  calc frob M ≤ Real.sqrt (P ^ 2) := Real.sqrt_le_sqrt h
    _ = P := Real.sqrt_sq hP

lemma sum_sq_le_of_frob (M : β → ℝ) {P : ℝ} (h : frob M ≤ P) : ∑ t, M t ^ 2 ≤ P ^ 2 := by
  rw [← frob_sq]
  exact pow_le_pow_left₀ (frob_nn M) h 2

lemma frob_add_le (M N : β → ℝ) : frob (fun t => M t + N t) ≤ frob M + frob N := by
  refine frob_le_of_sq _ (add_nonneg (frob_nn _) (frob_nn _)) ?_
  have h1 := abs_sum_mul_le_frob M N
  have h2 : ∑ t, (M t + N t) ^ 2 = ∑ t, M t ^ 2 + 2 * ∑ t, M t * N t + ∑ t, N t ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h2, ← frob_sq M, ← frob_sq N]
  nlinarith [le_abs_self (∑ t, M t * N t)]

lemma frob_smul (c : ℝ) (M : β → ℝ) : frob (fun t => c * M t) = |c| * frob M := by
  unfold frob
  have : ∑ t, (c * M t) ^ 2 = c ^ 2 * ∑ t, M t ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma frob_neg (M : β → ℝ) : frob (fun t => - M t) = frob M := by
  have := frob_smul (-1) M
  simp only [neg_one_mul, abs_neg, abs_one, one_mul] at this
  exact this

lemma frob_sum_le {ι : Type*} (s : Finset ι) (M : ι → β → ℝ) :
    frob (fun t => ∑ j ∈ s, M j t) ≤ ∑ j ∈ s, frob (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    unfold frob
    simp
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact (frob_add_le _ _).trans (add_le_add le_rfl ih)

lemma frob_le_of_abs {M N : β → ℝ} (h : ∀ t, |M t| ≤ |N t|) : frob M ≤ frob N := by
  unfold frob
  refine Real.sqrt_le_sqrt (sum_le_sum fun t _ => ?_)
  rw [← sq_abs (M t), ← sq_abs (N t)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h t) 2

lemma frob_equiv {γ : Type*} [Fintype γ] (e : γ ≃ β) (M : β → ℝ) :
    frob (fun t => M (e t)) = frob M := by
  unfold frob
  rw [e.sum_comp (fun t => M t ^ 2)]

lemma frob_prod {γ : Type*} [Fintype γ] (M : β → ℝ) (N : γ → ℝ) :
    frob (fun p : β × γ => M p.1 * N p.2) = frob M * frob N := by
  unfold frob
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type, sum_mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Frob

/-- From `x² ≤ D x y` with `x, y, D ≥ 0` deduce `x ≤ D y`. -/
lemma le_of_sq_le_mul {x y D : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D) (hy : 0 ≤ y)
    (h : x ^ 2 ≤ D * x * y) : x ≤ D * y := by
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hD hy
  · by_contra hc
    push Not at hc
    have : D * y * x < x * x := mul_lt_mul_of_pos_right hc hpos
    nlinarith

/-! ## 2. Matrices on two finite index types -/

section Op

variable {R C : Type*} [Fintype R] [Fintype C]

/-- Bilinear bound `|uᵀ M v| ≤ D ‖u‖ ‖v‖`. -/
def OpLe (M : R → C → ℝ) (D : ℝ) : Prop :=
  ∀ (u : R → ℝ) (v : C → ℝ), |∑ r, ∑ c, M r c * u r * v c| ≤ D * frob u * frob v

lemma OpLe.mono {M : R → C → ℝ} {D D' : ℝ} (h : OpLe M D) (hD : D ≤ D') : OpLe M D' := by
  intro u v
  refine (h u v).trans ?_
  have := mul_nonneg (frob_nn u) (frob_nn v)
  nlinarith

/-- Duality: `‖M v‖ ≤ D ‖v‖`. -/
lemma OpLe.apply {M : R → C → ℝ} {D : ℝ} (h : OpLe M D) (hD : 0 ≤ D) (v : C → ℝ) :
    ∑ r, (∑ c, M r c * v c) ^ 2 ≤ D ^ 2 * ∑ c, v c ^ 2 := by
  set w : R → ℝ := fun r => ∑ c, M r c * v c with hw
  have e : ∑ r, ∑ c, M r c * w r * v c = frob w ^ 2 := by
    rw [frob_sq]
    refine sum_congr rfl fun r _ => ?_
    rw [sq]
    nth_rewrite 2 [hw]
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by ring
  have h1 := h w v
  rw [e, abs_of_nonneg (sq_nonneg _)] at h1
  have h2 := le_of_sq_le_mul (frob_nn w) hD (frob_nn v) h1
  have h3 : frob w ^ 2 ≤ (D * frob v) ^ 2 := pow_le_pow_left₀ (frob_nn w) h2 2
  rw [frob_sq, mul_pow, frob_sq] at h3
  exact h3

lemma OpLe.transpose {M : R → C → ℝ} {D : ℝ} (h : OpLe M D) : OpLe (fun c r => M r c) D := by
  intro v u
  have := h u v
  rw [sum_comm] at this
  calc |∑ c, ∑ r, M r c * v c * u r| = |∑ c, ∑ r, M r c * u r * v c| := by
        congr 1; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ D * frob u * frob v := this
    _ = D * frob v * frob u := by ring

lemma OpLe.reindex {R' C' : Type*} [Fintype R'] [Fintype C'] {M : R → C → ℝ} {D : ℝ}
    (h : OpLe M D) (f : R' ≃ R) (g : C' ≃ C) : OpLe (fun r c => M (f r) (g c)) D := by
  intro u v
  have := h (fun r => u (f.symm r)) (fun c => v (g.symm c))
  rw [frob_equiv f.symm u, frob_equiv g.symm v] at this
  rw [← f.sum_comp] at this
  simp_rw [← g.sum_comp (fun c => M (f _) c * u (f.symm (f _)) * v (g.symm c))] at this
  simpa only [Equiv.symm_apply_apply] using this

lemma OpLe.rowcol {M : R → C → ℝ} {D : ℝ} (h : OpLe M D) (ρ : R → ℝ) (γ : C → ℝ)
    (hρ : ∀ r, |ρ r| ≤ 1) (hγ : ∀ c, |γ c| ≤ 1) (hD : 0 ≤ D) :
    OpLe (fun r c => ρ r * γ c * M r c) D := by
  intro u v
  have h1 := h (fun r => ρ r * u r) (fun c => γ c * v c)
  have hu : frob (fun r => ρ r * u r) ≤ frob u :=
    frob_le_of_abs fun r => by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hρ r)
  have hv : frob (fun c => γ c * v c) ≤ frob v :=
    frob_le_of_abs fun c => by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hγ c)
  calc |∑ r, ∑ c, ρ r * γ c * M r c * u r * v c|
      = |∑ r, ∑ c, M r c * (ρ r * u r) * (γ c * v c)| := by
        congr 1; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ D * frob (fun r => ρ r * u r) * frob (fun c => γ c * v c) := h1
    _ ≤ D * frob u * frob v := by
        have := frob_nn (fun r => ρ r * u r)
        have := frob_nn (fun c => γ c * v c)
        have := frob_nn u
        have := frob_nn v
        have := mul_le_mul hu hv (frob_nn _) (frob_nn u)
        nlinarith

/-- A matrix is bounded by its Frobenius norm. -/
lemma opLe_frob (M : R → C → ℝ) : OpLe M (frob (fun p : R × C => M p.1 p.2)) := by
  intro u v
  have h := abs_sum_mul_le_frob (fun p : R × C => M p.1 p.2) (fun p : R × C => u p.1 * v p.2)
  rw [frob_prod, Fintype.sum_prod_type] at h
  calc |∑ r, ∑ c, M r c * u r * v c| = |∑ r, ∑ c, M r c * (u r * v c)| := by
        congr 1; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- Cauchy–Schwarz for nested sums of products of square roots. -/
lemma sum_sqrt_mul_le {κ : Type*} [Fintype κ] (a b : κ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) :
    ∑ k, Real.sqrt (a k) * Real.sqrt (b k) ≤ Real.sqrt (∑ k, a k) * Real.sqrt (∑ k, b k) := by
  have h := abs_sum_mul_le_frob (fun k => Real.sqrt (a k)) (fun k => Real.sqrt (b k))
  unfold frob at h
  simp only [Real.sq_sqrt (ha _), Real.sq_sqrt (hb _)] at h
  exact (le_abs_self _).trans h

/-- Block-diagonal matrices: equalities across a split are free. -/
lemma opLe_block {κ : Type*} [Fintype κ] [DecidableEq κ] (M : R → C → ℝ) (ρ : R → κ)
    (γ : C → κ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ k, OpLe (fun r c => if ρ r = k ∧ γ c = k then M r c else 0) D) :
    OpLe (fun r c => if ρ r = γ c then M r c else 0) D := by
  intro u v
  set uk : κ → R → ℝ := fun k r => if ρ r = k then u r else 0
  set vk : κ → C → ℝ := fun k c => if γ c = k then v c else 0
  set F : κ → R → C → ℝ := fun k r c =>
    (if ρ r = k ∧ γ c = k then M r c else 0) * uk k r * vk k c with hF
  have e1 : ∑ r, ∑ c, (if ρ r = γ c then M r c else 0) * u r * v c = ∑ r, ∑ c, ∑ k, F k r c := by
    refine sum_congr rfl fun r _ => sum_congr rfl fun c _ => ?_
    rw [sum_eq_single (ρ r)]
    · simp only [hF, uk, vk]
      by_cases hc : ρ r = γ c
      · simp [hc]
      · simp [hc, Ne.symm hc]
    · intro k _ hk
      simp only [hF, uk]
      simp [Ne.symm hk]
    · simp
  have e : ∑ r, ∑ c, (if ρ r = γ c then M r c else 0) * u r * v c = ∑ k, ∑ r, ∑ c, F k r c := by
    rw [e1, show (∑ r, ∑ c, ∑ k, F k r c) = ∑ r, ∑ k, ∑ c, F k r c from
      sum_congr rfl fun r _ => sum_comm, sum_comm]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ k, |∑ r, ∑ c, (if ρ r = k ∧ γ c = k then M r c else 0) * uk k r * vk k c|
      ≤ D * (Real.sqrt (∑ r, uk k r ^ 2) * Real.sqrt (∑ c, vk k c ^ 2)) := by
    intro k
    have := h k (uk k) (vk k)
    unfold frob at this
    linarith
  refine (sum_le_sum fun k _ => hb k).trans ?_
  rw [← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD
  refine (sum_sqrt_mul_le _ _ (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)).trans (le_of_eq ?_)
  unfold frob
  congr 2
  · rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_eq_single (ρ r)]
    · simp [uk]
    · intro k _ hk; simp [uk, Ne.symm hk]
    · simp
  · rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_eq_single (γ c)]
    · simp [vk]
    · intro k _ hk; simp [vk, Ne.symm hk]
    · simp

/-- Restricting a bounded matrix to a block keeps the bound. -/
lemma OpLe.restrict {M : R → C → ℝ} {D : ℝ} (h : OpLe M D) (pr : R → Prop) (pc : C → Prop)
    [DecidablePred pr] [DecidablePred pc] (hD : 0 ≤ D) :
    OpLe (fun r c => if pr r ∧ pc c then M r c else 0) D := by
  have := h.rowcol (fun r => if pr r then 1 else 0) (fun c => if pc c then 1 else 0)
    (fun r => by split_ifs <;> simp) (fun c => by split_ifs <;> simp) hD
  intro u v
  have h2 := this u v
  calc |∑ r, ∑ c, (if pr r ∧ pc c then M r c else 0) * u r * v c|
      = |∑ r, ∑ c, (if pr r then (1 : ℝ) else 0) * (if pc c then 1 else 0) * M r c * u r * v c| := by
        congr 1
        refine sum_congr rfl fun r _ => sum_congr rfl fun c _ => ?_
        by_cases h1 : pr r <;> by_cases h2 : pc c <;> simp [h1, h2]
    _ ≤ _ := h2

end Op

/-! ## 3. The two join lemmas on product index types -/

section Join

variable {R0 C0 R1 C1 κ : Type*} [Fintype R0] [Fintype C0] [Fintype R1] [Fintype C1]
  [Fintype κ] [DecidableEq κ]

/-- Join with the shared slot a row of one child and a column of the other (block diagonal). -/
lemma opLe_joinA (M0 : R0 → C0 → ℝ) (M1 : R1 → C1 → ℝ) (α : R0 → κ) (β : C1 → κ)
    {P0 P1 : ℝ} (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1)
    (h0 : ∀ k, ∑ r, ∑ c, (if α r = k then M0 r c ^ 2 else 0) ≤ P0 ^ 2)
    (h1 : ∀ k, ∑ r, ∑ c, (if β c = k then M1 r c ^ 2 else 0) ≤ P1 ^ 2) :
    OpLe (fun (r : R0 × R1) (c : C0 × C1) =>
      if α r.1 = β c.2 then M0 r.1 c.1 * M1 r.2 c.2 else 0) (P0 * P1) := by
  refine opLe_block (fun (r : R0 × R1) (c : C0 × C1) => M0 r.1 c.1 * M1 r.2 c.2)
    (fun r => α r.1) (fun c => β c.2) (mul_nonneg hP0 hP1) fun k => ?_
  refine (opLe_frob _).mono ?_
  refine frob_le_of_sq _ (mul_nonneg hP0 hP1) ?_
  have e : ∑ p : (R0 × R1) × (C0 × C1),
      (if α p.1.1 = k ∧ β p.2.2 = k then M0 p.1.1 p.2.1 * M1 p.1.2 p.2.2 else 0) ^ 2 =
      (∑ r, ∑ c, (if α r = k then M0 r c ^ 2 else 0)) *
        (∑ r, ∑ c, (if β c = k then M1 r c ^ 2 else 0)) := by
    rw [Fintype.sum_prod_type, sum_mul_sum]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun r0 _ => sum_congr rfl fun r1 _ => ?_
    rw [sum_mul_sum]
    refine sum_congr rfl fun c0 _ => sum_congr rfl fun c1 _ => ?_
    by_cases ha : α r0 = k <;> by_cases hb : β c1 = k <;> simp [ha, hb, mul_pow]
  rw [e, mul_pow]
  exact mul_le_mul (h0 k) (h1 k) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs <;> positivity) (sq_nonneg _)

/-- Join with both shared slots rows; child 0 is bounded as a matrix, child 1 by slices. -/
lemma opLe_joinB (M0 : R0 → C0 → ℝ) (M1 : R1 → C1 → ℝ) (α : R0 → κ) (β : R1 → κ)
    {P0 P1 : ℝ} (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1) (h0 : OpLe M0 P0)
    (h1 : ∀ k, ∑ r, ∑ c, (if β r = k then M1 r c ^ 2 else 0) ≤ P1 ^ 2) :
    OpLe (fun (r : R0 × R1) (c : C0 × C1) =>
      if α r.1 = β r.2 then M0 r.1 c.1 * M1 r.2 c.2 else 0) (P0 * P1) := by
  intro u v
  set y : R0 → C1 → ℝ := fun r0 c1 =>
    ∑ r1, (if α r0 = β r1 then M1 r1 c1 else 0) * u (r0, r1) with hy
  set z : R0 → C1 → ℝ := fun r0 c1 => ∑ c0, M0 r0 c0 * v (c0, c1) with hz
  have e : ∑ r : R0 × R1, ∑ c : C0 × C1,
      (if α r.1 = β r.2 then M0 r.1 c.1 * M1 r.2 c.2 else 0) * u r * v c =
      ∑ p : R0 × C1, y p.1 p.2 * z p.1 p.2 := by
    simp only [Fintype.sum_prod_type, hy, hz, sum_mul_sum]
    refine sum_congr rfl fun r0 _ => ?_
    rw [show (∑ r1, ∑ c0, ∑ c1, (if α r0 = β r1 then M0 r0 c0 * M1 r1 c1 else 0) *
        u (r0, r1) * v (c0, c1)) = ∑ r1, ∑ c1, ∑ c0,
        (if α r0 = β r1 then M0 r0 c0 * M1 r1 c1 else 0) * u (r0, r1) * v (c0, c1) from
      sum_congr rfl fun r1 _ => sum_comm, sum_comm]
    refine sum_congr rfl fun c1 _ => sum_congr rfl fun r1 _ => sum_congr rfl fun c0 _ => ?_
    split_ifs <;> ring
  rw [e]
  refine (abs_sum_mul_le_frob (fun p : R0 × C1 => y p.1 p.2) (fun p => z p.1 p.2)).trans ?_
  have hz2 : ∑ p : R0 × C1, z p.1 p.2 ^ 2 ≤ P0 ^ 2 * frob v ^ 2 := by
    have e1 : ∑ p : R0 × C1, z p.1 p.2 ^ 2 = ∑ c1, ∑ r0, z r0 c1 ^ 2 := by
      rw [Fintype.sum_prod_type, sum_comm]
    have e2 : frob v ^ 2 = ∑ c1, ∑ c0, v (c0, c1) ^ 2 := by
      rw [frob_sq, Fintype.sum_prod_type_right]
    rw [e1, e2, mul_sum]
    refine sum_le_sum fun c1 _ => ?_
    exact h0.apply hP0 (fun c0 => v (c0, c1))
  have hy2 : ∑ p : R0 × C1, y p.1 p.2 ^ 2 ≤ P1 ^ 2 * frob u ^ 2 := by
    have e1 : ∑ p : R0 × C1, y p.1 p.2 ^ 2 = ∑ r0, ∑ c1, y r0 c1 ^ 2 := Fintype.sum_prod_type _
    have e2 : frob u ^ 2 = ∑ r0, ∑ r1, u (r0, r1) ^ 2 := by
      rw [frob_sq, Fintype.sum_prod_type]
    rw [e1, e2, mul_sum]
    refine sum_le_sum fun r0 _ => ?_
    have hcs : ∀ c1, y r0 c1 ^ 2 ≤ (∑ r1, (if β r1 = α r0 then M1 r1 c1 ^ 2 else 0)) *
        ∑ r1, u (r0, r1) ^ 2 := by
      intro c1
      have := Finset.sum_mul_sq_le_sq_mul_sq univ
        (fun r1 => if α r0 = β r1 then M1 r1 c1 else 0) (fun r1 => u (r0, r1))
      refine this.trans (le_of_eq ?_)
      congr 1
      refine sum_congr rfl fun r1 _ => ?_
      by_cases h : α r0 = β r1
      · simp [h]
      · simp [h, Ne.symm h]
    refine (sum_le_sum fun c1 _ => hcs c1).trans ?_
    rw [← sum_mul, sum_comm]
    exact mul_le_mul_of_nonneg_right (h1 (α r0)) (sum_nonneg fun _ _ => sq_nonneg _)
  have hy3 := frob_le_of_sq _ (mul_nonneg hP1 (frob_nn u)) (by rw [mul_pow]; exact hy2)
  have hz3 := frob_le_of_sq _ (mul_nonneg hP0 (frob_nn v)) (by rw [mul_pow]; exact hz2)
  calc frob (fun p : R0 × C1 => y p.1 p.2) * frob (fun p : R0 × C1 => z p.1 p.2)
      ≤ (P1 * frob u) * (P0 * frob v) :=
        mul_le_mul hy3 hz3 (frob_nn _) (mul_nonneg hP1 (frob_nn u))
    _ = P0 * P1 * frob u * frob v := by ring

end Join

/-! ## 4. Tensors, splits and the predicate `Bdd` -/

section Tensor

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The tuple with prescribed values on `U` and on `Uᶜ`. -/
def glue (U : Finset σ) (r : U → Fin n) (c : (Uᶜ : Finset σ) → Fin n) : σ → Fin n :=
  fun q => if h : q ∈ U then r ⟨q, h⟩ else c ⟨q, mem_compl.2 h⟩

lemma glue_restr (U : Finset σ) (t : σ → Fin n) :
    glue U (fun q => t q) (fun q => t q) = t := by
  funext q; unfold glue; split_ifs <;> rfl

lemma restr_glue_left (U : Finset σ) (r : U → Fin n) (c : (Uᶜ : Finset σ) → Fin n) :
    (fun q : U => glue U r c q) = r := by
  funext q; simp [glue, q.2]

lemma restr_glue_right (U : Finset σ) (r : U → Fin n) (c : (Uᶜ : Finset σ) → Fin n) :
    (fun q : (Uᶜ : Finset σ) => glue U r c q) = c := by
  funext q
  have : q.1 ∉ U := mem_compl.1 q.2
  simp [glue, this]

lemma glue_of_mem (U : Finset σ) (r : U → Fin n) (c : (Uᶜ : Finset σ) → Fin n) {q : σ}
    (h : q ∈ U) : glue U r c q = r ⟨q, h⟩ := by simp [glue, h]

lemma glue_of_not_mem (U : Finset σ) (r : U → Fin n) (c : (Uᶜ : Finset σ) → Fin n) {q : σ}
    (h : q ∉ U) : glue U r c q = c ⟨q, mem_compl.2 h⟩ := by simp [glue, h]

/-- `σ → Fin n` is the product of the functions on the two sides of a split. -/
def splitEquiv (U : Finset σ) : (σ → Fin n) ≃ (U → Fin n) × ((Uᶜ : Finset σ) → Fin n) where
  toFun t := (fun q => t q, fun q => t q)
  invFun p := glue U p.1 p.2
  left_inv t := glue_restr U t
  right_inv p := by
    ext1
    · exact restr_glue_left U p.1 p.2
    · exact restr_glue_right U p.1 p.2

lemma sum_split (U : Finset σ) (F : (σ → Fin n) → ℝ) :
    ∑ t, F t = ∑ r : U → Fin n, ∑ c : (Uᶜ : Finset σ) → Fin n, F (glue U r c) := by
  rw [← (splitEquiv U).symm.sum_comp, Fintype.sum_prod_type]; rfl

lemma flat_iff_op (A : (σ → Fin n) → ℝ) (U : Finset σ) (D : ℝ) :
    FlatLe A U D ↔ OpLe (fun r c => A (glue U r c)) D := by
  unfold FlatLe OpLe
  refine forall_congr' fun u => forall_congr' fun v => ?_
  rw [sum_split U]
  simp only [restr_glue_left, restr_glue_right]

lemma flat_mono {A : (σ → Fin n) → ℝ} {U : Finset σ} {D D' : ℝ} (h : FlatLe A U D)
    (hD : D ≤ D') : FlatLe A U D' := by
  rw [flat_iff_op] at h ⊢; exact h.mono hD

lemma flat_congr {A B : (σ → Fin n) → ℝ} {U : Finset σ} {D : ℝ} (h : FlatLe A U D)
    (hAB : ∀ t, A t = B t) : FlatLe B U D := by
  have : A = B := funext hAB
  rwa [← this]

lemma flat_add {A B : (σ → Fin n) → ℝ} {U : Finset σ} {D D' : ℝ} (hA : FlatLe A U D)
    (hB : FlatLe B U D') : FlatLe (fun t => A t + B t) U (D + D') := by
  intro u v
  have e : ∑ t : σ → Fin n, (A t + B t) * u (fun a => t a) * v (fun a => t a) =
      ∑ t : σ → Fin n, A t * u (fun a => t a) * v (fun a => t a) +
        ∑ t : σ → Fin n, B t * u (fun a => t a) * v (fun a => t a) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := hA u v
  have := hB u v
  linarith

lemma flat_smul {A : (σ → Fin n) → ℝ} {U : Finset σ} {D : ℝ} (hA : FlatLe A U D) (c : ℝ) :
    FlatLe (fun t => c * A t) U (|c| * D) := by
  intro u v
  have e : ∑ t : σ → Fin n, (c * A t) * u (fun a => t a) * v (fun a => t a) =
      c * ∑ t : σ → Fin n, A t * u (fun a => t a) * v (fun a => t a) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e, abs_mul]
  have := mul_le_mul_of_nonneg_left (hA u v) (abs_nonneg c)
  linarith

lemma flat_zero (U : Finset σ) : FlatLe (fun _ : σ → Fin n => (0 : ℝ)) U 0 := by
  intro u v; simp

lemma flat_sum {ι : Type*} (s : Finset ι) (A : ι → (σ → Fin n) → ℝ) (U : Finset σ)
    (D : ι → ℝ) (h : ∀ j ∈ s, FlatLe (A j) U (D j)) :
    FlatLe (fun t => ∑ j ∈ s, A j t) U (∑ j ∈ s, D j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using flat_zero (n := n) U
  | insert j s hj ih =>
    simp only [sum_insert hj]
    exact flat_add (h j (mem_insert_self j s)) (ih fun k hk => h k (mem_insert_of_mem hk))

lemma flat_le_frob (A : (σ → Fin n) → ℝ) (U : Finset σ) : FlatLe A U (frob A) := by
  rw [flat_iff_op]
  have := opLe_frob (fun r c => A (glue U r c))
  have e : frob (fun p : (U → Fin n) × ((Uᶜ : Finset σ) → Fin n) => A (glue U p.1 p.2))
      = frob A := frob_equiv (splitEquiv U).symm A
  rwa [e] at this

/-- Zero-padded slice. -/
def slc (A : (σ → Fin n) → ℝ) (a : σ) (i : Fin n) : (σ → Fin n) → ℝ :=
  fun t => if t a = i then A t else 0

/-- A bound for the singleton flattening bounds the slices. -/
lemma slice_of_flat {A : (σ → Fin n) → ℝ} {a : σ} {D : ℝ} (h : FlatLe A {a} D) (hD : 0 ≤ D)
    (i : Fin n) : frob (slc A a i) ≤ D := by
  rw [flat_iff_op] at h
  set r0 : ({a} : Finset σ) → Fin n := fun _ => i
  have hr : ∀ r : ({a} : Finset σ) → Fin n, r ⟨a, mem_singleton_self a⟩ = i ↔ r = r0 := by
    intro r
    constructor
    · intro hri
      funext q
      have : q = ⟨a, mem_singleton_self a⟩ := Subtype.ext (mem_singleton.1 q.2)
      rw [this, hri]
    · rintro rfl; rfl
  have e : ∑ t, slc A a i t ^ 2 = ∑ c, A (glue {a} r0 c) ^ 2 := by
    rw [sum_split {a}, sum_eq_single r0]
    · refine sum_congr rfl fun c _ => ?_
      simp [slc, glue_of_mem {a} r0 c (mem_singleton_self a), r0]
    · intro r _ hr0
      refine sum_eq_zero fun c _ => ?_
      have : ¬ glue {a} r c a = i := by
        rw [glue_of_mem {a} r c (mem_singleton_self a)]
        exact fun h' => hr0 ((hr r).1 h')
      simp [slc, this]
    · simp
  have h2 := h.transpose.apply hD (fun r => if r = r0 then 1 else 0)
  have e2 : ∀ c, ∑ r, A (glue {a} r c) * (if r = r0 then (1 : ℝ) else 0) = A (glue {a} r0 c) := by
    intro c; rw [sum_eq_single r0] <;> simp_all
  simp only [e2] at h2
  rw [sum_eq_single r0 (fun b _ hb => by simp [hb]) (by simp)] at h2
  simp only [ite_true, one_pow, mul_one] at h2
  refine frob_le_of_sq _ hD ?_
  rw [e]; exact h2

/-- Euclidean norm bound `P √l`, all nonempty proper flattenings `P`, all slices `P`. -/
structure Bdd (A : (σ → Fin n) → ℝ) (P l : ℝ) : Prop where
  fr : frob A ≤ P * Real.sqrt l
  fl : ∀ U : Finset σ, U.Nonempty → U ≠ univ → FlatLe A U P
  sl : ∀ (a : σ) (i : Fin n), frob (slc A a i) ≤ P

lemma Bdd.mono {A : (σ → Fin n) → ℝ} {P P' l : ℝ} (h : Bdd A P l) (hP : P ≤ P') : Bdd A P' l where
  fr := h.fr.trans (mul_le_mul_of_nonneg_right hP (Real.sqrt_nonneg _))
  fl U h1 h2 := flat_mono (h.fl U h1 h2) hP
  sl a i := (h.sl a i).trans hP

lemma Bdd.congr {A B : (σ → Fin n) → ℝ} {P l : ℝ} (h : Bdd A P l) (hAB : ∀ t, A t = B t) :
    Bdd B P l := by
  have : A = B := funext hAB
  rwa [← this]

lemma Bdd.smul {A : (σ → Fin n) → ℝ} {P l : ℝ} (h : Bdd A P l) (c : ℝ) :
    Bdd (fun t => c * A t) (|c| * P) l where
  fr := by
    rw [frob_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.fr (abs_nonneg c)
  fl U h1 h2 := flat_smul (h.fl U h1 h2) c
  sl a i := by
    have e : slc (fun t => c * A t) a i = fun t => c * slc A a i t := by
      funext t; simp only [slc]; split_ifs <;> simp
    rw [e, frob_smul]
    exact mul_le_mul_of_nonneg_left (h.sl a i) (abs_nonneg c)

lemma Bdd.sum {ι : Type*} (s : Finset ι) (A : ι → (σ → Fin n) → ℝ) (P : ι → ℝ) {l : ℝ}
    (h : ∀ j ∈ s, Bdd (A j) (P j) l) : Bdd (fun t => ∑ j ∈ s, A j t) (∑ j ∈ s, P j) l where
  fr := by
    refine (frob_sum_le s A).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun j hj => (h j hj).fr
  fl U h1 h2 := flat_sum s A U P fun j hj => (h j hj).fl U h1 h2
  sl a i := by
    have e : slc (fun t => ∑ j ∈ s, A j t) a i = fun t => ∑ j ∈ s, slc (A j) a i t := by
      funext t; simp only [slc]; split_ifs <;> simp
    rw [e]
    exact (frob_sum_le s _).trans (sum_le_sum fun j hj => (h j hj).sl a i)

end Tensor

end XorFG.Choi.L4
