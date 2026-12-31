import XorFG.Choi.Lemma4Base

/-!
# Lemma 4 of Choi, part 1: the binary join and reindexing of slots

* `flat_compl`: the bilinear bound of a split equals that of the complementary split.
* `Bdd.equiv`: `Bdd` is invariant under a bijection of slots.
* `join A0 A1 a b`: the tensor on `σ0 ⊕ σ1` equal to `A0 ⊗ A1` on tuples with `t a = t b`,
  zero elsewhere. `join_bdd`: `Bdd A0 P0 l`, `Bdd A1 P1 l` give `Bdd (join A0 A1 a b) (P0 P1) l`
  (the expansion-tree induction step of the paper, p. 9, in binary form).
-/

noncomputable section

open Finset

namespace XorFG.Choi.L4

variable {n : ℕ}

lemma OpLe.congr {R C : Type*} [Fintype R] [Fintype C] {M N : R → C → ℝ} {D : ℝ} (h : OpLe M D)
    (hMN : ∀ r c, M r c = N r c) : OpLe N D := by
  have : M = N := funext fun r => funext fun c => hMN r c
  rwa [← this]

/-! ## 1. Complementary splits and reindexing -/

section Reindex

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

lemma flat_compl {A : (σ → Fin n) → ℝ} {U : Finset σ} {D : ℝ} (h : FlatLe A Uᶜ D) :
    FlatLe A U D := by
  rw [flat_iff_op] at h ⊢
  have hcc : ∀ x, x ∈ (Uᶜᶜ : Finset σ) ↔ x ∈ U := fun x => by simp
  let e : ((Uᶜᶜ : Finset σ) → Fin n) ≃ (U → Fin n) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight hcc) (Equiv.refl _)
  refine (h.transpose.reindex e.symm (Equiv.refl _)).congr fun r c => ?_
  congr 1
  funext q
  by_cases hq : q ∈ U
  · have hq' : q ∉ Uᶜ := by simp [hq]
    rw [glue_of_not_mem _ _ _ hq', glue_of_mem _ _ _ hq]
    rfl
  · have hq' : q ∈ Uᶜ := by simp [hq]
    rw [glue_of_mem _ _ _ hq', glue_of_not_mem _ _ _ hq]
    rfl

lemma flat_equiv {A : (σ → Fin n) → ℝ} {D : ℝ} (e : σ ≃ τ) (U' : Finset τ)
    (h : FlatLe A (U'.map e.symm.toEmbedding) D) :
    FlatLe (fun t : τ → Fin n => A (fun q => t (e q))) U' D := by
  set U := U'.map e.symm.toEmbedding with hU
  rw [flat_iff_op] at h ⊢
  have hmem : ∀ x : σ, x ∈ U ↔ e x ∈ U' := fun x => by
    rw [hU, mem_map_equiv]; simp
  have hmemc : ∀ x : σ, x ∈ Uᶜ ↔ e x ∈ U'ᶜ := fun x => by
    rw [mem_compl, mem_compl, hmem]
  let sU : U ≃ U' := Equiv.subtypeEquiv e hmem
  let sC : (Uᶜ : Finset σ) ≃ (U'ᶜ : Finset τ) := Equiv.subtypeEquiv e hmemc
  let fR : (U' → Fin n) ≃ (U → Fin n) := Equiv.arrowCongr sU.symm (Equiv.refl _)
  let fC : ((U'ᶜ : Finset τ) → Fin n) ≃ ((Uᶜ : Finset σ) → Fin n) :=
    Equiv.arrowCongr sC.symm (Equiv.refl _)
  refine (h.reindex fR fC).congr fun r c => ?_
  congr 1
  funext q
  by_cases hq : q ∈ U
  · rw [glue_of_mem _ _ _ hq, glue_of_mem _ _ _ ((hmem q).1 hq)]
    rfl
  · rw [glue_of_not_mem _ _ _ hq, glue_of_not_mem _ _ _ (fun h' => hq ((hmem q).2 h'))]
    rfl

/-- `Bdd` is invariant under a bijection of the slots. -/
lemma Bdd.equiv {A : (σ → Fin n) → ℝ} {P l : ℝ} (h : Bdd A P l) (e : σ ≃ τ) :
    Bdd (fun t : τ → Fin n => A (fun q => t (e q))) P l := by
  let E : (τ → Fin n) ≃ (σ → Fin n) := Equiv.arrowCongr e.symm (Equiv.refl _)
  have hE : ∀ t : τ → Fin n, E t = fun q => t (e q) := fun t => by
    funext q; simp [E, Equiv.arrowCongr_apply]
  refine ⟨?_, ?_, ?_⟩
  · have := frob_equiv E A
    simp only [hE] at this
    rw [this]; exact h.fr
  · intro U' h1 h2
    refine flat_equiv e U' (h.fl _ ?_ ?_)
    · exact h1.map
    · intro hU
      obtain ⟨y, hy⟩ : ∃ y, y ∉ U' := by
        by_contra hc; push Not at hc
        exact h2 (eq_univ_iff_forall.2 hc)
      have : e.symm y ∈ U'.map e.symm.toEmbedding := by rw [hU]; exact mem_univ _
      rw [mem_map_equiv] at this
      simp at this
      exact hy this
  · intro a i
    have e1 : slc (fun t : τ → Fin n => A (fun q => t (e q))) a i =
        fun t => slc A (e.symm a) i (E t) := by
      funext t
      simp only [slc, hE, Equiv.apply_symm_apply]
    rw [e1, frob_equiv E (slc A (e.symm a) i)]
    exact h.sl _ i

end Reindex

/-! ## 2. Splits of a sum of slot types -/

section SumType

variable {σ0 σ1 : Type*} [Fintype σ0] [DecidableEq σ0] [Fintype σ1] [DecidableEq σ1]

lemma sum_sumType (F : (σ0 ⊕ σ1 → Fin n) → ℝ) :
    ∑ t, F t = ∑ t0 : σ0 → Fin n, ∑ t1 : σ1 → Fin n, F (Sum.elim t0 t1) := by
  rw [← (Equiv.sumArrowEquivProdArrow σ0 σ1 (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The part of a split of `σ0 ⊕ σ1` on the left summand. -/
def lpart (U : Finset (σ0 ⊕ σ1)) : Finset σ0 := univ.filter (fun q => Sum.inl q ∈ U)
/-- The part of a split of `σ0 ⊕ σ1` on the right summand. -/
def rpart (U : Finset (σ0 ⊕ σ1)) : Finset σ1 := univ.filter (fun q => Sum.inr q ∈ U)

lemma mem_lpart {U : Finset (σ0 ⊕ σ1)} {q : σ0} : q ∈ lpart U ↔ Sum.inl q ∈ U := by
  simp [lpart]
lemma mem_rpart {U : Finset (σ0 ⊕ σ1)} {q : σ1} : q ∈ rpart U ↔ Sum.inr q ∈ U := by
  simp [rpart]

/-- Rows of a split of `σ0 ⊕ σ1` are pairs of rows of the two summands. -/
def rowEquiv (U : Finset (σ0 ⊕ σ1)) :
    ((lpart U → Fin n) × (rpart U → Fin n)) ≃ (U → Fin n) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr ((Equiv.subtypeSum.trans (Equiv.sumCongr
      (Equiv.subtypeEquivRight fun _ => mem_lpart.symm)
      (Equiv.subtypeEquivRight fun _ => mem_rpart.symm))).symm) (Equiv.refl _))

lemma rowEquiv_restr (U : Finset (σ0 ⊕ σ1)) (t0 : σ0 → Fin n) (t1 : σ1 → Fin n) :
    rowEquiv U ((fun q => t0 q), (fun q => t1 q)) = fun x : U => Sum.elim t0 t1 x := by
  funext ⟨x, hx⟩
  rcases x with a | b <;> rfl

lemma lpart_compl (U : Finset (σ0 ⊕ σ1)) : lpart Uᶜ = (lpart U)ᶜ := by
  ext q; simp [lpart]
lemma rpart_compl (U : Finset (σ0 ⊕ σ1)) : rpart Uᶜ = (rpart U)ᶜ := by
  ext q; simp [rpart]

/-- The bilinear bound for a split of `σ0 ⊕ σ1`, read on the four blocks. -/
lemma flat_sum_of_op (G : (σ0 → Fin n) → (σ1 → Fin n) → ℝ) (U : Finset (σ0 ⊕ σ1)) {D : ℝ}
    (h : OpLe (fun (p : (lpart U → Fin n) × (rpart U → Fin n))
        (q : (↥((lpart U)ᶜ) → Fin n) × (↥((rpart U)ᶜ) → Fin n)) =>
        G (glue (lpart U) p.1 q.1) (glue (rpart U) p.2 q.2)) D) :
    FlatLe (fun t => G (fun x => t (Sum.inl x)) (fun x => t (Sum.inr x))) U D := by
  intro u v
  -- column equivalence through the complement
  have hl := lpart_compl U
  have hr := rpart_compl U
  let cl : ((lpart U)ᶜ : Finset σ0) ≃ (lpart Uᶜ : Finset σ0) :=
    Equiv.subtypeEquivRight fun q => by rw [hl]
  let cr : ((rpart U)ᶜ : Finset σ1) ≃ (rpart Uᶜ : Finset σ1) :=
    Equiv.subtypeEquivRight fun q => by rw [hr]
  let colE : ((↥((lpart U)ᶜ) → Fin n) × (↥((rpart U)ᶜ) → Fin n)) ≃ ((Uᶜ : Finset _) → Fin n) :=
    (Equiv.prodCongr (Equiv.arrowCongr cl (Equiv.refl _)) (Equiv.arrowCongr cr (Equiv.refl _))).trans
      (rowEquiv Uᶜ)
  have hcol : ∀ (r0 : lpart U → Fin n) (c0 : ↥((lpart U)ᶜ) → Fin n) (r1 : rpart U → Fin n)
      (c1 : ↥((rpart U)ᶜ) → Fin n), colE (c0, c1) =
        rowEquiv Uᶜ ((fun q => glue (lpart U) r0 c0 q), (fun q => glue (rpart U) r1 c1 q)) := by
    intro r0 c0 r1 c1
    simp only [colE, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map]
    congr 1
    ext1
    · funext q
      have hq : q.1 ∉ lpart U := fun h' => (mem_compl.1 (mem_lpart.1 q.2)) (mem_lpart.1 h')
      simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
      rw [glue_of_not_mem _ _ _ hq]
      rfl
    · funext q
      have hq : q.1 ∉ rpart U := fun h' => (mem_compl.1 (mem_rpart.1 q.2)) (mem_rpart.1 h')
      simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
      rw [glue_of_not_mem _ _ _ hq]
      rfl
  have key := h (fun p => u (rowEquiv U p)) (fun q => v (colE q))
  rw [frob_equiv (rowEquiv U) u, frob_equiv colE v] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  rw [sum_sumType]
  calc ∑ t0 : σ0 → Fin n, ∑ t1 : σ1 → Fin n,
      G (fun x => Sum.elim t0 t1 (Sum.inl x)) (fun x => Sum.elim t0 t1 (Sum.inr x)) *
        u (fun a => Sum.elim t0 t1 a) * v (fun a => Sum.elim t0 t1 a)
      = ∑ t0 : σ0 → Fin n, ∑ t1 : σ1 → Fin n,
        G t0 t1 * u (rowEquiv U ((fun q => t0 q), (fun q => t1 q))) *
          v (rowEquiv Uᶜ ((fun q => t0 q), (fun q => t1 q))) := by
        refine sum_congr rfl fun t0 _ => sum_congr rfl fun t1 _ => ?_
        rw [rowEquiv_restr, rowEquiv_restr]
        rfl
    _ = ∑ r0 : lpart U → Fin n, ∑ c0 : ↥((lpart U)ᶜ) → Fin n,
        ∑ r1 : rpart U → Fin n, ∑ c1 : ↥((rpart U)ᶜ) → Fin n,
          G (glue (lpart U) r0 c0) (glue (rpart U) r1 c1) * u (rowEquiv U (r0, r1)) *
            v (colE (c0, c1)) := by
        rw [sum_split (lpart U)]
        refine sum_congr rfl fun r0 _ => sum_congr rfl fun c0 _ => ?_
        rw [sum_split (rpart U)]
        refine sum_congr rfl fun r1 _ => sum_congr rfl fun c1 _ => ?_
        rw [hcol r0 c0 r1 c1, restr_glue_left, restr_glue_left]
    _ = _ := by
        simp only [Fintype.sum_prod_type]
        refine sum_congr rfl fun r0 _ => ?_
        rw [sum_comm]

end SumType

/-! ## 3. The binary join -/

section JoinT

lemma slice_sq_mem {σ : Type*} [Fintype σ] [DecidableEq σ] (A : (σ → Fin n) → ℝ) {U : Finset σ}
    {b : σ} (hb : b ∈ U) (k : Fin n) :
    ∑ r : U → Fin n, ∑ c : (Uᶜ : Finset σ) → Fin n,
      (if r ⟨b, hb⟩ = k then A (glue U r c) ^ 2 else 0) = frob (slc A b k) ^ 2 := by
  rw [frob_sq, sum_split U]
  refine sum_congr rfl fun r _ => sum_congr rfl fun c _ => ?_
  simp only [slc, glue_of_mem U r c hb]
  split_ifs <;> simp

lemma slice_sq_not_mem {σ : Type*} [Fintype σ] [DecidableEq σ] (A : (σ → Fin n) → ℝ)
    {U : Finset σ} {b : σ} (hb : b ∉ U) (k : Fin n) :
    ∑ r : U → Fin n, ∑ c : (Uᶜ : Finset σ) → Fin n,
      (if c ⟨b, mem_compl.2 hb⟩ = k then A (glue U r c) ^ 2 else 0) = frob (slc A b k) ^ 2 := by
  rw [frob_sq, sum_split U]
  refine sum_congr rfl fun r _ => sum_congr rfl fun c _ => ?_
  simp only [slc, glue_of_not_mem U r c hb]
  split_ifs <;> simp

lemma join_sq_bound {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (F : (α → Fin n) → ℝ) (A : (β → Fin n) → ℝ) (a : α) (b : β) {P : ℝ}
    (hF : ∀ t, 0 ≤ F t) (hA : ∀ k, frob (slc A b k) ≤ P) :
    ∑ t0 : α → Fin n, ∑ t1 : β → Fin n, (if t0 a = t1 b then F t0 * A t1 ^ 2 else 0)
      ≤ P ^ 2 * ∑ t0, F t0 := by
  rw [mul_sum]
  refine sum_le_sum fun t0 _ => ?_
  have e : ∑ t1 : β → Fin n, (if t0 a = t1 b then F t0 * A t1 ^ 2 else 0) =
      F t0 * frob (slc A b (t0 a)) ^ 2 := by
    rw [frob_sq, mul_sum]
    refine sum_congr rfl fun t1 _ => ?_
    simp only [slc]
    by_cases h : t0 a = t1 b
    · simp [h]
    · simp [h, Ne.symm h]
  rw [e, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (frob_nn _) (hA _) 2) (hF t0)

variable {σ0 σ1 : Type*} [Fintype σ0] [DecidableEq σ0] [Fintype σ1] [DecidableEq σ1]

/-- `A0 ⊗ A1` restricted to `t0 a = t1 b`. -/
def joinG (A0 : (σ0 → Fin n) → ℝ) (A1 : (σ1 → Fin n) → ℝ) (a : σ0) (b : σ1)
    (t0 : σ0 → Fin n) (t1 : σ1 → Fin n) : ℝ :=
  if t0 a = t1 b then A0 t0 * A1 t1 else 0

/-- The binary join of two tensors along the slots `a` and `b`. -/
def join (A0 : (σ0 → Fin n) → ℝ) (A1 : (σ1 → Fin n) → ℝ) (a : σ0) (b : σ1) :
    (σ0 ⊕ σ1 → Fin n) → ℝ :=
  fun t => joinG A0 A1 a b (fun x => t (Sum.inl x)) (fun x => t (Sum.inr x))

lemma join_flat_aux {A0 : (σ0 → Fin n) → ℝ} {A1 : (σ1 → Fin n) → ℝ} {P0 P1 l : ℝ}
    (h0 : Bdd A0 P0 l) (h1 : Bdd A1 P1 l) (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1) (a : σ0) (b : σ1)
    (U : Finset (σ0 ⊕ σ1)) (hne : U ≠ univ) (ha : Sum.inl a ∈ U) :
    FlatLe (join A0 A1 a b) U (P0 * P1) := by
  refine flat_sum_of_op (joinG A0 A1 a b) U ?_
  have ha0 : a ∈ lpart U := mem_lpart.2 ha
  set M0 : (lpart U → Fin n) → (↥((lpart U)ᶜ) → Fin n) → ℝ := fun r c => A0 (glue (lpart U) r c)
  set M1 : (rpart U → Fin n) → (↥((rpart U)ᶜ) → Fin n) → ℝ := fun r c => A1 (glue (rpart U) r c)
  have s0 : ∀ k, ∑ r, ∑ c, (if r ⟨a, ha0⟩ = k then M0 r c ^ 2 else 0) ≤ P0 ^ 2 := fun k => by
    rw [slice_sq_mem A0 ha0 k, frob_sq]; exact sum_sq_le_of_frob _ (h0.sl a k)
  by_cases hb : Sum.inr b ∈ U
  · have hb1 : b ∈ rpart U := mem_rpart.2 hb
    have s1 : ∀ k, ∑ r, ∑ c, (if r ⟨b, hb1⟩ = k then M1 r c ^ 2 else 0) ≤ P1 ^ 2 := fun k => by
      rw [slice_sq_mem A1 hb1 k]; rw [frob_sq]; exact sum_sq_le_of_frob _ (h1.sl b k)
    by_cases hq : ∃ q, Sum.inl q ∉ U
    · obtain ⟨q, hq⟩ := hq
      have hU0 : lpart U ≠ univ := fun h' => hq (mem_lpart.1 (h' ▸ mem_univ q))
      have hM0 : OpLe M0 P0 := (flat_iff_op _ _ _).1 (h0.fl _ ⟨a, ha0⟩ hU0)
      refine (opLe_joinB M0 M1 (fun r => r ⟨a, ha0⟩) (fun r => r ⟨b, hb1⟩) hP0 hP1 hM0 s1).congr
        fun r c => ?_
      simp only [joinG, glue_of_mem _ _ _ ha0, glue_of_mem _ _ _ hb1, M0, M1]
    · push Not at hq
      obtain ⟨q1, hq1⟩ : ∃ q1, Sum.inr q1 ∉ U := by
        by_contra hc; push Not at hc
        exact hne (eq_univ_iff_forall.2 fun x => by rcases x with x | x; exacts [hq x, hc x])
      have hU1 : rpart U ≠ univ := fun h' => hq1 (mem_rpart.1 (h' ▸ mem_univ q1))
      have hM1 : OpLe M1 P1 := (flat_iff_op _ _ _).1 (h1.fl _ ⟨b, hb1⟩ hU1)
      have := (opLe_joinB M1 M0 (fun r => r ⟨b, hb1⟩) (fun r => r ⟨a, ha0⟩) hP1 hP0 hM1 s0).reindex
        (Equiv.prodComm _ _) (Equiv.prodComm _ _)
      refine (this.mono (le_of_eq (mul_comm _ _))).congr fun r c => ?_
      simp only [joinG, glue_of_mem _ _ _ ha0, glue_of_mem _ _ _ hb1, M0, M1,
        Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      by_cases h : r.1 ⟨a, ha0⟩ = r.2 ⟨b, hb1⟩
      · simp [h, mul_comm]
      · simp [h, Ne.symm h]
  · have hb1 : b ∉ rpart U := fun h' => hb (mem_rpart.1 h')
    have s1 : ∀ k, ∑ r, ∑ c, (if c ⟨b, mem_compl.2 hb1⟩ = k then M1 r c ^ 2 else 0) ≤ P1 ^ 2 :=
      fun k => by rw [slice_sq_not_mem A1 hb1 k, frob_sq]; exact sum_sq_le_of_frob _ (h1.sl b k)
    refine (opLe_joinA M0 M1 (fun r => r ⟨a, ha0⟩) (fun c => c ⟨b, mem_compl.2 hb1⟩) hP0 hP1 s0
      s1).congr fun r c => ?_
    simp only [joinG, glue_of_mem _ _ _ ha0, glue_of_not_mem _ _ _ hb1, M0, M1]

/-- The join step of the expansion-tree induction. -/
theorem join_bdd {A0 : (σ0 → Fin n) → ℝ} {A1 : (σ1 → Fin n) → ℝ} {P0 P1 l : ℝ}
    (h0 : Bdd A0 P0 l) (h1 : Bdd A1 P1 l) (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1) (a : σ0) (b : σ1) :
    Bdd (join A0 A1 a b) (P0 * P1) l := by
  have hj : ∀ t0 t1, join A0 A1 a b (Sum.elim t0 t1) = joinG A0 A1 a b t0 t1 := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · refine frob_le_of_sq _ (mul_nonneg (mul_nonneg hP0 hP1) (Real.sqrt_nonneg _)) ?_
    rw [sum_sumType]
    simp only [hj]
    have e : ∀ t0 t1, joinG A0 A1 a b t0 t1 ^ 2 =
        if t0 a = t1 b then A0 t0 ^ 2 * A1 t1 ^ 2 else 0 := fun t0 t1 => by
      unfold joinG; split_ifs <;> ring
    simp only [e]
    refine (join_sq_bound (fun t => A0 t ^ 2) A1 a b (fun _ => sq_nonneg _) (h1.sl b)).trans ?_
    have := sum_sq_le_of_frob A0 h0.fr
    calc P1 ^ 2 * ∑ t0, A0 t0 ^ 2 ≤ P1 ^ 2 * (P0 * Real.sqrt l) ^ 2 :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = (P0 * P1 * Real.sqrt l) ^ 2 := by ring
  · intro U h1U h2U
    by_cases ha : Sum.inl a ∈ U
    · exact join_flat_aux h0 h1 hP0 hP1 a b U h2U ha
    · refine flat_compl (join_flat_aux h0 h1 hP0 hP1 a b Uᶜ ?_ (by simpa using ha))
      intro h'
      obtain ⟨x, hx⟩ := h1U
      have : x ∈ (Uᶜ : Finset _) := h' ▸ mem_univ x
      exact (mem_compl.1 this) hx
  · intro x i
    refine frob_le_of_sq _ (mul_nonneg hP0 hP1) ?_
    rw [sum_sumType]
    rcases x with a' | b'
    · have e : ∀ t0 t1, slc (join A0 A1 a b) (Sum.inl a') i (Sum.elim t0 t1) ^ 2 =
          if t0 a = t1 b then slc A0 a' i t0 ^ 2 * A1 t1 ^ 2 else 0 := fun t0 t1 => by
        simp only [slc, hj, joinG, Sum.elim_inl]
        split_ifs <;> ring
      simp only [e]
      refine (join_sq_bound (fun t => slc A0 a' i t ^ 2) A1 a b (fun _ => sq_nonneg _)
        (h1.sl b)).trans ?_
      have := sum_sq_le_of_frob _ (h0.sl a' i)
      calc P1 ^ 2 * ∑ t0, slc A0 a' i t0 ^ 2 ≤ P1 ^ 2 * P0 ^ 2 :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = (P0 * P1) ^ 2 := by ring
    · have e : ∀ t0 t1, slc (join A0 A1 a b) (Sum.inr b') i (Sum.elim t0 t1) ^ 2 =
          if t1 b = t0 a then slc A1 b' i t1 ^ 2 * A0 t0 ^ 2 else 0 := fun t0 t1 => by
        simp only [slc, hj, joinG, Sum.elim_inr]
        by_cases h : t0 a = t1 b
        · simp only [h, ite_true]; split_ifs <;> ring
        · simp [h, Ne.symm h]
      simp only [e]
      rw [sum_comm]
      refine (join_sq_bound (fun t => slc A1 b' i t ^ 2) A0 b a (fun _ => sq_nonneg _)
        (h0.sl a)).trans ?_
      have := sum_sq_le_of_frob _ (h1.sl b' i)
      calc P0 ^ 2 * ∑ t1, slc A1 b' i t1 ^ 2 ≤ P0 ^ 2 * P1 ^ 2 :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = (P0 * P1) ^ 2 := by ring

end JoinT

end XorFG.Choi.L4
