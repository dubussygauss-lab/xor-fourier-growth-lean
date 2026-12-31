import XorFG.Choi.Lemma4Restore
import XorFG.Choi.Cumulant
import XorFG.Choi.Entropy

/-!
# Lemma 4 of Choi, part 2: the cumulant tensor on distinct tuples, eqs. (16), (18)

* `kbar_frob`, eq. (16): `‖K̄_s‖_F ≤ √(2s) Q^{s−1} √l`.
* `kbar_flat`, eq. (18): `‖K̄_s‖_{U|V} ≤ s^{3s} Q^s` for every nonempty proper split.
* `kbar_slice`: every one-slot slice has Euclidean norm `≤ s^{3s} Q^s`.
-/

noncomputable section

open Finset

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

variable {n : ℕ}

/-- The cumulant tensor with every repeated tuple set to zero (the paper's `K̄_s`). -/
def Kbar (S : Finset (Cube n)) (s : ℕ) : (Fin s → Fin n) → ℝ :=
  fun t => if Function.Injective t then Kten S s t else 0

/-! ## 1. Eq. (16) -/

section Frob16

namespace L4

/-- Tower property: `E[x_i g] = E[m_i g]` for `g` depending only on the coordinates below `i`. -/
lemma avg_sgn_tower (S : Finset (Cube n)) (i : Fin n) (g : Cube n → ℝ)
    (hg : ∀ x x', (∀ j < i, x j = x' j) → g x = g x') :
    avgOn S (fun x => sgn (x i) * g x) = avgOn S (fun x => cmean S i x * g x) := by
  unfold avgOn
  congr 1
  set C : Cube n → Finset (Cube n) := fun x => S.filter (fun x' => ∀ j < i, x' j = x j) with hC
  have hCeq : ∀ x x', (∀ j < i, x' j = x j) → C x' = C x := by
    intro x x' h
    simp only [hC]
    refine filter_congr fun y _ => ⟨fun hy j hj => (hy j hj).trans (h j hj),
      fun hy j hj => (hy j hj).trans (h j hj).symm⟩
  have hpos : ∀ x ∈ S, (0 : ℝ) < (C x).card := by
    intro x hx
    exact_mod_cast card_pos.2 ⟨x, mem_filter.2 ⟨hx, fun _ _ => rfl⟩⟩
  have step1 : ∑ x ∈ S, cmean S i x * g x =
      ∑ x ∈ S, ∑ x' ∈ C x, sgn (x' i) * g x' / (C x').card := by
    refine sum_congr rfl fun x _ => ?_
    unfold cmean avgOn
    rw [sum_div, sum_mul]
    refine sum_congr rfl fun x' hx' => ?_
    have h' := (mem_filter.1 hx').2
    rw [hCeq x x' h', hg x' x h']
    ring
  rw [step1, Finset.sum_comm' (t' := S) (s' := fun x' => C x')]
  · refine sum_congr rfl fun x' hx' => ?_
    rw [sum_const, nsmul_eq_mul]
    field_simp [(hpos x' hx').ne']
  · intro x x'
    simp only [hC, mem_filter]
    constructor
    · rintro ⟨hx, hx'S, h⟩
      exact ⟨⟨hx, fun j hj => (h j hj).symm⟩, hx'S⟩
    · rintro ⟨⟨hx, h⟩, hx'S⟩
      exact ⟨hx, hx'S, fun j hj => (h j hj).symm⟩

lemma wick_congr (S : Finset (Cube n)) (J : Finset (Fin n)) {x x' : Cube n}
    (h : ∀ j ∈ J, x j = x' j) : wick S J x = wick S J x' := by
  unfold wick wickR
  refine sum_congr rfl fun K hK => ?_
  congr 1
  refine prod_congr rfl fun j hj => ?_
  simp only [sv, h j (mem_powerset.1 hK hj)]

lemma ofFn_perm_succAbove {m : ℕ} (t : Fin (m + 1) → Fin n) (ht : Function.Injective t)
    (a : Fin (m + 1)) : (List.ofFn t).Perm (t a :: List.ofFn (fun j => t (a.succAbove j))) := by
  rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 ht)]
  · intro x
    simp only [List.mem_ofFn, List.mem_cons]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = a
      · left; rw [hj]
      · right
        obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hj
        exact ⟨z, by rw [hz]⟩
    · rintro (rfl | ⟨z, rfl⟩)
      · exact ⟨a, rfl⟩
      · exact ⟨_, rfl⟩
  · rw [List.nodup_cons, List.nodup_ofFn]
    refine ⟨?_, fun j k hjk => Fin.succAbove_right_injective (ht hjk)⟩
    rw [List.mem_ofFn]
    rintro ⟨z, hz⟩
    exact Fin.succAbove_ne a z (ht hz)

/-- Duality with (10) at order `m`, restricted to sites below `i`. -/
lemma dual_bound {S : Finset (Cube n)} (hS : S.Nonempty) {Q : ℝ} (hQ : 0 ≤ Q) {m : ℕ}
    (hc : CleanAt S m Q) (i : Fin n) :
    ∑ t' : Fin m → Fin n, (if Function.Injective t' ∧ ∀ j, t' j < i then
        avgOn S (fun x => sgn (x i) * wick S (univ.image t') x) else 0) ^ 2
      ≤ Q ^ (2 * m) * avgOn S (fun x => cmean S i x ^ 2) := by
  set M : Tens n m := fun t' => if Function.Injective t' ∧ ∀ j, t' j < i then
    avgOn S (fun x => sgn (x i) * wick S (univ.image t') x) else 0 with hM
  have hM' : ∀ t', M t' = if Function.Injective t' ∧ ∀ j, t' j < i then
      avgOn S (fun x => cmean S i x * wick S (univ.image t') x) else 0 := by
    intro t'
    simp only [hM]
    split_ifs with h
    · refine avg_sgn_tower S i _ fun x x' hxx' => wick_congr S _ fun j hj => ?_
      obtain ⟨k, _, rfl⟩ := mem_image.1 hj
      exact hxx' _ (h.2 k)
    · rfl
  have e : ∑ t', M t' ^ 2 = avgOn S (fun x => cmean S i x * wickPair S M x) := by
    unfold wickPair
    simp_rw [mul_sum]
    rw [avgOn_sum]
    refine sum_congr rfl fun t' _ => ?_
    by_cases h : Function.Injective t' ∧ ∀ j, t' j < i
    · have : M t' ^ 2 = M t' * avgOn S (fun x => cmean S i x * wick S (univ.image t') x) := by
        rw [sq]; congr 1; rw [hM']; simp [h]
      rw [this, ← avgOn_mul_left]
      congr 1; funext x
      rw [if_pos h.1]; ring
    · have h0 : M t' = 0 := by simp [hM, h]
      rw [h0]
      simp [avgOn]
  have h1 := avgOn_mul_le (S := S) (fun x => cmean S i x) (fun x => wickPair S M x)
  have h2 := hc M
  have h3 : frob M ^ 2 ≤ (Real.sqrt (avgOn S (fun x => cmean S i x ^ 2)) * Q ^ m) * frob M * 1 := by
    rw [frob_sq, e, mul_one]
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have h4 := le_of_sq_le_mul (frob_nn M) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hQ _))
    zero_le_one h3
  rw [mul_one] at h4
  have h5 := pow_le_pow_left₀ (frob_nn M) h4 2
  rw [frob_sq, mul_pow, Real.sq_sqrt (avgOn_nonneg S fun _ _ => sq_nonneg _), ← pow_mul] at h5
  show ∑ t', M t' ^ 2 ≤ _
  rw [mul_comm 2 m]
  linarith

end L4

open L4 in
theorem kbar_frob {S : Finset (Cube n)} {h : ℕ} {Q : ℝ} (hS : S.Nonempty) (hQ : 1 ≤ Q)
    (hc : CleanTo S h Q) {s : ℕ} (hs : 1 ≤ s) (hsh : s ≤ h + 1) :
    frob (Kbar S s) ≤ Real.sqrt (2 * s) * Q ^ (s - 1) * Real.sqrt (info S) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hQ0 : (0 : ℝ) ≤ Q := le_trans zero_le_one hQ
  have hcm : CleanAt S m Q := hc m (by omega)
  -- the slot of the largest site
  have hmax : ∀ t : Fin (m + 1) → Fin n, ∃ a, ∀ b, t b ≤ t a := fun t => by
    obtain ⟨a, _, ha⟩ := exists_max_image univ t univ_nonempty
    exact ⟨a, fun b => ha b (mem_univ b)⟩
  choose am ham using hmax
  set c : Fin n → (Fin m → Fin n) → ℝ := fun i t' =>
    if Function.Injective t' ∧ ∀ j, t' j < i then
      avgOn S (fun x => sgn (x i) * wick S (univ.image t') x) else 0 with hc_def
  set φ : (Fin (m + 1) → Fin n) → Fin (m + 1) × Fin n × (Fin m → Fin n) :=
    fun t => (am t, t (am t), fun j => t ((am t).succAbove j)) with hφ
  have hK : ∀ t, Function.Injective t → Kten S (m + 1) t ^ 2 = c (φ t).2.1 (φ t).2.2 ^ 2 := by
    intro t ht
    have hlt : ∀ j, t ((am t).succAbove j) < t (am t) := fun j =>
      lt_of_le_of_ne (ham t _) fun h' => Fin.succAbove_ne (am t) j (ht h')
    have hinj : Function.Injective (fun j => t ((am t).succAbove j)) :=
      fun j k hjk => Fin.succAbove_right_injective (ht hjk)
    simp only [hφ, hc_def, if_pos (And.intro hinj hlt)]
    unfold Kten
    rw [cum_perm hS (ofFn_perm_succAbove t ht (am t)),
      cum_distinct hS _ _ ((ofFn_perm_succAbove t ht (am t)).nodup_iff.1 (List.nodup_ofFn.2 ht))]
    congr 3
    funext x
    congr 2
    ext y
    simp [List.mem_ofFn]
  have hφinj : Set.InjOn φ ((univ.filter Function.Injective : Finset (Fin (m + 1) → Fin n)) :
      Set (Fin (m + 1) → Fin n)) := by
    intro t1 _ t2 _ h12
    simp only [hφ, Prod.mk.injEq] at h12
    obtain ⟨ha, hv, hrest⟩ := h12
    funext j
    by_cases hj : j = am t1
    · rw [hj, hv, ha]
    · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hj
      have := congrFun hrest z
      rw [this, ha]
  have hsum : ∑ t, Kbar S (m + 1) t ^ 2 ≤
      ∑ p : Fin (m + 1) × Fin n × (Fin m → Fin n), c p.2.1 p.2.2 ^ 2 := by
    have e1 : ∑ t, Kbar S (m + 1) t ^ 2 =
        ∑ t ∈ univ.filter Function.Injective, c (φ t).2.1 (φ t).2.2 ^ 2 := by
      rw [sum_filter]
      refine sum_congr rfl fun t _ => ?_
      simp only [Kbar]
      split_ifs with ht
      · exact hK t ht
      · simp
    rw [e1, ← sum_image (f := fun p : Fin (m + 1) × Fin n × (Fin m → Fin n) => c p.2.1 p.2.2 ^ 2)
      hφinj]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hbound : ∑ p : Fin (m + 1) × Fin n × (Fin m → Fin n), c p.2.1 p.2.2 ^ 2 ≤
      (m + 1 : ℝ) * (Q ^ (2 * m) * (2 * info S)) := by
    have e2 : ∑ p : Fin (m + 1) × Fin n × (Fin m → Fin n), c p.2.1 p.2.2 ^ 2 =
        (m + 1 : ℝ) * ∑ i, ∑ t', c i t' ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ i, ∑ t', c i t' ^ 2 ≤ ∑ i, Q ^ (2 * m) * avgOn S (fun x => cmean S i x ^ 2) :=
          sum_le_sum fun i _ => dual_bound hS hQ0 hcm i
      _ = Q ^ (2 * m) * ∑ i, avgOn S (fun x => cmean S i x ^ 2) := by rw [mul_sum]
      _ ≤ Q ^ (2 * m) * (2 * info S) :=
          mul_le_mul_of_nonneg_left (sum_cmean_sq_le hS) (pow_nonneg hQ0 _)
  have hinfo : 0 ≤ info S := by
    have := sum_cmean_sq_le hS
    have h0 : 0 ≤ ∑ i, avgOn S (fun x => cmean S i x ^ 2) :=
      sum_nonneg fun i _ => avgOn_nonneg S fun _ _ => sq_nonneg _
    linarith
  refine frob_le_of_sq _ (by positivity) ?_
  refine (hsum.trans hbound).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hinfo, ← pow_mul]
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

end Frob16


/-! ## 2. Eq. (18) -/

section Flat18

namespace L4

/-- Zero-padded Wick polynomial on a tuple of slots. -/
def WT (S : Finset (Cube n)) {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (r : ρ → Fin n)
    (y : Cube n) : ℝ :=
  if Function.Injective r then wick S (univ.image r) y else 0

lemma WT_equiv (S : Finset (Cube n)) {ρ ρ' : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype ρ']
    [DecidableEq ρ'] (e : ρ' ≃ ρ) (r : ρ → Fin n) : WT S (fun q => r (e q)) = WT S r := by
  funext y
  unfold WT
  have hinj : Function.Injective (fun q => r (e q)) ↔ Function.Injective r :=
    ⟨fun h a b hab => e.symm.injective (h (by simp [hab])), fun h => h.comp e.injective⟩
  have himg : univ.image (fun q => r (e q)) = univ.image r := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨q, hq⟩ => ⟨e q, hq⟩, fun ⟨q, hq⟩ => ⟨e.symm q, by simp [hq]⟩⟩
  simp only [hinj, himg]

lemma image_subtype_eq {ρ : Type*} [DecidableEq ρ] (C : Finset ρ) (t : ρ → Fin n) :
    univ.image (fun q : C => t q) = C.image t := by
  ext x; simp

lemma WT_subtype_inj (S : Finset (Cube n)) {s : ℕ} (C : Finset (Fin s)) (t : Fin s → Fin n)
    (ht : Function.Injective t) : WT S (fun q : C => t q) = wick S (C.image t) := by
  funext y
  unfold WT
  rw [if_pos (show Function.Injective (fun q : C => t q) from fun a b hab => Subtype.ext (ht hab)),
    image_subtype_eq]

/-- (10) on an arbitrary finite slot type. -/
lemma clean_sub {S : Finset (Cube n)} {Q : ℝ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (hc : CleanAt S (Fintype.card ρ) Q) (u : (ρ → Fin n) → ℝ) :
    Real.sqrt (avgOn S (fun y => (∑ r, u r * WT S r y) ^ 2)) ≤ Q ^ Fintype.card ρ * frob u := by
  set e := Fintype.equivFin ρ
  let E : (ρ → Fin n) ≃ (Fin (Fintype.card ρ) → Fin n) := Equiv.arrowCongr e (Equiv.refl _)
  set M : Tens n (Fintype.card ρ) := fun t => u (fun q => t (e q)) with hM
  have h1 := hc M
  have hwp : ∀ y, wickPair S M y = ∑ r, u r * WT S r y := by
    intro y
    unfold wickPair
    rw [← E.sum_comp]
    refine sum_congr rfl fun r _ => ?_
    have hEr : ∀ q, E r (e q) = r q := fun q => by simp [E, Equiv.arrowCongr_apply]
    have hM' : M (E r) = u r := by simp only [hM, hEr]
    have hW : WT S (E r) = WT S r := by
      rw [← WT_equiv S e.symm r]; rfl
    rw [← hW]
    unfold WT
    rw [hM']
    split_ifs <;> simp
  have hfr : frob M = frob u := by
    rw [← frob_equiv E M]
    congr 1
    funext r
    simp only [hM]
    congr 1
    funext q
    simp [E, Equiv.arrowCongr_apply]
  simp only [hwp, hfr] at h1
  exact h1

lemma abs_avgOn_mul_le (S : Finset (Cube n)) (f g : Cube n → ℝ) :
    |avgOn S (fun x => f x * g x)| ≤
      Real.sqrt (avgOn S (fun x => f x ^ 2)) * Real.sqrt (avgOn S (fun x => g x ^ 2)) := by
  rw [abs_le]
  refine ⟨?_, avgOn_mul_le f g⟩
  have h := avgOn_mul_le (S := S) (fun x => - f x) g
  have e1 : avgOn S (fun x => -f x * g x) = - avgOn S (fun x => f x * g x) := by
    rw [show (fun x => -f x * g x) = (fun x => (-1) * (f x * g x)) from funext fun x => by ring,
      avgOn_mul_left]; ring
  simp only [neg_sq] at h
  linarith

/-- The matrix of one part of (17). -/
def partT (S : Finset (Cube n)) {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (V : Finset ρ)
    (x : ρ → Fin n) : ℝ :=
  avgOn S (fun y => WT S (fun q : V => x q) y * WT S (fun q : (Vᶜ : Finset ρ) => x q) y)

/-- Each part of (17) has bilinear norm at most `Q^{|J|}` (Cauchy–Schwarz and (10)). -/
lemma part_flat {S : Finset (Cube n)} {Q : ℝ} (hQ : 0 ≤ Q) {ρ : Type*} [Fintype ρ]
    [DecidableEq ρ] (V : Finset ρ) (h1 : CleanAt S V.card Q) (h2 : CleanAt S Vᶜ.card Q) :
    FlatLe (partT S V) V (Q ^ V.card * Q ^ Vᶜ.card) := by
  rw [flat_iff_op]
  intro u v
  have e : ∑ r, ∑ c, partT S V (glue V r c) * u r * v c =
      avgOn S (fun y => (∑ r, u r * WT S r y) * (∑ c, v c * WT S c y)) := by
    simp_rw [sum_mul_sum]
    rw [avgOn_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [avgOn_sum]
    refine sum_congr rfl fun c _ => ?_
    unfold partT
    simp only [restr_glue_left, restr_glue_right]
    rw [show (fun y => u r * WT S r y * (v c * WT S c y)) =
      (fun y => (u r * v c) * (WT S r y * WT S c y)) from funext fun y => by ring, avgOn_mul_left]
    ring
  rw [e]
  refine (abs_avgOn_mul_le S _ _).trans ?_
  have c1 := clean_sub (ρ := V) (by rwa [Fintype.card_coe]) u
  have c2 := clean_sub (ρ := (Vᶜ : Finset ρ)) (by rwa [Fintype.card_coe]) v
  rw [Fintype.card_coe] at c1 c2
  calc Real.sqrt (avgOn S fun y => (∑ r, u r * WT S r y) ^ 2) *
        Real.sqrt (avgOn S fun y => (∑ c, v c * WT S c y) ^ 2)
      ≤ (Q ^ V.card * frob u) * (Q ^ Vᶜ.card * frob v) :=
        mul_le_mul c1 c2 (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg hQ _) (frob_nn u))
    _ = Q ^ V.card * Q ^ Vᶜ.card * frob u * frob v := by ring

/-- The bound `#{partitions of an s-set} ≤ s^s`. -/
lemma card_fp_le (s : ℕ) :
    (Fintype.card (Finpartition (univ : Finset (Fin s))) : ℝ) ≤ (s : ℝ) ^ s := by
  let f : Finpartition (univ : Finset (Fin s)) → Fin s → Fin s := fun π q =>
    (π.part q).min' ⟨q, π.mem_part_self.2 (mem_univ q)⟩
  have key : ∀ π : Finpartition (univ : Finset (Fin s)), ∀ q q', q' ∈ π.part q ↔ f π q' = f π q := by
    intro π q q'
    constructor
    · intro h
      have : π.part q' = π.part q := π.part_eq_of_mem (π.part_mem.2 (mem_univ q)) h
      simp only [f, this]
    · intro h
      have hm : f π q ∈ π.part q := min'_mem _ _
      have hm' : f π q' ∈ π.part q' := min'_mem _ _
      rw [← h] at hm
      have h1 := π.part_eq_of_mem (π.part_mem.2 (mem_univ q)) hm
      have h2 := π.part_eq_of_mem (π.part_mem.2 (mem_univ q')) hm'
      rw [← h1, h2]
      exact π.mem_part_self.2 (mem_univ q')
  have hinj : Function.Injective f := by
    intro π σ hπσ
    have hpart : ∀ q, π.part q = σ.part q := by
      intro q; ext q'
      rw [key π q q', key σ q q', hπσ]
    ext B
    constructor
    · intro hB
      obtain ⟨q, hq⟩ := π.nonempty_of_mem_parts hB
      rw [← π.part_eq_of_mem hB hq, hpart]
      exact σ.part_mem.2 (mem_univ q)
    · intro hB
      obtain ⟨q, hq⟩ := σ.nonempty_of_mem_parts hB
      rw [← σ.part_eq_of_mem hB hq, ← hpart]
      exact π.part_mem.2 (mem_univ q)
  have := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fun, Fintype.card_fin] at this
  exact_mod_cast this


/-- One factor of (17), on all tuples (zero-padded Wick polynomials). -/
def gB (S : Finset (Cube n)) {s : ℕ} (U B : Finset (Fin s)) (t : Fin s → Fin n) : ℝ :=
  avgOn S (fun y => WT S (fun q : (B ∩ U : Finset (Fin s)) => t q) y *
    WT S (fun q : (B \ U : Finset (Fin s)) => t q) y)

/-- A product over the parts of a partition, on all tuples. -/
def Pt (S : Finset (Cube n)) {s : ℕ} (U : Finset (Fin s)) (π : Finpartition (univ : Finset (Fin s)))
    (t : Fin s → Fin n) : ℝ :=
  ∏ B ∈ π.parts, gB S U B t

/-- The network `u → (parts) → v`: rows `U` enter the parts, columns `Uᶜ` leave them. -/
def netF {s : ℕ} (U : Finset (Fin s)) (π : Finpartition (univ : Finset (Fin s))) :
    ONet 2 (Fin s) ({B // B ∈ π.parts} ⊕ Bool) where
  tail := fun q : Fin s =>
    if q ∈ U then Sum.inr false else Sum.inl ⟨π.part q, π.part_mem.2 (mem_univ q)⟩
  head := fun q : Fin s =>
    if q ∈ U then Sum.inl ⟨π.part q, π.part_mem.2 (mem_univ q)⟩ else Sum.inr true
  col := fun q : Fin s => if q ∈ U then 1 else 2
  cut := Sum.elim (fun _ => 1) (fun b => if b then 2 else 0)
  ne q := by split_ifs <;> simp
  col_pos q := by split_ifs <;> norm_num
  col_le q := by split_ifs <;> norm_num
  compat q := by split_ifs <;> simp

section Net

variable {s : ℕ} (U : Finset (Fin s)) (π : Finpartition (univ : Finset (Fin s)))

lemma netF_head (B : {B // B ∈ π.parts}) (e : Fin s) :
    (netF U π).head e = Sum.inl B ↔ e ∈ U ∧ e ∈ B.1 := by
  have hp : π.part e = B.1 ↔ e ∈ B.1 := π.part_eq_iff_mem B.2
  by_cases he : e ∈ U <;> simp [netF, he, Subtype.ext_iff, hp]

lemma netF_inc_inl (B : {B // B ∈ π.parts}) (e : Fin s) :
    e ∈ (netF U π).inc (Sum.inl B) ↔ e ∈ B.1 := by
  rw [OC.mem_inc]
  have hp : π.part e = B.1 ↔ e ∈ B.1 := π.part_eq_iff_mem B.2
  by_cases he : e ∈ U <;> simp [netF, he, Subtype.ext_iff, hp]

lemma netF_inc_false (e : Fin s) : e ∈ (netF U π).inc (Sum.inr false) ↔ e ∈ U := by
  rw [OC.mem_inc]
  by_cases he : e ∈ U <;> simp [netF, he]

lemma netF_inc_true (e : Fin s) : e ∈ (netF U π).inc (Sum.inr true) ↔ e ∈ Uᶜ := by
  rw [OC.mem_inc, mem_compl]
  by_cases he : e ∈ U <;> simp [netF, he]

/-- Rows of the part vertex `B`. -/
def VB (B : {B // B ∈ π.parts}) : Finset ((netF U π).inc (Sum.inl B)) :=
  (univ : Finset ((netF U π).inc (Sum.inl B))).filter (fun e => (netF U π).head e.1 = Sum.inl B)

lemma mem_VB (B : {B // B ∈ π.parts}) (e : (netF U π).inc (Sum.inl B)) :
    e ∈ VB U π B ↔ e.1 ∈ U := by
  simp only [VB, mem_filter, mem_univ, true_and, netF_head]
  exact ⟨fun h => h.1, fun h => ⟨h, (netF_inc_inl U π B e.1).1 e.2⟩⟩

/-- The rows of `B` as a subtype of the rows of the vertex. -/
def eqvR (B : {B // B ∈ π.parts}) : (VB U π B) ≃ (B.1 ∩ U : Finset (Fin s)) where
  toFun q := ⟨q.1.1, mem_inter.2 ⟨(netF_inc_inl U π B _).1 q.1.2, (mem_VB U π B q.1).1 q.2⟩⟩
  invFun q := ⟨⟨q.1, (netF_inc_inl U π B _).2 (mem_inter.1 q.2).1⟩,
    (mem_VB U π B _).2 (mem_inter.1 q.2).2⟩
  left_inv q := rfl
  right_inv q := rfl

/-- The columns of `B` as a subtype of the columns of the vertex. -/
def eqvC (B : {B // B ∈ π.parts}) : ((VB U π B)ᶜ : Finset _) ≃ (B.1 \ U : Finset (Fin s)) where
  toFun q := ⟨q.1.1, mem_sdiff.2 ⟨(netF_inc_inl U π B _).1 q.1.2,
    fun h => mem_compl.1 q.2 ((mem_VB U π B q.1).2 h)⟩⟩
  invFun q := ⟨⟨q.1, (netF_inc_inl U π B _).2 (mem_sdiff.1 q.2).1⟩,
    mem_compl.2 fun h => (mem_sdiff.1 q.2).2 ((mem_VB U π B _).1 h)⟩
  left_inv q := rfl
  right_inv q := rfl

lemma partT_VB (S : Finset (Cube n)) (B : {B // B ∈ π.parts}) (t : Fin s → Fin n) :
    partT S (VB U π B) (fun e => t e.1) = gB S U B.1 t := by
  unfold partT gB
  congr 1
  funext y
  rw [← WT_equiv S (eqvR U π B) (fun q => t q.1), ← WT_equiv S (eqvC U π B) (fun q => t q.1)]
  rfl

lemma card_VB_add (B : {B // B ∈ π.parts}) :
    (VB U π B).card + (VB U π B)ᶜ.card = B.1.card := by
  rw [card_compl, Nat.add_sub_cancel' (card_le_univ _), Fintype.card_coe]
  congr 1
  ext e
  exact netF_inc_inl U π B e

end Net

/-- The product over the parts of a partition whose parts meet both sides has bilinear norm
`≤ Q^s` (Lemma 5's `ordered_contraction` on the network `u → parts → v`). -/
lemma Pt_flat {S : Finset (Cube n)} {h : ℕ} {Q : ℝ} (hQ : 0 ≤ Q) (hc : CleanTo S h Q) {s : ℕ}
    (hsh : s ≤ h + 1) (U : Finset (Fin s)) (π : Finpartition (univ : Finset (Fin s)))
    (hπ : ∀ B ∈ π.parts, (B ∩ U).Nonempty ∧ (B \ U).Nonempty) :
    FlatLe (Pt S U π) U (Q ^ s) := by
  intro u v
  set N := netF U π
  let EU : (N.inc (Sum.inr false) → Fin n) ≃ (U → Fin n) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight (netF_inc_false U π)) (Equiv.refl _)
  let EV : (N.inc (Sum.inr true) → Fin n) ≃ ((Uᶜ : Finset (Fin s)) → Fin n) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight (netF_inc_true U π)) (Equiv.refl _)
  let T : (w : {B // B ∈ π.parts} ⊕ Bool) → (N.inc w → Fin n) → ℝ := fun w =>
    match w with
    | Sum.inl B => partT S (VB U π B)
    | Sum.inr false => fun x => u (EU x)
    | Sum.inr true => fun x => v (EV x)
  let Dv : {B // B ∈ π.parts} ⊕ Bool → ℝ := fun w =>
    match w with
    | Sum.inl B => Q ^ B.1.card
    | Sum.inr false => frob u
    | Sum.inr true => frob v
  have hDv : ∀ w, 0 ≤ Dv w := by
    rintro (B | _ | _)
    · exact pow_nonneg hQ _
    · exact frob_nn u
    · exact frob_nn v
  have hT : ∀ w, FlatLe (T w) ((univ : Finset (N.inc w)).filter (fun e => N.head e.1 = w)) (Dv w) := by
    rintro (B | _ | _)
    · have hcard := card_VB_add U π B
      have hBs : B.1.card ≤ s := (card_le_univ _).trans (by simp)
      obtain ⟨e1, he1⟩ := (hπ B.1 B.2).1
      obtain ⟨e2, he2⟩ := (hπ B.1 B.2).2
      have hne1 : (VB U π B).Nonempty :=
        ⟨⟨e1, (netF_inc_inl U π B e1).2 (mem_inter.1 he1).1⟩, (mem_VB U π B _).2 (mem_inter.1 he1).2⟩
      have hne2 : ((VB U π B)ᶜ).Nonempty :=
        ⟨⟨e2, (netF_inc_inl U π B e2).2 (mem_sdiff.1 he2).1⟩,
          mem_compl.2 fun h' => (mem_sdiff.1 he2).2 ((mem_VB U π B _).1 h')⟩
      have h1 : (VB U π B).card ≤ h := by have := hne2.card_pos; omega
      have h2 : (VB U π B)ᶜ.card ≤ h := by have := hne1.card_pos; omega
      have hf := part_flat hQ (VB U π B) (hc _ h1) (hc _ h2)
      rw [← pow_add, hcard] at hf
      exact hf
    · refine flat_of_frob _ _ (Or.inl ?_) _ (le_of_eq (frob_equiv EU u))
      ext e
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      simp only [N, netF]; split_ifs <;> simp
    · refine flat_of_frob _ _ (Or.inr ?_) _ (le_of_eq (frob_equiv EV v))
      ext e
      simp only [mem_filter, mem_univ, true_and, iff_true]
      have := (netF_inc_true U π e.1).1 e.2
      simp only [N, netF, if_neg (mem_compl.1 this)]
  have key := ordered_contraction N T Dv hDv hT (fun _ _ => 1) (fun _ _ _ _ => rfl) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ => by simp)
  simp only [prod_const_one, one_mul, mul_one] at key
  have hprod : ∀ t : Fin s → Fin n, ∏ w, T w (fun e => t e) =
      Pt S U π t * u (fun a => t a) * v (fun a => t a) := by
    intro t
    rw [Fintype.prod_sum_type, Fintype.prod_bool]
    have h1 : ∏ B : {B // B ∈ π.parts}, T (Sum.inl B) (fun e => t e) = Pt S U π t := by
      unfold Pt
      rw [← prod_coe_sort π.parts]
      refine prod_congr rfl fun B _ => ?_
      exact partT_VB U π S B t
    rw [h1]
    show Pt S U π t * (v (EV (fun e => t e)) * u (EU (fun e => t e))) = _
    have hu : EU (fun e => t e) = fun a : U => t a := rfl
    have hv : EV (fun e => t e) = fun a : (Uᶜ : Finset (Fin s)) => t a := rfl
    rw [hu, hv]
    ring
  have hD : ∏ w, Dv w = Q ^ s * frob u * frob v := by
    rw [Fintype.prod_sum_type, Fintype.prod_bool]
    have : ∏ B : {B // B ∈ π.parts}, Dv (Sum.inl B) = Q ^ s := by
      show ∏ B : {B // B ∈ π.parts}, Q ^ B.1.card = Q ^ s
      rw [prod_coe_sort π.parts (fun B => Q ^ B.card), prod_pow_eq_pow_sum, π.sum_card_parts,
        card_univ, Fintype.card_fin]
    rw [this]
    show Q ^ s * (frob v * frob u) = _
    ring
  simp only [hprod, hD] at key
  exact key


end L4

end Flat18



lemma fact_le_pow_self {k s : ℕ} (h : k ≤ s) : ((k.factorial : ℕ) : ℝ) ≤ (s : ℝ) ^ s := by
  have h1 : k.factorial ≤ s ^ s := (Nat.factorial_le h).trans (Nat.factorial_le_pow s)
  exact_mod_cast h1

open L4 in
theorem kbar_flat {S : Finset (Cube n)} {h : ℕ} {Q : ℝ} (hS : S.Nonempty) (hQ : 1 ≤ Q)
    (hc : CleanTo S h Q) {s : ℕ} (hs : 1 ≤ s) (hsh : s ≤ h + 1) (U : Finset (Fin s))
    (hU : U.Nonempty) (hU' : U ≠ univ) :
    FlatLe (Kbar S s) U ((s : ℝ) ^ (3 * s) * Q ^ s) := by
  classical
  have hQ0 : (0 : ℝ) ≤ Q := le_trans zero_le_one hQ
  set filt := (univ : Finset (Finpartition (univ : Finset (Fin s)))).filter
    (fun π => ∀ B ∈ π.parts, (B ∩ U).Nonempty ∧ (B \ U).Nonempty) with hfilt
  set Ext : (Fin s → Fin n) → ℝ := fun t => ∑ π ∈ filt,
    ((-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)) * Pt S U π t with hExt_def
  have hExt : ∀ t, Function.Injective t → Kten S s t = Ext t := by
    intro t ht
    rw [cum_split hS t ht U hU hU']
    refine sum_congr rfl fun π _ => ?_
    congr 1
    unfold Pt gB
    refine prod_congr rfl fun B _ => ?_
    rw [WT_subtype_inj S _ t ht, WT_subtype_inj S _ t ht]
  have hker : ∀ t : Fin s → Fin n, KerEq t (id : Fin s → Fin s) ↔ Function.Injective t :=
    fun t => ⟨fun h a b hab => (h a b).1 hab, fun h a b =>
      ⟨fun hab => h hab, fun hab => by simp only [id] at hab; rw [hab]⟩⟩
  have hK : ∀ t, (if KerEq t (id : Fin s → Fin s) then Ext t else 0) = Kbar S s t := by
    intro t
    simp only [Kbar, hker]
    split_ifs with h'
    · exact (hExt t h').symm
    · rfl
  have hflatExt : FlatLe Ext U (∑ π ∈ filt, ((π.parts.card - 1).factorial : ℝ) * Q ^ s) := by
    refine flat_sum filt _ U _ fun π hπ => ?_
    have := flat_smul (Pt_flat hQ0 hc hsh U π (mem_filter.1 hπ).2)
      ((-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ))
    refine flat_mono this (le_of_eq ?_)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hD0 : 0 ≤ ∑ π ∈ filt, ((π.parts.card - 1).factorial : ℝ) * Q ^ s :=
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hQ0 _)
  have hsum : ∑ π ∈ filt, ((π.parts.card - 1).factorial : ℝ) * Q ^ s ≤
      (s : ℝ) ^ s * (s : ℝ) ^ s * Q ^ s := by
    calc ∑ π ∈ filt, ((π.parts.card - 1).factorial : ℝ) * Q ^ s
        ≤ ∑ π ∈ filt, (s : ℝ) ^ s * Q ^ s := by
          refine sum_le_sum fun π _ => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hQ0 _)
          refine fact_le_pow_self ?_
          have := π.card_parts_le_card
          rw [card_univ, Fintype.card_fin] at this
          omega
      _ = filt.card * ((s : ℝ) ^ s * Q ^ s) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (s : ℝ) ^ s * ((s : ℝ) ^ s * Q ^ s) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (pow_nonneg hQ0 _))
          refine le_trans ?_ (card_fp_le s)
          exact_mod_cast (card_filter_le _ _).trans (le_of_eq card_univ)
      _ = _ := by ring
  have hres := restore_flat hflatExt hD0 (by rw [Fintype.card_fin]; omega) (id : Fin s → Fin s)
  rw [Fintype.card_fin] at hres
  refine flat_congr (flat_mono hres ?_) hK
  calc (s : ℝ) ^ s * ∑ π ∈ filt, ((π.parts.card - 1).factorial : ℝ) * Q ^ s
      ≤ (s : ℝ) ^ s * ((s : ℝ) ^ s * (s : ℝ) ^ s * Q ^ s) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg (Nat.cast_nonneg _) _)
    _ = (s : ℝ) ^ (3 * s) * Q ^ s := by
        rw [show 3 * s = s + s + s by ring, pow_add, pow_add]; ring

open L4 in
theorem kbar_slice {S : Finset (Cube n)} {h : ℕ} {Q : ℝ} (hS : S.Nonempty) (hQ : 1 ≤ Q)
    (hc : CleanTo S h Q) {s : ℕ} (hs : 1 ≤ s) (hsh : s ≤ h + 1) (a : Fin s) (i : Fin n) :
    frob (fun t => if t a = i then Kbar S s t else 0) ≤ (s : ℝ) ^ (3 * s) * Q ^ s := by
  have hQ0 : (0 : ℝ) ≤ Q := le_trans zero_le_one hQ
  rcases Nat.lt_or_ge 1 s with h2 | h1
  · have hU : ({a} : Finset (Fin s)) ≠ univ := by
      intro h'
      have := congrArg Finset.card h'
      rw [card_singleton, card_univ, Fintype.card_fin] at this
      omega
    exact slice_of_flat (kbar_flat hS hQ hc hs hsh {a} (singleton_nonempty a) hU)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hQ0 _)) i
  · obtain rfl : s = 1 := le_antisymm h1 hs
    refine frob_le_of_sq _ (by positivity) ?_
    rw [sum_eq_single (fun _ => i)]
    · have hb : |Kbar S 1 (fun _ => i)| ≤ 1 := by
        simp only [Kbar, Kten]
        split_ifs
        · rw [show List.ofFn (fun _ : Fin 1 => i) = [i] from rfl, cum_one hS]
          exact abs_mo_le S {i}
        · simp
      simp only [ite_true]
      have : Kbar S 1 (fun _ => i) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (Kbar S 1 (fun _ => i))]
      have hq : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) ^ (3 * 1) * Q ^ 1 := by simp; linarith
      nlinarith
    · intro t _ ht
      have : ¬ t a = i := by
        intro h'
        apply ht
        funext j
        rw [Subsingleton.elim j a, h']
      simp [this]
    · simp

end XorFG.Choi
