import XorFG.Choi.Defs

/-!
# Cumulants with repeated labels (Choi, Section 4, eqs. (9), (14), (17), (19), (21))

Everything lives in `MvPowerSeries (Fin n) ℝ`, with `ε = constantCoeff`. No logarithm of a power
series is used: `∂_{i,t} ln T` is `dList t (∂_i T · T⁻¹)` (`lam`, `cum` in `Defs`).

Main results (statements fixed in the blueprint, Section 4.3):
* `constantCoeff_Tser`, `fmom_list`: `T(0) = 1`, and the derivatives of the multi-affine `T` at `0`
  are the moments on distinct labels and `0` on repeated labels.
* `cum_perm`: the cumulant is symmetric. `cum_one`, `abs_mo_le`, `cumT_eq_Kten`.
* `moment_cumulant`: eq. (21), Faà di Bruno, for arbitrary (also repeating) labels.
* `cum_distinct`: `K(i, J) = E X_i W_J` (p. 7).
* `cum_split`: eq. (17).
* `cum_repeat`: eq. (19).

Wick polynomials, eq. (9): `wick_eq_coeff` (`W_I = [z^I] F_x/T`), `avg_wick` (`E_μ W_I = 0` for
`I ≠ ∅`), `wick_empty`, `wickR_update_of_mem` (affine in each coordinate), `wickR_mdiff_mem`,
`wickR_mdiff_not`, `wickR_mdiffL` (`∂_S W_I = W_{I∖S}` for `S ⊆ I`, zero otherwise).

Reusable API: `dList_perm`, `ellL_perm` (commuting derivations), the partition-set combinatorics
`PSet`, `sum_finpartition_eq`, `sum_PSet_insert` (insertion bijection for partitions), the
Faà di Bruno formulas `dSet_FdB` and `ellS_logFdB` for any series with nonzero constant term, and the
restriction ring homomorphism `res`.
-/

noncomputable section

open Finset MvPowerSeries

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

variable {n : ℕ}

local notation "𝔸" => MvPowerSeries (Fin n) ℝ

/-! ## Commuting partial derivatives -/

theorem pderiv_comm (i j : Fin n) (F : 𝔸) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  ext e
  simp only [coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · have h1 : (e + Finsupp.single i 1 : Fin n →₀ ℕ) j = e j := by
      simp [hij]
    have h2 : (e + Finsupp.single j 1 : Fin n →₀ ℕ) i = e i := by
      simp [Ne.symm hij]
    rw [h1, h2, add_right_comm e]
    ring

theorem dList_nil (F : 𝔸) : dList [] F = F := rfl

theorem dList_cons (i : Fin n) (t : List (Fin n)) (F : 𝔸) :
    dList (i :: t) F = pderiv i (dList t F) := rfl

theorem dList_append (l1 l2 : List (Fin n)) (F : 𝔸) :
    dList (l1 ++ l2) F = dList l1 (dList l2 F) := by
  induction l1 with
  | nil => rfl
  | cons i t ih => simp [dList_cons, ih]

theorem dList_add (t : List (Fin n)) (F G : 𝔸) :
    dList t (F + G) = dList t F + dList t G := by
  induction t with
  | nil => rfl
  | cons i t ih => simp [dList_cons, ih]

theorem dList_smul (t : List (Fin n)) (c : ℝ) (F : 𝔸) :
    dList t (c • F) = c • dList t F := by
  induction t with
  | nil => rfl
  | cons i t ih => simp [dList_cons, ih]

theorem dList_zero (t : List (Fin n)) : dList t (0 : 𝔸) = 0 := by
  induction t with
  | nil => rfl
  | cons i t ih => simp [dList_cons, ih]

theorem dList_neg (t : List (Fin n)) (F : 𝔸) : dList t (-F) = - dList t F := by
  have := dList_smul t (-1) F
  simpa using this

theorem dList_sub (t : List (Fin n)) (F G : 𝔸) :
    dList t (F - G) = dList t F - dList t G := by
  rw [sub_eq_add_neg, dList_add, dList_neg, ← sub_eq_add_neg]

theorem dList_sum {ι : Type*} (s : Finset ι) (t : List (Fin n)) (F : ι → 𝔸) :
    dList t (∑ a ∈ s, F a) = ∑ a ∈ s, dList t (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dList_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, dList_add, ih]

theorem pderiv_dList (i : Fin n) (t : List (Fin n)) (F : 𝔸) :
    pderiv i (dList t F) = dList t (pderiv i F) := by
  induction t with
  | nil => rfl
  | cons j t ih => simp only [dList_cons]; rw [pderiv_comm, ih]

theorem dList_perm {l1 l2 : List (Fin n)} (h : l1.Perm l2) (F : 𝔸) :
    dList l1 F = dList l2 F := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [dList_cons, ih]
  | swap x y l => simp only [dList_cons]; exact pderiv_comm _ _ _
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-! ## Logarithmic derivatives without a logarithm -/

/-- `∂_i F / F`. -/
def lamF (F : 𝔸) (i : Fin n) : 𝔸 := pderiv i F * F⁻¹

/-- `∂_{L} ln F` for a nonempty list, `0` for the empty list. -/
def ellL (F : 𝔸) : List (Fin n) → 𝔸
  | [] => 0
  | i :: t => dList t (lamF F i)

theorem pderiv_lamF_symm (F : 𝔸) (i j : Fin n) :
    pderiv j (lamF F i) = pderiv i (lamF F j) := by
  simp only [lamF, Derivation.leibniz, pderiv_inv', smul_eq_mul]
  rw [pderiv_comm i j]
  ring

theorem ellL_perm (F : 𝔸) {l1 l2 : List (Fin n)} (h : l1.Perm l2) :
    ellL F l1 = ellL F l2 := by
  induction h with
  | nil => rfl
  | cons x h _ => exact dList_perm h _
  | swap x y l =>
    show dList (x :: l) (lamF F y) = dList (y :: l) (lamF F x)
    simp only [dList_cons, pderiv_dList, pderiv_lamF_symm F y x]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem pderiv_ellL (F : 𝔸) (j : Fin n) {L : List (Fin n)} (hL : L ≠ []) :
    pderiv j (ellL F L) = ellL F (j :: L) := by
  obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hL
  show pderiv j (dList t (lamF F i)) = dList (i :: t) (lamF F j)
  rw [dList_cons, pderiv_dList, pderiv_dList, pderiv_lamF_symm]

theorem cum_eq_ellL (S : Finset (Cube n)) (L : List (Fin n)) :
    cum S L = constantCoeff (ellL (Tser S) L) := by
  cases L with
  | nil => simp [cum, ellL]
  | cons i t => rfl


/-! ## Squarefree exponents and the coefficients of `T` -/

theorem sqf_apply (I : Finset (Fin n)) (j : Fin n) : sqf I j = if j ∈ I then 1 else 0 := by
  classical
  simp [sqf, Finsupp.single_apply]

@[simp] theorem sqf_empty : sqf (∅ : Finset (Fin n)) = 0 := by simp [sqf]

theorem sqf_insert {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I) :
    sqf (insert i I) = Finsupp.single i 1 + sqf I := by
  classical
  simp [sqf, sum_insert hi]

theorem sqf_singleton (i : Fin n) : sqf {i} = Finsupp.single i 1 := by
  simp [sqf]

theorem sqf_injective : Function.Injective (sqf : Finset (Fin n) → Fin n →₀ ℕ) := by
  intro I J h
  ext j
  have := congrArg (fun e : Fin n →₀ ℕ => e j) h
  simp only [sqf_apply] at this
  by_cases hI : j ∈ I <;> by_cases hJ : j ∈ J <;> simp_all

theorem sqf_le_one (I : Finset (Fin n)) (j : Fin n) : sqf I j ≤ 1 := by
  rw [sqf_apply]; split_ifs <;> omega

theorem coeff_Tser (S : Finset (Cube n)) (e : Fin n →₀ ℕ) :
    coeff e (Tser S) = ∑ I : Finset (Fin n), if e = sqf I then mo S I else 0 := by
  classical
  simp only [Tser, Tpoly, MvPolynomial.coeff_coe, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]

theorem coeff_Tser_sqf (S : Finset (Cube n)) (I : Finset (Fin n)) :
    coeff (sqf I) (Tser S) = mo S I := by
  rw [coeff_Tser, Finset.sum_eq_single I]
  · simp
  · intro J _ hJ; rw [ite_eq_right]; exact fun h => hJ (sqf_injective h).symm
  · simp

theorem coeff_Tser_of_lt {S : Finset (Cube n)} {e : Fin n →₀ ℕ} {j : Fin n} (h : 1 < e j) :
    coeff e (Tser S) = 0 := by
  rw [coeff_Tser]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [ite_eq_right]
  intro hI
  have := sqf_le_one I j
  rw [← hI] at this
  omega

theorem mo_empty {S : Finset (Cube n)} (hS : S.Nonempty) : mo S ∅ = 1 := by
  simp only [mo]
  exact avgOn_const hS 1

theorem constantCoeff_Tser {S : Finset (Cube n)} (hS : S.Nonempty) :
    MvPowerSeries.constantCoeff (Tser S) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← sqf_empty, coeff_Tser_sqf, mo_empty hS]

theorem coeff_dList_nodup (F : 𝔸) :
    ∀ (t : List (Fin n)), t.Nodup → ∀ e : Fin n →₀ ℕ, (∀ i ∈ t, e i = 0) →
      coeff e (dList t F) = coeff (e + sqf t.toFinset) F := by
  classical
  intro t
  induction t with
  | nil => intro _ e _; simp [dList_nil]
  | cons j t ih =>
    intro hnd e he
    rw [List.nodup_cons] at hnd
    rw [dList_cons, coeff_pderiv, ih hnd.2]
    · rw [he j (by simp), List.toFinset_cons, sqf_insert (by simpa using hnd.1), add_assoc]
      simp
    · intro i hi
      have hij : i ≠ j := fun h => hnd.1 (h ▸ hi)
      simp [Ne.symm hij, he i (by simp [hi])]

theorem constantCoeff_dList_nodup (F : 𝔸) {t : List (Fin n)} (ht : t.Nodup) :
    constantCoeff (dList t F) = coeff (sqf t.toFinset) F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dList_nodup F t ht 0 (by simp), zero_add]

theorem pderiv_pderiv_Tser (S : Finset (Cube n)) (i : Fin n) :
    pderiv i (pderiv i (Tser S)) = 0 := by
  ext e
  rw [coeff_pderiv, coeff_pderiv, coeff_Tser_of_lt (j := i)]
  · simp
  · simp

theorem dList_Tser_of_not_nodup (S : Finset (Cube n)) {t : List (Fin n)} (ht : ¬ t.Nodup) :
    dList t (Tser S) = 0 := by
  rw [List.nodup_iff_sublist] at ht
  simp only [not_forall, not_not] at ht
  obtain ⟨a, ha⟩ := ht
  obtain ⟨l, hl⟩ := ha.exists_perm_append
  rw [dList_perm (hl.trans List.perm_append_comm), dList_append]
  show dList l (pderiv a (pderiv a (Tser S))) = 0
  rw [pderiv_pderiv_Tser, dList_zero]

theorem fmom_list {S : Finset (Cube n)} (hS : S.Nonempty) (t : List (Fin n)) :
    MvPowerSeries.constantCoeff (dList t (Tser S)) = if t.Nodup then mo S t.toFinset else 0 := by
  split_ifs with ht
  · rw [constantCoeff_dList_nodup _ ht, coeff_Tser_sqf]
  · rw [dList_Tser_of_not_nodup S ht, map_zero]

theorem cum_perm {S : Finset (Cube n)} (hS : S.Nonempty) {t t' : List (Fin n)} (h : t.Perm t') :
    cum S t = cum S t' := by
  rw [cum_eq_ellL, cum_eq_ellL, ellL_perm _ h]

theorem constantCoeff_Tser_inv {S : Finset (Cube n)} (hS : S.Nonempty) :
    constantCoeff (Tser S)⁻¹ = 1 := by
  rw [MvPowerSeries.constantCoeff_inv, constantCoeff_Tser hS, inv_one]

theorem cum_one {S : Finset (Cube n)} (hS : S.Nonempty) (i : Fin n) : cum S [i] = mo S {i} := by
  show constantCoeff (pderiv i (Tser S) * (Tser S)⁻¹) = mo S {i}
  rw [map_mul, constantCoeff_Tser_inv hS, mul_one, ← coeff_zero_eq_constantCoeff_apply,
    coeff_pderiv, zero_add, ← sqf_singleton, coeff_Tser_sqf]
  simp

theorem abs_mo_le (S : Finset (Cube n)) (I : Finset (Fin n)) : |mo S I| ≤ 1 := by
  simp only [mo, avgOn]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    rw [abs_div, abs_of_pos hc, div_le_one hc]
    calc |∑ x ∈ S, chi I x| ≤ ∑ x ∈ S, |chi I x| := Finset.abs_sum_le_sum_abs _ _
      _ = S.card := by simp [abs_chi]

section PartSets

variable {γ : Type*} [DecidableEq γ]

/-- `Q` is the set of parts of a partition of `P` (no empty part). -/
def IsPS (P : Finset γ) (Q : Finset (Finset γ)) : Prop :=
  (∀ B ∈ Q, B ⊆ P) ∧ (∀ a ∈ P, ∃ B ∈ Q, a ∈ B) ∧
    (∀ B ∈ Q, ∀ B' ∈ Q, ∀ a ∈ B, a ∈ B' → B = B') ∧ ∅ ∉ Q

open Classical in
/-- The finite set of all part-sets of partitions of `P`. -/
def PSet (P : Finset γ) : Finset (Finset (Finset γ)) := P.powerset.powerset.filter (IsPS P)

theorem mem_PSet {P : Finset γ} {Q : Finset (Finset γ)} : Q ∈ PSet P ↔ IsPS P Q := by
  classical
  simp only [PSet, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h B hB
  exact mem_powerset.2 (h.1 B hB)

theorem sum_finpartition_eq {M : Type*} [AddCommMonoid M] (P : Finset γ)
    (f : Finset (Finset γ) → M) :
    ∑ π : Finpartition P, f π.parts = ∑ Q ∈ PSet P, f Q := by
  rw [← Finset.sum_image (f := f) (s := univ) (g := Finpartition.parts)
    (fun π _ π' _ h => Finpartition.ext h)]
  congr 1
  ext Q
  simp only [mem_image, mem_univ, true_and, mem_PSet]
  constructor
  · rintro ⟨π, rfl⟩
    refine ⟨fun B hB => π.le hB, fun a ha => ?_, fun B hB B' hB' a ha ha' =>
      π.eq_of_mem_parts hB hB' ha ha', π.empty_notMem_parts⟩
    obtain ⟨t, ht, hat⟩ := π.exists_mem ha
    exact ⟨t, ht, hat⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨Finpartition.ofExistsUnique Q h1 (fun a ha => ?_) h4, rfl⟩
    obtain ⟨B, hB, haB⟩ := h2 a ha
    exact ⟨B, ⟨hB, haB⟩, fun B' hB' => (h3 B hB B' hB'.1 a haB hB'.2).symm⟩

theorem PSet_empty : PSet (∅ : Finset γ) = {∅} := by
  ext Q
  simp only [mem_PSet, mem_singleton, IsPS]
  constructor
  · rintro ⟨h1, -, -, h4⟩
    rw [eq_empty_iff_forall_notMem]
    intro B hB
    have := h1 B hB
    rw [subset_empty] at this
    exact h4 (this ▸ hB)
  · rintro rfl
    simp

/-- The part of `Q` containing `q` (as a union, so no choice is needed). -/
def partOf (Q : Finset (Finset γ)) (q : γ) : Finset γ := (Q.filter (fun B => q ∈ B)).biUnion id

theorem partOf_eq {P : Finset γ} {Q : Finset (Finset γ)} (hQ : IsPS P Q) {q : γ} {B : Finset γ}
    (hB : B ∈ Q) (hqB : q ∈ B) : partOf Q q = B := by
  have : Q.filter (fun B => q ∈ B) = {B} := by
    ext X
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hX, hqX⟩; exact hQ.2.2.1 X hX B hB q hqX hqB
    · rintro rfl; exact ⟨hB, hqB⟩
  simp [partOf, this]

/-- Insert `q` into the part `B` of `Q` (`B = ∅` means: as a new singleton). -/
def insPart (q : γ) (Q : Finset (Finset γ)) (B : Finset γ) : Finset (Finset γ) :=
  insert (insert q B) (Q.erase B)

theorem insPart_notMem {P : Finset γ} {Q : Finset (Finset γ)} (hQ : IsPS P Q) {q : γ}
    (hq : q ∉ P) (B : Finset γ) : insert q B ∉ Q.erase B := by
  intro h
  exact hq (hQ.1 _ (mem_of_mem_erase h) (mem_insert_self q B))

theorem notMem_of_mem_PS {P : Finset γ} {Q : Finset (Finset γ)} (hQ : IsPS P Q) {q : γ}
    (hq : q ∉ P) {B : Finset γ} (hB : B ∈ insert ∅ Q) : q ∉ B := by
  rcases mem_insert.1 hB with rfl | hB
  · simp
  · exact fun h => hq (hQ.1 B hB h)

theorem subset_of_mem_PS {P : Finset γ} {Q : Finset (Finset γ)} (hQ : IsPS P Q)
    {B : Finset γ} (hB : B ∈ insert ∅ Q) : B ⊆ P := by
  rcases mem_insert.1 hB with rfl | hB
  · simp
  · exact hQ.1 B hB

theorem isPS_insPart {P : Finset γ} {Q : Finset (Finset γ)} (hQ : IsPS P Q) {q : γ}
    (hq : q ∉ P) {B : Finset γ} (hB : B ∈ insert ∅ Q) : IsPS (insert q P) (insPart q Q B) := by
  obtain ⟨h1, h2, h3, h4⟩ := hQ
  have hBP : B ⊆ P := subset_of_mem_PS ⟨h1, h2, h3, h4⟩ hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases mem_insert.1 hX with rfl | hX
    · exact insert_subset_insert q hBP
    · exact (h1 X (mem_of_mem_erase hX)).trans (subset_insert q P)
  · intro a ha
    rcases mem_insert.1 ha with rfl | ha
    · exact ⟨insert a B, mem_insert_self _ _, mem_insert_self _ _⟩
    · obtain ⟨X, hX, haX⟩ := h2 a ha
      by_cases hXB : X = B
      · subst hXB; exact ⟨insert q X, mem_insert_self _ _, mem_insert_of_mem haX⟩
      · exact ⟨X, mem_insert_of_mem (mem_erase.2 ⟨hXB, hX⟩), haX⟩
  · intro X hX X' hX' a haX haX'
    have key : ∀ Y ∈ Q.erase B, a ∈ Y → a ∉ insert q B := by
      intro Y hY haY haB
      rcases mem_insert.1 haB with rfl | haB
      · exact hq (h1 Y (mem_of_mem_erase hY) haY)
      · rcases mem_insert.1 hB with rfl | hB'
        · simp at haB
        · exact (mem_erase.1 hY).1 (h3 Y (mem_of_mem_erase hY) B hB' a haY haB)
    rcases mem_insert.1 hX with rfl | hX <;> rcases mem_insert.1 hX' with rfl | hX'
    · rfl
    · exact absurd haX (key X' hX' haX')
    · exact absurd haX' (key X hX haX)
    · exact h3 X (mem_of_mem_erase hX) X' (mem_of_mem_erase hX') a haX haX'
  · intro h
    rcases mem_insert.1 h with h | h
    · exact (insert_nonempty q B).ne_empty h.symm
    · exact h4 (mem_of_mem_erase h)

/-- Inverse of `insPart`: remove `q` from its part. -/
def delPart (q : γ) (Q' : Finset (Finset γ)) : Finset (Finset γ) × Finset γ :=
  ((insert ((partOf Q' q).erase q) (Q'.erase (partOf Q' q))).erase ∅, (partOf Q' q).erase q)

theorem delPart_mem {P : Finset γ} {q : γ} (hq : q ∉ P) {Q' : Finset (Finset γ)}
    (hQ' : IsPS (insert q P) Q') :
    IsPS P (delPart q Q').1 ∧ (delPart q Q').2 ∈ insert ∅ (delPart q Q').1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hQ'
  obtain ⟨C, hC, hqC⟩ := h2 q (mem_insert_self q P)
  have hCe : partOf Q' q = C := partOf_eq ⟨h1, h2, h3, h4⟩ hC hqC
  simp only [delPart, hCe]
  have hX : ∀ X ∈ Q'.erase C, X ⊆ P := by
    intro X hX a haX
    have hXC := (mem_erase.1 hX).1
    have := h1 X (mem_of_mem_erase hX) haX
    rcases mem_insert.1 this with rfl | h
    · exact absurd (h3 X (mem_of_mem_erase hX) C hC a haX hqC) hXC
    · exact h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro X hX'
    rcases mem_insert.1 (mem_of_mem_erase hX') with rfl | hX'
    · intro a ha
      obtain ⟨hne, haC⟩ := mem_erase.1 ha
      rcases mem_insert.1 (h1 C hC haC) with h | h
      · exact absurd h hne
      · exact h
    · exact hX X hX'
  · intro a ha
    obtain ⟨X, hXm, haX⟩ := h2 a (mem_insert_of_mem ha)
    have hne : a ≠ q := fun h => hq (h ▸ ha)
    by_cases hXC : X = C
    · subst hXC
      refine ⟨X.erase q, mem_erase.2 ⟨?_, mem_insert_self _ _⟩, mem_erase.2 ⟨hne, haX⟩⟩
      exact ne_empty_of_mem (mem_erase.2 ⟨hne, haX⟩)
    · refine ⟨X, mem_erase.2 ⟨ne_empty_of_mem haX, mem_insert_of_mem (mem_erase.2 ⟨hXC, hXm⟩)⟩,
        haX⟩
  · intro X hX' X' hX'' a haX haX'
    have hXs := mem_of_mem_erase hX'
    have hXs' := mem_of_mem_erase hX''
    rcases mem_insert.1 hXs with rfl | hXs <;> rcases mem_insert.1 hXs' with rfl | hXs'
    · rfl
    · exact absurd (h3 C hC X' (mem_of_mem_erase hXs') a (mem_of_mem_erase haX) haX').symm
        (mem_erase.1 hXs').1
    · exact absurd (h3 X (mem_of_mem_erase hXs) C hC a haX (mem_of_mem_erase haX'))
        (mem_erase.1 hXs).1
    · exact h3 X (mem_of_mem_erase hXs) X' (mem_of_mem_erase hXs') a haX haX'
  · exact notMem_erase _ _
  · by_cases he : C.erase q = ∅
    · rw [he]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_erase.2 ⟨he, mem_insert_self _ _⟩)

theorem delPart_insPart {P : Finset γ} {Q : Finset (Finset γ)} (hQ : IsPS P Q) {q : γ}
    (hq : q ∉ P) {B : Finset γ} (hB : B ∈ insert ∅ Q) : delPart q (insPart q Q B) = (Q, B) := by
  have hC : partOf (insPart q Q B) q = insert q B :=
    partOf_eq (isPS_insPart hQ hq hB) (mem_insert_self _ _) (mem_insert_self _ _)
  have hqB : q ∉ B := notMem_of_mem_PS hQ hq hB
  have hE : (insPart q Q B).erase (insert q B) = Q.erase B := by
    rw [insPart, erase_insert (insPart_notMem hQ hq B)]
  unfold delPart
  rw [hC, erase_insert hqB, hE]
  congr 1
  rcases mem_insert.1 hB with rfl | hB'
  · rw [erase_eq_of_notMem hQ.2.2.2, erase_insert hQ.2.2.2]
  · rw [insert_erase hB', erase_eq_of_notMem hQ.2.2.2]

theorem insPart_delPart {P : Finset γ} {q : γ} (hq : q ∉ P) {Q' : Finset (Finset γ)}
    (hQ' : IsPS (insert q P) Q') : insPart q (delPart q Q').1 (delPart q Q').2 = Q' := by
  obtain ⟨C, hC, hqC⟩ := hQ'.2.1 q (mem_insert_self q P)
  have hCe : partOf Q' q = C := partOf_eq hQ' hC hqC
  simp only [delPart, insPart, hCe, insert_erase hqC]
  have h0 : ∅ ∉ Q'.erase C := fun h => hQ'.2.2.2 (mem_of_mem_erase h)
  have : ((insert (C.erase q) (Q'.erase C)).erase ∅).erase (C.erase q) = Q'.erase C := by
    by_cases he : C.erase q = ∅
    · rw [he, erase_insert h0, erase_eq_of_notMem h0]
    · have hnot : C.erase q ∉ Q'.erase C := by
        intro hm
        obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.1 he
        exact (mem_erase.1 hm).1 (hQ'.2.2.1 _ (mem_of_mem_erase hm) C hC a ha (mem_of_mem_erase ha))
      rw [erase_insert_of_ne he, erase_eq_of_notMem h0, erase_insert hnot]
  rw [this, insert_erase hC]

theorem sum_PSet_insert {M : Type*} [AddCommMonoid M] {q : γ} {P : Finset γ} (hq : q ∉ P)
    (g : Finset (Finset γ) → M) :
    ∑ Q' ∈ PSet (insert q P), g Q' =
      ∑ Q ∈ PSet P, ∑ B ∈ insert ∅ Q, g (insPart q Q B) := by
  have hs := Finset.sum_sigma (σ := fun _ : Finset (Finset γ) => Finset γ) (PSet P)
    (fun Q => insert ∅ Q) (fun x => g (insPart q x.1 x.2))
  rw [← hs]
  symm
  refine Finset.sum_bij' (fun x _ => insPart q x.1 x.2) (fun Q' _ => ⟨(delPart q Q').1, (delPart q Q').2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨Q, B⟩ hx
    rw [mem_sigma, mem_PSet] at hx
    exact mem_PSet.2 (isPS_insPart hx.1 hq hx.2)
  · intro Q' hQ'
    rw [mem_PSet] at hQ'
    rw [mem_sigma, mem_PSet]
    exact delPart_mem hq hQ'
  · rintro ⟨Q, B⟩ hx
    rw [mem_sigma, mem_PSet] at hx
    have := delPart_insPart hx.1 hq hx.2
    simp only [this]
  · intro Q' hQ'
    rw [mem_PSet] at hQ'
    exact insPart_delPart hq hQ'

theorem prod_insPart {M : Type*} [CommMonoid M] {P : Finset γ} {Q : Finset (Finset γ)}
    (hQ : IsPS P Q) {q : γ} (hq : q ∉ P) (B : Finset γ) (f : Finset γ → M) :
    ∏ X ∈ insPart q Q B, f X = f (insert q B) * ∏ X ∈ Q.erase B, f X := by
  rw [insPart, prod_insert (insPart_notMem hQ hq B)]

theorem card_insPart {P : Finset γ} {Q : Finset (Finset γ)} (hQ : IsPS P Q) {q : γ}
    (hq : q ∉ P) {B : Finset γ} (hB : B ∈ Q) : (insPart q Q B).card = Q.card := by
  rw [insPart, card_insert_of_notMem (insPart_notMem hQ hq B), card_erase_of_mem hB]
  have : 0 < Q.card := card_pos.2 ⟨B, hB⟩
  omega

theorem card_insPart_empty {P : Finset γ} {Q : Finset (Finset γ)} (hQ : IsPS P Q) {q : γ}
    (hq : q ∉ P) : (insPart q Q ∅).card = Q.card + 1 := by
  rw [insPart, card_insert_of_notMem (insPart_notMem hQ hq ∅), erase_eq_of_notMem hQ.2.2.2]

theorem card_pos_of_PS {P : Finset γ} (hP : P.Nonempty) {Q : Finset (Finset γ)} (hQ : IsPS P Q) :
    0 < Q.card := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨B, hB, -⟩ := hQ.2.1 a ha
  exact card_pos.2 ⟨B, hB⟩

end PartSets

/-! ## Faà di Bruno for `F` and for `ln F`, indexed by positions -/

section FdB

variable {γ : Type*} [DecidableEq γ]

/-- Mixed derivative along the labels of a set of positions. -/
def dSet (t : γ → Fin n) (P : Finset γ) (F : 𝔸) : 𝔸 := dList (P.toList.map t) F

/-- `∂_{t(B)} ln F` for a set of positions `B` (zero for `B = ∅`). -/
def ellS (t : γ → Fin n) (F : 𝔸) (B : Finset γ) : 𝔸 := ellL F (B.toList.map t)

theorem dSet_empty (t : γ → Fin n) (F : 𝔸) : dSet t ∅ F = F := by simp [dSet, dList_nil]

theorem dSet_insert (t : γ → Fin n) {q : γ} {P : Finset γ} (hq : q ∉ P) (F : 𝔸) :
    dSet t (insert q P) F = pderiv (t q) (dSet t P F) :=
  dList_perm ((toList_insert hq).map t) F

theorem dSet_singleton (t : γ → Fin n) (q : γ) (F : 𝔸) : dSet t {q} F = pderiv (t q) F := by
  simp [dSet, dList_cons, dList_nil]

theorem ellS_singleton (t : γ → Fin n) (F : 𝔸) (q : γ) : ellS t F {q} = lamF F (t q) := by
  simp [ellS, ellL, dList_nil]

theorem ellS_insert (t : γ → Fin n) (F : 𝔸) {q : γ} {B : Finset γ} (hq : q ∉ B)
    (hB : B.Nonempty) : ellS t F (insert q B) = pderiv (t q) (ellS t F B) := by
  unfold ellS
  rw [ellL_perm F ((toList_insert hq).map t), List.map_cons, pderiv_ellL]
  simpa using hB.ne_empty

theorem pderiv_prod {ι : Type*} [DecidableEq ι] (i : Fin n) (s : Finset ι) (f : ι → 𝔸) :
    pderiv i (∏ a ∈ s, f a) = (∑ a ∈ s, pderiv i (f a) * ∏ b ∈ s.erase a, f b : 𝔸) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Derivation.leibniz, ih, sum_insert ha, erase_insert ha, smul_eq_mul,
      smul_eq_mul, mul_sum]
    rw [add_comm]
    congr 1
    · exact mul_comm _ _
    refine sum_congr rfl fun b hb => ?_
    have hba : b ≠ a := fun h => ha (h ▸ hb)
    rw [erase_insert_of_ne (Ne.symm hba), prod_insert (fun h => ha (mem_of_mem_erase h))]
    ring

theorem mul_lamF {F : 𝔸} (hF : constantCoeff F ≠ 0) (i : Fin n) :
    F * lamF F i = pderiv i F := by
  rw [lamF, mul_comm, mul_assoc, MvPowerSeries.inv_mul_cancel F hF, mul_one]

/-- Faà di Bruno: `∂_{t(P)} F = F · ∑_π ∏_{B ∈ π} ∂_{t(B)} ln F`. -/
theorem dSet_FdB (t : γ → Fin n) {F : 𝔸} (hF : constantCoeff F ≠ 0) (P : Finset γ) :
    dSet t P F = F * ∑ Q ∈ PSet P, ∏ B ∈ Q, ellS t F B := by
  induction P using Finset.induction_on with
  | empty => simp [PSet_empty, dSet_empty]
  | insert q P hq ih =>
    rw [dSet_insert t hq, ih, sum_PSet_insert hq, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      ← mul_lamF hF, map_sum, mul_sum, sum_mul, ← sum_add_distrib]
    conv_rhs => rw [mul_sum]
    refine sum_congr rfl fun Q hQ => ?_
    rw [mem_PSet] at hQ
    rw [sum_insert hQ.2.2.2, prod_insPart hQ hq, erase_eq_of_notMem hQ.2.2.2, insert_empty_eq,
      ellS_singleton, pderiv_prod]
    have : ∀ B ∈ Q, ellS t F (insert q B) = pderiv (t q) (ellS t F B) := fun B hB =>
      ellS_insert t F (fun h => hq (hQ.1 B hB h)) (ne_empty_iff_nonempty.1 fun h => hQ.2.2.2 (h ▸ hB))
    have h2 : ∑ B ∈ Q, ∏ X ∈ insPart q Q B, ellS t F X =
        ∑ B ∈ Q, pderiv (t q) (ellS t F B) * ∏ X ∈ Q.erase B, ellS t F X :=
      sum_congr rfl fun B hB => by rw [prod_insPart hQ hq, this B hB]
    rw [h2]
    ring

/-- Coefficients of the log series. -/
def cc (k : ℕ) : ℝ := (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ)

theorem cc_succ {k : ℕ} (hk : 1 ≤ k) : cc (k + 1) = -(k : ℝ) * cc k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [cc, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
  push_cast
  ring

theorem cc_one : cc 1 = 1 := by simp [cc]

theorem pderiv_inv_pow (i : Fin n) (G : 𝔸) (k : ℕ) :
    pderiv i (G⁻¹ ^ k) = -((k : ℝ) • (G⁻¹ ^ (k + 1) * pderiv i G)) := by
  rcases k with _ | k
  · simp
  · rw [Derivation.leibniz_pow, pderiv_inv', smul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, ← smul_neg]
    congr 1
    rw [Nat.add_sub_cancel]
    ring

/-- Logarithmic Faà di Bruno:
`∂_{t(P)} ln G = ∑_π (-1)^{|π|-1} (|π|-1)! ∏_{B ∈ π} ∂_{t(B)} G · G^{-|π|}`. -/
theorem ellS_logFdB (t : γ → Fin n) (G : 𝔸) (p0 : γ) :
    ∀ P : Finset γ, p0 ∉ P → ellS t G (insert p0 P) =
      ∑ Q ∈ PSet (insert p0 P), cc Q.card • ((∏ B ∈ Q, dSet t B G) * G⁻¹ ^ Q.card) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _
    rw [sum_PSet_insert (notMem_empty p0), PSet_empty, sum_singleton]
    simp [insPart, cc_one, dSet_singleton, lamF, ellS_singleton]
  | insert q P hq ih =>
    intro hp0
    have hqp : q ≠ p0 := fun h => hp0 (h ▸ mem_insert_self q P)
    have hp0' : p0 ∉ P := fun h => hp0 (mem_insert_of_mem h)
    have hq' : q ∉ insert p0 P := by
      rw [mem_insert, not_or]; exact ⟨hqp, hq⟩
    rw [insert_comm p0 q P, ellS_insert t G hq' (insert_nonempty _ _), ih hp0',
      sum_PSet_insert hq', map_sum]
    refine sum_congr rfl fun Q hQ => ?_
    rw [mem_PSet] at hQ
    have hk := card_pos_of_PS (insert_nonempty p0 P) hQ
    rw [sum_insert hQ.2.2.2, card_insPart_empty hQ hq', prod_insPart hQ hq',
      erase_eq_of_notMem hQ.2.2.2, insert_empty_eq, dSet_singleton, cc_succ hk]
    have h2 : ∑ B ∈ Q, cc (insPart q Q B).card •
          ((∏ X ∈ insPart q Q B, dSet t X G) * G⁻¹ ^ (insPart q Q B).card) =
        ∑ B ∈ Q, cc Q.card •
          ((pderiv (t q) (dSet t B G) * ∏ X ∈ Q.erase B, dSet t X G) * G⁻¹ ^ Q.card) :=
      sum_congr rfl fun B hB => by
        rw [card_insPart hQ hq' hB, prod_insPart hQ hq',
          dSet_insert t (notMem_of_mem_PS hQ hq' (mem_insert_of_mem hB))]
    rw [h2, ← smul_sum, ← sum_mul, Derivation.map_smul, Derivation.leibniz, pderiv_prod,
      pderiv_inv_pow]
    simp only [smul_eq_mul, smul_eq_C_mul, map_mul, map_neg, map_natCast]
    ring

end FdB

/-! ## Moments from cumulants, eq. (21) -/

section Moment

theorem perm_univ_toList_subtype {γ : Type*} (B : Finset γ) :
    ((univ : Finset B).toList.map Subtype.val).Perm B.toList := by
  rw [List.perm_ext_iff_of_nodup ((nodup_toList _).map Subtype.val_injective) (nodup_toList _)]
  intro a
  simp

theorem cumT_eq_cum {S : Finset (Cube n)} (hS : S.Nonempty) {γ : Type*} (B : Finset γ)
    (t : γ → Fin n) : cumT S (fun q : B => t q) = cum S (B.toList.map t) := by
  unfold cumT
  apply cum_perm hS
  have := (perm_univ_toList_subtype B).map t
  rwa [List.map_map] at this

theorem constantCoeff_ellS {S : Finset (Cube n)} {γ : Type*} (B : Finset γ) (t : γ → Fin n) :
    constantCoeff (ellS t (Tser S) B) = cum S (B.toList.map t) := by
  rw [cum_eq_ellL]; rfl

theorem constantCoeff_dSet_Tser {S : Finset (Cube n)} (hS : S.Nonempty) {γ : Type*} [Fintype γ]
    [DecidableEq γ] (t : γ → Fin n) :
    constantCoeff (dSet t (univ : Finset γ) (Tser S)) = fmomOn S t := by
  rw [dSet, fmom_list hS, fmomOn]
  have hiff : (univ.toList.map t).Nodup ↔ Function.Injective t := by
    rw [List.nodup_map_iff_inj_on (nodup_toList _)]
    simp [Function.Injective]
  by_cases ht : Function.Injective t
  · rw [ite_eq_left (hiff.2 ht), ite_eq_left ht, List.toFinset_map, toList_toFinset]
  · rw [ite_eq_right (fun h => ht (hiff.1 h)), ite_eq_right ht]

theorem moment_cumulant {S : Finset (Cube n)} (hS : S.Nonempty) {γ : Type*} [Fintype γ]
    [DecidableEq γ] (t : γ → Fin n) :
    fmomOn S t = ∑ π : Finpartition (univ : Finset γ), ∏ B ∈ π.parts, cumT S (fun q : B => t q) := by
  have hT : constantCoeff (Tser S) ≠ 0 := by rw [constantCoeff_Tser hS]; exact one_ne_zero
  rw [← constantCoeff_dSet_Tser hS, dSet_FdB t hT, map_mul, constantCoeff_Tser hS, one_mul,
    map_sum, sum_finpartition_eq (univ : Finset γ)
      (fun Q => ∏ B ∈ Q, cumT S (fun q : B => t q))]
  refine sum_congr rfl fun Q _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun B _ => ?_
  rw [constantCoeff_ellS, cumT_eq_cum hS]

end Moment

theorem cumT_eq_Kten {S : Finset (Cube n)} (hS : S.Nonempty) {σ : Type*} [Fintype σ]
    [DecidableEq σ] {s : ℕ} (e : σ ≃ Fin s) (u : σ → Fin n) :
    cumT S u = Kten S s (u ∘ e.symm) := by
  unfold cumT Kten
  apply cum_perm hS
  rw [← List.map_ofFn]
  apply List.Perm.map
  rw [List.perm_ext_iff_of_nodup (nodup_toList _)
    (List.nodup_ofFn.2 e.symm.injective)]
  intro a
  simp only [mem_toList, mem_univ, List.mem_ofFn, true_iff]
  exact ⟨e a, by simp⟩

/-! ## The generating function `F_x`, averages of series, Wick polynomials, eq. (9) -/

section Wick

/-- `F_x(z) = ∏_i (1 + x_i z_i)`. -/
def Fx (x : Cube n) : 𝔸 := ∏ i, (1 + C (sgn (x i)) * X i)

/-- Average of a family of series over a cell. -/
def pavg (S : Finset (Cube n)) (f : Cube n → 𝔸) : 𝔸 := (S.card : ℝ)⁻¹ • ∑ x ∈ S, f x

theorem prod_C_mul_X (K : Finset (Fin n)) (a : Fin n → ℝ) :
    ∏ i ∈ K, (C (a i) * X i : 𝔸) = monomial (sqf K) (∏ i ∈ K, a i) := by
  induction K using Finset.induction_on with
  | empty => simp [sqf]
  | insert i K hi ih =>
    rw [prod_insert hi, ih, prod_insert hi, sqf_insert hi, X_def, ← monomial_zero_eq_C_apply,
      monomial_mul_monomial, monomial_mul_monomial, zero_add, mul_one]

theorem Fx_eq_sum (x : Cube n) : Fx x = ∑ K : Finset (Fin n), monomial (sqf K) (chi K x) := by
  rw [Fx]
  have : ∀ i : Fin n, (1 + C (sgn (x i)) * X i : 𝔸) = C (sgn (x i)) * X i + 1 :=
    fun i => add_comm _ _
  simp only [this]
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun K _ => ?_
  rw [prod_const_one, mul_one, prod_C_mul_X]
  rfl

theorem coeff_Fx (x : Cube n) (e : Fin n →₀ ℕ) :
    coeff e (Fx x) = ∑ K : Finset (Fin n), if e = sqf K then chi K x else 0 := by
  classical
  rw [Fx_eq_sum, map_sum]
  simp only [coeff_monomial]

theorem coeff_pavg (S : Finset (Cube n)) (f : Cube n → 𝔸) (e : Fin n →₀ ℕ) :
    coeff e (pavg S f) = avgOn S (fun x => coeff e (f x)) := by
  rw [pavg, map_smul, map_sum, avgOn, smul_eq_mul, div_eq_inv_mul]

theorem Tser_eq_pavg (S : Finset (Cube n)) : Tser S = pavg S Fx := by
  ext e
  rw [coeff_Tser, coeff_pavg]
  simp only [coeff_Fx]
  rw [avgOn_sum]
  refine sum_congr rfl fun K _ => ?_
  split_ifs
  · rfl
  · simp [avgOn]

theorem pavg_mul_right (S : Finset (Cube n)) (f : Cube n → 𝔸) (H : 𝔸) :
    pavg S (fun x => f x * H) = pavg S f * H := by
  rw [pavg, pavg, ← sum_mul, smul_mul_assoc]

theorem pderiv_pavg (i : Fin n) (S : Finset (Cube n)) (f : Cube n → 𝔸) :
    pderiv i (pavg S f) = pavg S (fun x => pderiv i (f x)) := by
  rw [pavg, pavg, Derivation.map_smul, map_sum]

theorem sqf_le_sqf_iff {I K : Finset (Fin n)} : sqf K ≤ sqf I ↔ K ⊆ I := by
  constructor
  · intro h j hj
    have := h j
    rw [sqf_apply, sqf_apply, ite_eq_left hj] at this
    by_contra hjI
    rw [ite_eq_right hjI] at this
    omega
  · intro h j
    rw [sqf_apply, sqf_apply]
    split_ifs with h1 h2 <;> first | omega | exact absurd (h h1) h2

theorem sqf_sub {I K : Finset (Fin n)} (h : K ⊆ I) : sqf I - sqf K = sqf (I \ K) := by
  ext j
  rw [Finsupp.coe_tsub, Pi.sub_apply, sqf_apply, sqf_apply, sqf_apply]
  simp only [mem_sdiff]
  by_cases hK : j ∈ K
  · simp [hK, h hK]
  · by_cases hI : j ∈ I <;> simp [hK, hI]

theorem coeff_sqf_monomial_mul (I K : Finset (Fin n)) (c : ℝ) (F : 𝔸) :
    coeff (sqf I) (monomial (sqf K) c * F) = if K ⊆ I then c * coeff (sqf (I \ K)) F else 0 := by
  rw [coeff_monomial_mul]
  by_cases h : K ⊆ I
  · rw [ite_eq_left (sqf_le_sqf_iff.2 h), ite_eq_left h, sqf_sub h]
  · rw [ite_eq_right (fun h' => h (sqf_le_sqf_iff.1 h')), ite_eq_right h]

theorem coeff_sqf_sum_mul (I : Finset (Fin n)) (c : Finset (Fin n) → ℝ) (F : 𝔸) :
    coeff (sqf I) ((∑ K : Finset (Fin n), monomial (sqf K) (c K)) * F) =
      ∑ K ∈ I.powerset, c K * coeff (sqf (I \ K)) F := by
  rw [sum_mul, map_sum]
  simp only [coeff_sqf_monomial_mul]
  rw [← sum_filter]
  congr 1
  ext K
  simp

theorem wick_eq_coeff (S : Finset (Cube n)) (I : Finset (Fin n)) (x : Cube n) :
    wick S I x = coeff (sqf I) (Fx x * (Tser S)⁻¹) := by
  rw [Fx_eq_sum, coeff_sqf_sum_mul]
  rfl

theorem wick_empty {S : Finset (Cube n)} (hS : S.Nonempty) (x : Cube n) : wick S ∅ x = 1 := by
  simp only [wick, wickR, powerset_empty, sum_singleton, prod_empty, one_mul, sdiff_self,
    bot_eq_empty, cinv, sqf_empty, coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_Tser_inv hS

/-- `E_μ W_I = 0` for `I ≠ ∅` (eq. (9)). -/
theorem avg_wick {S : Finset (Cube n)} (hS : S.Nonempty) {I : Finset (Fin n)} (hI : I.Nonempty) :
    avgOn S (wick S I) = 0 := by
  have : wick S I = fun x => coeff (sqf I) (Fx x * (Tser S)⁻¹) := funext (wick_eq_coeff S I)
  rw [this, ← coeff_pavg, pavg_mul_right, ← Tser_eq_pavg,
    MvPowerSeries.mul_inv_cancel _ (by rw [constantCoeff_Tser hS]; exact one_ne_zero),
    coeff_one, ite_eq_right]
  intro h
  obtain ⟨i, hi⟩ := hI
  have := congrArg (fun e : Fin n →₀ ℕ => e i) h
  simp [sqf_apply, hi] at this

/-- Discrete partial derivative in the coordinate `s`; for a function affine in `u s` (such as a
Wick polynomial) it is the partial derivative. -/
def mdiff (s : Fin n) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun u => f (Function.update u s 1) - f (Function.update u s 0)

/-- Iterated discrete partial derivative along a list of coordinates. -/
def mdiffL : List (Fin n) → ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℝ)
  | [], f => f
  | s :: L, f => mdiff s (mdiffL L f)

theorem prod_update_of_notMem {J : Finset (Fin n)} {s : Fin n} (hs : s ∉ J) (u : Fin n → ℝ)
    (r : ℝ) : ∏ j ∈ J, Function.update u s r j = ∏ j ∈ J, u j :=
  prod_congr rfl fun j hj => Function.update_of_ne (fun h : j = s => hs (h ▸ hj)) _ _

theorem wickR_update_of_notMem (S : Finset (Cube n)) {I : Finset (Fin n)} {s : Fin n}
    (hs : s ∉ I) (u : Fin n → ℝ) (r : ℝ) : wickR S I (Function.update u s r) = wickR S I u := by
  unfold wickR
  refine sum_congr rfl fun J hJ => ?_
  rw [prod_update_of_notMem (fun h => hs (mem_powerset.1 hJ h))]

/-- `W_I` is affine in `u_s`, with slope `W_{I∖s}`. -/
theorem wickR_update_of_mem (S : Finset (Cube n)) {I : Finset (Fin n)} {s : Fin n}
    (hs : s ∈ I) (u : Fin n → ℝ) (r : ℝ) :
    wickR S I (Function.update u s r) =
      r * wickR S (I.erase s) u + ∑ J ∈ (I.erase s).powerset, (∏ j ∈ J, u j) * cinv S (I \ J) := by
  have hI : I = insert s (I.erase s) := (insert_erase hs).symm
  have hs' : s ∉ I.erase s := notMem_erase s I
  unfold wickR
  conv_lhs => rw [hI, sum_powerset_insert hs', ← hI]
  rw [add_comm, mul_sum]
  congr 1
  · refine sum_congr rfl fun J hJ => ?_
    have hsJ : s ∉ J := fun h => hs' (mem_powerset.1 hJ h)
    rw [prod_insert hsJ, Function.update_self, prod_update_of_notMem hsJ]
    have : I \ insert s J = I.erase s \ J := by
      ext a; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; tauto
    rw [this]; ring
  · refine sum_congr rfl fun J hJ => ?_
    rw [prod_update_of_notMem (fun h => hs' (mem_powerset.1 hJ h))]

/-- `∂_s W_I = W_{I∖s}` for `s ∈ I` (p. 6, from (9)). -/
theorem wickR_mdiff_mem (S : Finset (Cube n)) {I : Finset (Fin n)} {s : Fin n} (hs : s ∈ I) :
    mdiff s (wickR S I) = wickR S (I.erase s) := by
  funext u
  rw [mdiff, wickR_update_of_mem S hs, wickR_update_of_mem S hs]
  ring

/-- `∂_s W_I = 0` for `s ∉ I`. -/
theorem wickR_mdiff_not (S : Finset (Cube n)) {I : Finset (Fin n)} {s : Fin n} (hs : s ∉ I) :
    mdiff s (wickR S I) = 0 := by
  funext u
  rw [mdiff, wickR_update_of_notMem S hs, wickR_update_of_notMem S hs, sub_self]
  rfl

theorem mdiff_zero (s : Fin n) : mdiff s (0 : (Fin n → ℝ) → ℝ) = 0 := by
  funext u; simp [mdiff]

/-- `∂_S W_I = W_{I∖S}` when `S ⊆ I`, and zero otherwise (p. 6, from (9)). -/
theorem wickR_mdiffL (S : Finset (Cube n)) (I : Finset (Fin n)) {L : List (Fin n)}
    (hL : L.Nodup) :
    mdiffL L (wickR S I) = if L.toFinset ⊆ I then wickR S (I \ L.toFinset) else 0 := by
  induction L with
  | nil => simp [mdiffL]
  | cons s L ih =>
    rw [List.nodup_cons] at hL
    rw [mdiffL, ih hL.2, List.toFinset_cons]
    have hsL : s ∉ L.toFinset := by simpa using hL.1
    by_cases hLI : L.toFinset ⊆ I
    · rw [ite_eq_left hLI]
      by_cases hsI : s ∈ I
      · have hm : s ∈ I \ L.toFinset := mem_sdiff.2 ⟨hsI, hsL⟩
        rw [wickR_mdiff_mem S hm, ite_eq_left (insert_subset hsI hLI)]
        congr 1
        ext a; simp only [mem_erase, mem_sdiff, mem_insert, not_or]; tauto
      · rw [wickR_mdiff_not S (fun h => hsI (mem_sdiff.1 h).1),
          ite_eq_right (fun h => hsI (h (mem_insert_self s _)))]
    · rw [ite_eq_right hLI, mdiff_zero, ite_eq_right (fun h => hLI ((subset_insert s _).trans h))]

end Wick

/-! ## Restriction to the variables of a set of sites -/

section Res

/-- The exponent `e` is supported in `W`. -/
def InW (W : Finset (Fin n)) (e : Fin n →₀ ℕ) : Prop := ∀ i, i ∉ W → e i = 0

instance (W : Finset (Fin n)) (e : Fin n →₀ ℕ) : Decidable (InW W e) := by
  unfold InW; infer_instance

/-- Set every variable outside `W` to zero. -/
def resFun (W : Finset (Fin n)) (F : 𝔸) : 𝔸 := fun e => if InW W e then coeff e F else 0

theorem coeff_resFun (W : Finset (Fin n)) (F : 𝔸) (e : Fin n →₀ ℕ) :
    coeff e (resFun W F) = if InW W e then coeff e F else 0 := rfl

theorem InW_of_le {W : Finset (Fin n)} {a e : Fin n →₀ ℕ} (h : a ≤ e) (he : InW W e) :
    InW W a := fun i hi => Nat.eq_zero_of_le_zero (he i hi ▸ h i)

theorem InW_zero (W : Finset (Fin n)) : InW W 0 := fun _ _ => rfl

theorem InW_sqf {W A : Finset (Fin n)} (h : A ⊆ W) : InW W (sqf A) := fun i hi => by
  rw [sqf_apply, ite_eq_right (fun hA => hi (h hA))]

/-- Restriction to the variables in `W`, as a ring homomorphism. -/
def res (W : Finset (Fin n)) : 𝔸 →+* 𝔸 where
  toFun := resFun W
  map_one' := by
    classical
    ext e
    rw [coeff_resFun, coeff_one]
    split_ifs with h1 h2 h2 <;> first | rfl | (subst h2; exact absurd (InW_zero W) h1)
  map_mul' := by
    classical
    intro F G
    ext e
    rw [coeff_resFun, coeff_mul, coeff_mul]
    split_ifs with he
    · refine sum_congr rfl fun p hp => ?_
      rw [mem_antidiagonal] at hp
      rw [coeff_resFun, coeff_resFun, ite_eq_left (InW_of_le (hp ▸ le_self_add) he),
        ite_eq_left (InW_of_le (hp ▸ le_add_self) he)]
    · symm
      refine sum_eq_zero fun p hp => ?_
      rw [mem_antidiagonal] at hp
      simp only [InW, not_forall] at he
      obtain ⟨i, hi, hei⟩ := he
      rw [coeff_resFun, coeff_resFun]
      by_cases h1 : p.1 i = 0
      · have h2 : p.2 i ≠ 0 := by
          intro h2; apply hei; rw [← hp, add_apply, h1, h2]
        rw [ite_eq_right (show ¬ InW W p.2 from fun h => h2 (h i hi)), mul_zero]
      · rw [ite_eq_right (show ¬ InW W p.1 from fun h => h1 (h i hi)), zero_mul]
  map_zero' := by ext e; simp [coeff_resFun]
  map_add' := by
    intro F G; ext e
    simp only [coeff_resFun, map_add]
    split_ifs <;> simp

theorem coeff_res (W : Finset (Fin n)) (F : 𝔸) (e : Fin n →₀ ℕ) :
    coeff e (res W F) = if InW W e then coeff e F else 0 := rfl

theorem coeff_res_of {W : Finset (Fin n)} {e : Fin n →₀ ℕ} (h : InW W e) (F : 𝔸) :
    coeff e (res W F) = coeff e F := by rw [coeff_res, ite_eq_left h]

theorem constantCoeff_res (W : Finset (Fin n)) (F : 𝔸) :
    constantCoeff (res W F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_res_of (InW_zero W)]

theorem res_smul (W : Finset (Fin n)) (c : ℝ) (F : 𝔸) : res W (c • F) = c • res W F := by
  ext e; simp only [coeff_res, map_smul, smul_eq_mul]; split_ifs <;> simp

theorem res_C (W : Finset (Fin n)) (a : ℝ) : res W (C a) = C a := by
  rw [← mul_one (C a), ← smul_eq_C_mul, res_smul, map_one]

theorem res_X (W : Finset (Fin n)) (i : Fin n) :
    res W (X i) = if i ∈ W then X i else 0 := by
  classical
  by_cases hi : i ∈ W
  · rw [ite_eq_left hi]
    ext e
    rw [coeff_res]
    by_cases he : InW W e
    · rw [ite_eq_left he]
    · rw [ite_eq_right he, coeff_X, ite_eq_right]
      intro h
      apply he
      rw [h]
      intro j hj
      rw [Finsupp.single_apply, ite_eq_right]
      exact fun h' => hj (h' ▸ hi)
  · rw [ite_eq_right hi]
    ext e
    rw [coeff_res, coeff_zero, coeff_X]
    split_ifs with h1 h2
    · subst h2; have := h1 i hi; simp at this
    · rfl
    · rfl

theorem res_res (W : Finset (Fin n)) (F : 𝔸) : res W (res W F) = res W F := by
  ext e; simp only [coeff_res]; split_ifs <;> rfl

theorem res_inv (W : Finset (Fin n)) {F : 𝔸} (hF : constantCoeff F ≠ 0) :
    res W F⁻¹ = (res W F)⁻¹ := by
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by rwa [constantCoeff_res]), ← map_mul,
    MvPowerSeries.inv_mul_cancel _ hF, map_one]

theorem pderiv_res_mem {W : Finset (Fin n)} {i : Fin n} (hi : i ∈ W) (F : 𝔸) :
    pderiv i (res W F) = res W (pderiv i F) := by
  ext e
  rw [coeff_pderiv, coeff_res, coeff_res, coeff_pderiv]
  have : InW W (e + Finsupp.single i 1) ↔ InW W e := by
    constructor
    · intro h j hj; have := h j hj
      rw [add_apply] at this; omega
    · intro h j hj
      rw [add_apply, h j hj, Finsupp.single_apply, ite_eq_right (show ¬ j = i from fun h => hj (h ▸ hi))]
      rfl
  by_cases h : InW W e
  · rw [ite_eq_left (this.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (this.1 h')), ite_eq_right h, zero_mul]

theorem pderiv_res_not {W : Finset (Fin n)} {i : Fin n} (hi : i ∉ W) (F : 𝔸) :
    pderiv i (res W F) = 0 := by
  ext e
  rw [coeff_pderiv, coeff_res, ite_eq_right, zero_mul, coeff_zero]
  intro h
  have := h i hi
  simp at this

theorem dList_res (W : Finset (Fin n)) (F : 𝔸) (L : List (Fin n)) :
    dList L (res W F) = if ∀ j ∈ L, j ∈ W then res W (dList L F) else 0 := by
  induction L with
  | nil => simp [dList_nil]
  | cons j L ih =>
    rw [dList_cons, ih]
    by_cases hL : ∀ k ∈ L, k ∈ W
    · rw [ite_eq_left hL]
      by_cases hj : j ∈ W
      · rw [pderiv_res_mem hj, ite_eq_left (by simpa [hj] using hL), dList_cons]
      · rw [pderiv_res_not hj, ite_eq_right (by simp [hj])]
    · rw [ite_eq_right hL, map_zero, ite_eq_right (by simp only [List.mem_cons, forall_eq_or_imp]; tauto)]

theorem res_Fx (W : Finset (Fin n)) (x : Cube n) :
    res W (Fx x) = ∏ i ∈ W, (1 + C (sgn (x i)) * X i) := by
  rw [Fx, map_prod]
  simp only [map_add, map_one, map_mul, res_C, res_X]
  rw [← prod_filter_mul_prod_filter_not univ (fun i => i ∈ W)]
  have h1 : ∏ i ∈ univ.filter (fun i => i ∈ W),
      (1 + C (sgn (x i)) * (if i ∈ W then X i else 0) : 𝔸) =
      ∏ i ∈ W, (1 + C (sgn (x i)) * X i) := by
    rw [filter_mem_eq_inter, univ_inter]
    exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  have h2 : ∏ i ∈ univ.filter (fun i => i ∉ W),
      (1 + C (sgn (x i)) * (if i ∈ W then X i else 0) : 𝔸) = 1 :=
    prod_eq_one fun i hi => by rw [ite_eq_right (mem_filter.1 hi).2]; simp
  rw [h1, h2, mul_one]

theorem res_Fx_union {U V : Finset (Fin n)} (hUV : Disjoint U V) (x : Cube n) :
    res U (Fx x) * res V (Fx x) = res (U ∪ V) (Fx x) := by
  rw [res_Fx, res_Fx, res_Fx, prod_union hUV]

theorem pderiv_Fx (i : Fin n) (x : Cube n) :
    pderiv i (Fx x) = C (sgn (x i)) * res (univ.erase i) (Fx x) := by
  classical
  rw [res_Fx, Fx, pderiv_prod, sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem coeff_res_mul_res {U V A : Finset (Fin n)} (hUV : Disjoint U V) (hA : A ⊆ U ∪ V)
    (P Q : 𝔸) :
    coeff (sqf A) (res U P * res V Q) = coeff (sqf (A ∩ U)) P * coeff (sqf (A ∩ V)) Q := by
  classical
  have hsum : sqf (A ∩ U) + sqf (A ∩ V) = sqf A := by
    ext j
    rw [add_apply, sqf_apply, sqf_apply, sqf_apply]
    simp only [mem_inter]
    by_cases hjA : j ∈ A
    · rcases mem_union.1 (hA hjA) with hU | hV
      · have : j ∉ V := disjoint_left.1 hUV hU
        simp [hjA, hU, this]
      · have : j ∉ U := disjoint_right.1 hUV hV
        simp [hjA, hV, this]
    · simp [hjA]
  rw [coeff_mul, sum_eq_single (sqf (A ∩ U), sqf (A ∩ V))]
  · rw [coeff_res_of (InW_sqf inter_subset_right), coeff_res_of (InW_sqf inter_subset_right)]
  · rintro ⟨a, b⟩ hp hne
    rw [mem_antidiagonal] at hp
    rw [coeff_res, coeff_res]
    by_cases ha : InW U a
    · by_cases hb : InW V b
      · exfalso
        apply hne
        have hj : ∀ j, a j = sqf (A ∩ U) j ∧ b j = sqf (A ∩ V) j := by
          intro j
          have hpj := congrArg (fun e : Fin n →₀ ℕ => e j) hp
          have hsj := congrArg (fun e : Fin n →₀ ℕ => e j) hsum
          simp only [add_apply] at hpj hsj
          by_cases hU : j ∈ U
          · have hV : j ∉ V := disjoint_left.1 hUV hU
            have h1 := hb j hV
            have h2 : sqf (A ∩ V) j = 0 := by rw [sqf_apply, ite_eq_right (fun h => hV (mem_inter.1 h).2)]
            omega
          · have h1 := ha j hU
            have h2 : sqf (A ∩ U) j = 0 := by rw [sqf_apply, ite_eq_right (fun h => hU (mem_inter.1 h).2)]
            omega
        exact Prod.ext (Finsupp.ext fun j => (hj j).1) (Finsupp.ext fun j => (hj j).2)
      · rw [ite_eq_right hb, mul_zero]
    · rw [ite_eq_right ha, zero_mul]
  · intro h; exact absurd (mem_antidiagonal.2 hsum) h

end Res

/-! ## `K(i, J) = E X_i W_J` (p. 7) -/

section Distinct

theorem res_pavg (W : Finset (Fin n)) (S : Finset (Cube n)) (f : Cube n → 𝔸) :
    res W (pavg S f) = pavg S (fun x => res W (f x)) := by
  rw [pavg, pavg, res_smul, map_sum]

theorem cum_distinct {S : Finset (Cube n)} (hS : S.Nonempty) (i : Fin n) (J : List (Fin n))
    (hnd : (i :: J).Nodup) :
    cum S (i :: J) = avgOn S (fun x => sgn (x i) * wick S J.toFinset x) := by
  rw [List.nodup_cons] at hnd
  obtain ⟨hiJ, hJ⟩ := hnd
  have hJW : J.toFinset ⊆ univ.erase i := by
    intro j hj
    rw [List.mem_toFinset] at hj
    exact mem_erase.2 ⟨fun h => hiJ (h ▸ hj), mem_univ _⟩
  show constantCoeff (dList J (lam S i)) = _
  rw [constantCoeff_dList_nodup _ hJ, lam]
  have hD : pderiv i (Tser S) = pavg S (fun x => C (sgn (x i)) * res (univ.erase i) (Fx x)) := by
    conv_lhs => rw [Tser_eq_pavg]
    rw [pderiv_pavg]
    simp only [pderiv_Fx]
  rw [hD, ← pavg_mul_right, coeff_pavg]
  congr 1
  funext x
  rw [mul_assoc, coeff_C_mul, wick_eq_coeff]
  congr 1
  rw [← coeff_res_of (InW_sqf hJW) (res (univ.erase i) (Fx x) * (Tser S)⁻¹), map_mul, res_res,
    ← map_mul, coeff_res_of (InW_sqf hJW)]

end Distinct

/-! ## The split formula, eq. (17) -/

section Split

theorem lamF_res {W : Finset (Fin n)} {F : 𝔸} (hF : constantCoeff F ≠ 0) {i : Fin n}
    (hi : i ∈ W) : lamF (res W F) i = res W (lamF F i) := by
  rw [lamF, lamF, pderiv_res_mem hi, ← res_inv W hF, map_mul]

theorem ellL_res (W : Finset (Fin n)) {F : 𝔸} (hF : constantCoeff F ≠ 0) (L : List (Fin n)) :
    ellL (res W F) L = if ∀ j ∈ L, j ∈ W then res W (ellL F L) else 0 := by
  cases L with
  | nil => simp [ellL]
  | cons i L =>
    show dList L (lamF (res W F) i) = if ∀ j ∈ i :: L, j ∈ W then res W (dList L (lamF F i)) else 0
    by_cases hi : i ∈ W
    · rw [lamF_res hF hi, dList_res]
      by_cases hL : ∀ j ∈ L, j ∈ W
      · rw [ite_eq_left hL, ite_eq_left (by simpa [hi] using hL)]
      · rw [ite_eq_right hL, ite_eq_right (by simp only [List.mem_cons, forall_eq_or_imp]; tauto)]
    · rw [lamF, pderiv_res_not hi, zero_mul, dList_zero, ite_eq_right (by simp [hi])]

theorem lamF_mul_inv_inv {a b c : 𝔸} (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0)
    (hc : constantCoeff c ≠ 0) (i : Fin n) :
    lamF (a * b⁻¹ * c⁻¹) i = lamF a i - lamF b i - lamF c i := by
  have ha' := MvPowerSeries.mul_inv_cancel a ha
  have hb' := MvPowerSeries.mul_inv_cancel b hb
  have hc' := MvPowerSeries.mul_inv_cancel c hc
  have hG : constantCoeff (a * b⁻¹ * c⁻¹) ≠ 0 := by
    simp only [map_mul, MvPowerSeries.constantCoeff_inv]
    exact mul_ne_zero (mul_ne_zero ha (inv_ne_zero hb)) (inv_ne_zero hc)
  have hG' := MvPowerSeries.mul_inv_cancel _ hG
  have hD : pderiv i (a * b⁻¹ * c⁻¹) = a * b⁻¹ * c⁻¹ * (lamF a i - lamF b i - lamF c i) := by
    simp only [lamF, Derivation.leibniz, pderiv_inv', smul_eq_mul]
    linear_combination (-(pderiv i a * b⁻¹ * c⁻¹)) * ha'
  rw [lamF, hD]
  linear_combination (lamF a i - lamF b i - lamF c i) * hG'

theorem constantCoeff_dSet_inj {γ : Type*} [DecidableEq γ] {t : γ → Fin n}
    (ht : Function.Injective t) (B : Finset γ) (F : 𝔸) :
    constantCoeff (dSet t B F) = coeff (sqf (B.image t)) F := by
  rw [dSet, constantCoeff_dList_nodup _ ((nodup_toList B).map ht), List.toFinset_map,
    toList_toFinset]

theorem ofFn_perm_toList {s : ℕ} (t : Fin s → Fin n) :
    (List.ofFn t).Perm ((univ : Finset (Fin s)).toList.map t) := by
  rw [List.ofFn_eq_map]
  apply List.Perm.map
  rw [List.perm_ext_iff_of_nodup (List.nodup_finRange s) (nodup_toList _)]
  intro a; simp

/-- The coefficient of `T(z)/(T(z_U) T(z_V))` on `z^A` is `E[W_{A∩U} W_{A∩V}]`. -/
theorem coeff_G {S : Finset (Cube n)} (hS : S.Nonempty) {U V A : Finset (Fin n)}
    (hUV : Disjoint U V) (hA : A ⊆ U ∪ V) :
    coeff (sqf A) (res (U ∪ V) (Tser S) * (res U (Tser S))⁻¹ * (res V (Tser S))⁻¹) =
      avgOn S (fun x => wick S (A ∩ U) x * wick S (A ∩ V) x) := by
  have hT : constantCoeff (Tser S) ≠ 0 := by rw [constantCoeff_Tser hS]; exact one_ne_zero
  rw [← res_inv U hT, ← res_inv V hT]
  have : res (U ∪ V) (Tser S) * res U (Tser S)⁻¹ * res V (Tser S)⁻¹ =
      pavg S (fun x => res U (Fx x * (Tser S)⁻¹) * res V (Fx x * (Tser S)⁻¹)) := by
    conv_lhs => rw [Tser_eq_pavg S]
    rw [res_pavg, ← pavg_mul_right, ← pavg_mul_right]
    congr 1
    funext x
    rw [← res_Fx_union hUV, map_mul, map_mul, Tser_eq_pavg]
    ring
  rw [this, coeff_pavg]
  congr 1
  funext x
  rw [coeff_res_mul_res hUV hA, wick_eq_coeff, wick_eq_coeff]

open Classical in
theorem cum_split {S : Finset (Cube n)} (hS : S.Nonempty) {s : ℕ} (t : Fin s → Fin n)
    (ht : Function.Injective t) (U : Finset (Fin s)) (hU : U.Nonempty) (hU' : U ≠ univ) :
    Kten S s t = ∑ π ∈ (univ : Finset (Finpartition (univ : Finset (Fin s)))).filter
        (fun π => ∀ B ∈ π.parts, (B ∩ U).Nonempty ∧ (B \ U).Nonempty),
      (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) *
        ∏ B ∈ π.parts, avgOn S (fun x => wick S ((B ∩ U).image t) x * wick S ((B \ U).image t) x) := by
  set T := Tser S with hTdef
  have hT : constantCoeff T ≠ 0 := by rw [constantCoeff_Tser hS]; exact one_ne_zero
  set tU := U.image t
  set tV := Uᶜ.image t
  have hdisj : Disjoint tU tV := (disjoint_image ht).2 disjoint_compl_right
  set G := res (tU ∪ tV) T * (res tU T)⁻¹ * (res tV T)⁻¹ with hGdef
  have hrc : ∀ W, constantCoeff (res W T) ≠ 0 := fun W => by rwa [constantCoeff_res]
  have hG1 : constantCoeff G = 1 := by
    simp only [hGdef, map_mul, MvPowerSeries.constantCoeff_inv, constantCoeff_res, hTdef,
      constantCoeff_Tser hS, inv_one, mul_one]
  -- the list of labels
  set L := (univ : Finset (Fin s)).toList.map t with hL
  have hmemL : ∀ j, j ∈ L ↔ ∃ a, t a = j := by intro j; simp [hL]
  -- Step A: `K_s = ∂ ln G`
  have hA : Kten S s t = constantCoeff (ellS t G univ) := by
    rw [Kten, cum_eq_ellL, ellL_perm _ (ofFn_perm_toList t), ← hTdef]
    show constantCoeff (ellL T L) = constantCoeff (ellL G L)
    obtain ⟨u, hu⟩ := hU
    have hLne : L ≠ [] := by
      intro h; have := (hmemL (t u)).2 ⟨u, rfl⟩; rw [h] at this; simp at this
    obtain ⟨i0, L', hL'⟩ := List.exists_cons_of_ne_nil hLne
    have hsplit : ellL G L = ellL (res (tU ∪ tV) T) L - ellL (res tU T) L - ellL (res tV T) L := by
      rw [hL']
      show dList L' (lamF G i0) = dList L' (lamF _ i0) - dList L' (lamF _ i0) - dList L' (lamF _ i0)
      rw [hGdef, lamF_mul_inv_inv (hrc _) (hrc _) (hrc _), dList_sub, dList_sub]
    have hallA : ∀ j ∈ L, j ∈ tU ∪ tV := by
      intro j hj
      obtain ⟨a, rfl⟩ := (hmemL j).1 hj
      by_cases ha : a ∈ U
      · exact mem_union_left _ (mem_image_of_mem t ha)
      · exact mem_union_right _ (mem_image_of_mem t (mem_compl.2 ha))
    have hnotU : ¬ ∀ j ∈ L, j ∈ tU := by
      intro h
      obtain ⟨v, hv⟩ : ∃ v, v ∉ U := by
        by_contra h'; push Not at h'; exact hU' (eq_univ_of_forall h')
      have h1 := h (t v) ((hmemL _).2 ⟨v, rfl⟩)
      exact disjoint_left.1 hdisj h1 (mem_image_of_mem t (mem_compl.2 hv))
    have hnotV : ¬ ∀ j ∈ L, j ∈ tV := by
      intro h
      have h1 := h (t u) ((hmemL _).2 ⟨u, rfl⟩)
      exact disjoint_left.1 hdisj (mem_image_of_mem t hu) h1
    rw [hsplit, ellL_res _ hT, ellL_res _ hT, ellL_res _ hT, ite_eq_left hallA, ite_eq_right hnotU,
      ite_eq_right hnotV, sub_zero, sub_zero, constantCoeff_res]
  -- Step B: logarithmic Faà di Bruno
  obtain ⟨p0, hp0⟩ := hU
  have huniv : (univ : Finset (Fin s)) = insert p0 (univ.erase p0) := (insert_erase (mem_univ p0)).symm
  have hB : constantCoeff (ellS t G univ) =
      ∑ Q ∈ PSet (univ : Finset (Fin s)), cc Q.card *
        ∏ B ∈ Q, avgOn S (fun x => wick S ((B ∩ U).image t) x * wick S ((B \ U).image t) x) := by
    rw [huniv, ellS_logFdB t G p0 _ (notMem_erase p0 univ), ← huniv, map_sum]
    refine sum_congr rfl fun Q _ => ?_
    rw [smul_eq_C_mul, map_mul, constantCoeff_C, map_mul, map_pow, MvPowerSeries.constantCoeff_inv,
      hG1, inv_one, one_pow, mul_one, map_prod]
    congr 1
    refine prod_congr rfl fun B _ => ?_
    have hBA : B.image t ⊆ tU ∪ tV := by
      intro j hj
      obtain ⟨a, -, rfl⟩ := mem_image.1 hj
      by_cases ha : a ∈ U
      · exact mem_union_left _ (mem_image_of_mem t ha)
      · exact mem_union_right _ (mem_image_of_mem t (mem_compl.2 ha))
    rw [constantCoeff_dSet_inj ht, hGdef, coeff_G hS hdisj hBA, ← image_inter _ _ ht,
      ← image_inter _ _ ht, ← sdiff_eq_inter_compl]
  rw [hA, hB, sum_filter]
  rw [sum_finpartition_eq (univ : Finset (Fin s)) (fun Q =>
    if ∀ B ∈ Q, (B ∩ U).Nonempty ∧ (B \ U).Nonempty then
      (-1 : ℝ) ^ (Q.card - 1) * ((Q.card - 1).factorial : ℝ) *
        ∏ B ∈ Q, avgOn S (fun x => wick S ((B ∩ U).image t) x * wick S ((B \ U).image t) x)
    else 0)]
  refine sum_congr rfl fun Q hQ => ?_
  rw [mem_PSet] at hQ
  split_ifs with hc
  · rfl
  · rw [cc]
    simp only [not_forall] at hc
    obtain ⟨B, hBQ, hBc⟩ := hc
    have hBne : B.Nonempty := ne_empty_iff_nonempty.1 fun h => hQ.2.2.2 (h ▸ hBQ)
    rw [prod_eq_zero hBQ, mul_zero]
    by_cases h1 : (B ∩ U).Nonempty
    · have h2 : B \ U = ∅ := by
        by_contra h2; exact hBc ⟨h1, ne_empty_iff_nonempty.1 h2⟩
      rw [h2, image_empty]
      simp only [wick_empty hS, mul_one]
      exact avg_wick hS (h1.image t)
    · have h1' : B ∩ U = ∅ := not_nonempty_iff_eq_empty.1 h1
      have h2 : (B \ U).Nonempty := by
        obtain ⟨a, ha⟩ := hBne
        refine ⟨a, mem_sdiff.2 ⟨ha, fun hu => ?_⟩⟩
        have : a ∈ B ∩ U := mem_inter.2 ⟨ha, hu⟩
        rw [h1'] at this; simp at this
      rw [h1', image_empty]
      simp only [wick_empty hS, one_mul]
      exact avg_wick hS (h2.image t)

end Split

/-! ## A label appearing several times, eq. (19) -/

section Repeat

theorem pderiv_lam_self (S : Finset (Cube n)) (i : Fin n) :
    pderiv i (lam S i) = -(lam S i) ^ 2 := by
  simp only [lam, Derivation.leibniz, pderiv_inv', smul_eq_mul, pderiv_pderiv_Tser]
  ring

theorem dList_replicate_lam (S : Finset (Cube n)) (i : Fin n) (a : ℕ) :
    dList (List.replicate a i) (lam S i) =
      ((-1 : ℝ) ^ a * (a.factorial : ℝ)) • lam S i ^ (a + 1) := by
  induction a with
  | zero => simp [dList_nil]
  | succ a ih =>
    rw [List.replicate_succ, dList_cons, ih, Derivation.map_smul, Derivation.leibniz_pow,
      pderiv_lam_self, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    simp only [smul_eq_C_mul, smul_eq_mul, nsmul_eq_mul, map_mul, map_pow, map_neg, map_one,
      map_natCast, map_add]
    push_cast
    ring

/-- Leibniz rule for a product of `m` factors along a list of sites; positions of the list are
assigned to named factors by `g`. -/
theorem dList_prod_fin {m : ℕ} (f : Fin m → 𝔸) (J : List (Fin n)) :
    dList J (∏ ν, f ν) = ∑ g : Fin J.length → Fin m,
      ∏ ν, dList (((List.finRange J.length).filter (fun q => g q = ν)).map J.get) (f ν) := by
  induction J with
  | nil => simp [dList_nil]
  | cons j J ih =>
    rw [dList_cons, ih, map_sum]
    show _ = ∑ g : Fin (J.length + 1) → Fin m,
      ∏ ν, dList (((List.finRange (J.length + 1)).filter (fun q => g q = ν)).map (j :: J).get) (f ν)
    rw [← (Fin.consEquiv fun _ => Fin m).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [pderiv_prod]
    refine sum_congr rfl fun μ _ => ?_
    have hsel : ∀ ν, (((List.finRange (J.length + 1)).filter
        (fun q => (Fin.consEquiv fun _ => Fin m) (μ, g) q = ν)).map (j :: J).get) =
        if μ = ν then j :: ((List.finRange J.length).filter (fun q => g q = ν)).map J.get
        else ((List.finRange J.length).filter (fun q => g q = ν)).map J.get := by
      intro ν
      rw [List.finRange_succ, List.filter_cons, List.filter_map]
      have h0 : (Fin.consEquiv fun _ => Fin m) (μ, g) 0 = μ := rfl
      have hs : ((fun q => decide ((Fin.consEquiv fun _ => Fin m) (μ, g) q = ν)) ∘ Fin.succ) =
          fun q => decide (g q = ν) := rfl
      rw [h0, hs]
      by_cases hμ : μ = ν
      · simp only [hμ, decide_true, ite_true, List.map_cons, List.map_map]
        rfl
      · simp only [hμ, decide_false, ite_false, Bool.false_eq_true, List.map_map]
        rfl
    simp only [hsel]
    rw [← mul_prod_erase univ _ (mem_univ μ), ite_eq_left rfl, dList_cons]
    congr 1
    refine prod_congr rfl fun ν hν => ?_
    rw [ite_eq_right (Ne.symm (ne_of_mem_erase hν))]

theorem cum_repeat {S : Finset (Cube n)} (hS : S.Nonempty) (i : Fin n) {m : ℕ} (hm : 2 ≤ m)
    (J : List (Fin n)) (hiJ : i ∉ J) :
    cum S (List.replicate m i ++ J) = (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) *
      ∑ g : Fin J.length → Fin m, ∏ ν : Fin m,
        cum S (i :: ((List.finRange J.length).filter (fun q => g q = ν)).map J.get) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [List.replicate_succ, List.cons_append, Nat.add_sub_cancel]
  show constantCoeff (dList (List.replicate k i ++ J) (lam S i)) = _
  rw [dList_perm List.perm_append_comm, dList_append, dList_replicate_lam, dList_smul,
    ← Fin.prod_const (k + 1) (lam S i), dList_prod_fin, smul_eq_C_mul, map_mul, constantCoeff_C, map_sum]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [map_prod]
  rfl

end Repeat

end XorFG.Choi

#print axioms XorFG.Choi.constantCoeff_Tser
#print axioms XorFG.Choi.fmom_list
#print axioms XorFG.Choi.cum_perm
#print axioms XorFG.Choi.moment_cumulant
#print axioms XorFG.Choi.cum_distinct
#print axioms XorFG.Choi.cum_split
#print axioms XorFG.Choi.cum_repeat
#print axioms XorFG.Choi.cum_one
#print axioms XorFG.Choi.abs_mo_le
#print axioms XorFG.Choi.cumT_eq_Kten
#print axioms XorFG.Choi.avg_wick
#print axioms XorFG.Choi.wick_eq_coeff
#print axioms XorFG.Choi.wick_empty
#print axioms XorFG.Choi.wickR_mdiff_mem
#print axioms XorFG.Choi.wickR_mdiff_not
#print axioms XorFG.Choi.wickR_mdiffL
#print axioms XorFG.Choi.dSet_FdB
#print axioms XorFG.Choi.ellS_logFdB
#print axioms XorFG.Choi.sum_PSet_insert
