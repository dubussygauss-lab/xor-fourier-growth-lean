import XorFG.Choi.Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Chebyshev
/-!
# The refinement lemma (Choi, Section 3, pp. 6–7)

Formalizes blueprint §4.2 (the blueprint):

* `predict_identity`: eq. (12), the orthogonal expansion of the retention predictor;
* `deriv_energy_pos`: the bound under (12) (insertion count `j!/(j−a)!`, multiplicity `C(j,a)`);
  the blueprint form `deriv_energy` is false at `a = 0` (`deriv_energy_false`);
* `geom_small`: `Q = 300000 h` makes the geometric sum `≤ 10⁻¹⁰`;
* `threshold_exists_centered`: the median/sign/threshold paragraph; the blueprint form
  `threshold_exists` needs `E f = 0` and is false without it (`threshold_exists_false`);
* `split_step`: (13) with the drift `ΔΨ ≥ 4 ΔL`;
* `mean_partition`: `E L* ≤ (4/3) l`;
* `refinement_lemma`: (10) together with the tail (11).

Wick facts needed here (`E W_I = 0`, `W_∅ = 1`) are proved locally under the prefix `split_`.
-/

noncomputable section

open Finset

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

variable {n : ℕ}

section Split

def mlpoly (α : Finset (Fin n) → ℝ) (u : Fin n → ℝ) : ℝ := ∑ J, α J * ∏ j ∈ J, u j

def mlDeriv (α : Finset (Fin n) → ℝ) (T : Finset (Fin n)) : Finset (Fin n) → ℝ :=
  fun J => if Disjoint J T then α (J ∪ T) else 0

def retain (θ : ℝ) (T : Finset (Fin n)) (x : Cube n) : Fin n → ℝ :=
  fun i => if i ∈ T then sgn (x i) / θ else 0

def wickCoef (S : Finset (Cube n)) (I : Finset (Fin n)) : Finset (Fin n) → ℝ :=
  fun J => if J ⊆ I then cinv S (I \ J) else 0

def pairCoef (S : Finset (Cube n)) {j : ℕ} (M : Tens n j) : Finset (Fin n) → ℝ :=
  fun J => ∑ t : Fin j → Fin n, if Function.Injective t then M t * wickCoef S (univ.image t) J else 0

/-! ### Product law of the retention set -/

lemma split_ret_prod (θ : ℝ) (g : Fin n → Bool → ℝ) :
    ∑ T : Finset (Fin n), ret θ T * ∏ i, g i (decide (i ∈ T)) =
      ∏ i, (θ * g i true + (1 - θ) * g i false) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h1 : ∏ i, g i (decide (i ∈ T)) = (∏ i ∈ T, g i true) * ∏ i ∈ univ \ T, g i false := by
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i => i ∈ T)]
    congr 1
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.prod_congr rfl fun i hi => by simp [hi]
    · rw [show univ.filter (fun i => ¬ i ∈ T) = univ \ T by ext; simp]
      exact Finset.prod_congr rfl fun i hi => by
        simp only [mem_sdiff, mem_univ, true_and] at hi; simp [hi]
  rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin, ret]
  ring

/-! ### Taylor expansion of the predictor about `x` -/

/-- Centered retention coin `1{k ∈ T}/θ − 1`. -/
def split_cc (θ : ℝ) (T : Finset (Fin n)) (k : Fin n) : ℝ := (if k ∈ T then θ⁻¹ else 0) - 1

/-- `Y_K = ∏_{k ∈ K} c_k s_k`. -/
def split_Y (θ : ℝ) (T : Finset (Fin n)) (s : Fin n → ℝ) (K : Finset (Fin n)) : ℝ :=
  ∏ k ∈ K, (split_cc θ T k * s k)

lemma split_reindex (K : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ J, (if Disjoint J K then F (J ∪ K) else 0) = ∑ J, if K ⊆ J then F J else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (· ∪ K) (· \ K) ?_ ?_ ?_ ?_ ?_
  · intro J hJ; simp
  · intro J hJ; simp [sdiff_disjoint]
  · intro J hJ
    have hJ' : Disjoint J K := by simpa using hJ
    exact Finset.union_sdiff_cancel_right hJ'
  · intro J hJ
    have hJ' : K ⊆ J := by simpa using hJ
    exact Finset.sdiff_union_of_subset hJ'
  · intro J _; rfl

lemma split_mlDeriv_empty (α : Finset (Fin n) → ℝ) : mlDeriv α ∅ = α := by
  funext J; simp [mlDeriv]

lemma split_expand (α : Finset (Fin n) → ℝ) {θ : ℝ} (hθ : θ ≠ 0) (T : Finset (Fin n))
    (x : Cube n) :
    mlpoly α (retain θ T x) = ∑ K, split_Y θ T (sv x) K * mlpoly (mlDeriv α K) (sv x) := by
  have hr : ∀ j, retain θ T x j = sv x j * (1 + split_cc θ T j) := by
    intro j; simp only [retain, split_cc, sv]
    split_ifs <;> field_simp <;> ring
  have hL : mlpoly α (retain θ T x) =
      ∑ J : Finset (Fin n), ∑ K : Finset (Fin n), if K ⊆ J then α J * (∏ k ∈ K, split_cc θ T k) * ∏ j ∈ J, sv x j else 0 := by
    unfold mlpoly
    refine Finset.sum_congr rfl fun J _ => ?_
    simp_rw [hr]
    rw [Finset.prod_mul_distrib, Finset.prod_one_add, ← Finset.sum_filter,
      show univ.filter (fun K => K ⊆ J) = J.powerset by ext; simp, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ => by ring
  have hR : ∀ K, split_Y θ T (sv x) K * mlpoly (mlDeriv α K) (sv x) =
      ∑ J, if K ⊆ J then α J * (∏ k ∈ K, split_cc θ T k) * ∏ j ∈ J, sv x j else 0 := by
    intro K
    unfold mlpoly mlDeriv
    rw [Finset.mul_sum, ← split_reindex K]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs with hd
    · rw [split_Y, Finset.prod_mul_distrib, Finset.prod_union hd]; ring
    · simp
  rw [hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun K _ => (hR K).symm

lemma split_EY {θ : ℝ} (hθ : θ ≠ 0) (s : Fin n → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (K K' : Finset (Fin n)) :
    ∑ T, ret θ T * (split_Y θ T s K * split_Y θ T s K') =
      if K = K' then ((1 - θ) / θ) ^ K.card else 0 := by
  let cb : Bool → ℝ := fun b => (if b then θ⁻¹ else 0) - 1
  let g : Fin n → Bool → ℝ := fun i b =>
    (if i ∈ K then cb b * s i else 1) * (if i ∈ K' then cb b * s i else 1)
  have hY : ∀ T, split_Y θ T s K * split_Y θ T s K' = ∏ i, g i (decide (i ∈ T)) := by
    intro T
    have hc : ∀ i, split_cc θ T i = cb (decide (i ∈ T)) := by
      intro i; by_cases h : i ∈ T <;> simp [split_cc, cb, h]
    have hK : ∀ L : Finset (Fin n), split_Y θ T s L =
        ∏ i, (if i ∈ L then cb (decide (i ∈ T)) * s i else 1) := by
      intro L
      rw [Finset.prod_ite_mem, Finset.univ_inter, split_Y]
      exact Finset.prod_congr rfl fun i _ => by rw [hc]
    rw [hK, hK, ← Finset.prod_mul_distrib]
  have hf : ∀ i, θ * g i true + (1 - θ) * g i false =
      if i ∈ K then (if i ∈ K' then (1 - θ) / θ else 0) else (if i ∈ K' then 0 else 1) := by
    intro i
    have := hs i
    have hθi : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ
    by_cases h1 : i ∈ K <;> by_cases h2 : i ∈ K' <;>
      simp only [g, cb, h1, h2, ↓reduceIte, Bool.false_eq_true]
    · linear_combination (θ⁻¹ - 1) * this + (s i ^ 2 * (θ⁻¹ - 2) + 1) * hθi
    · linear_combination (s i) * hθi
    · linear_combination (s i) * hθi
    · ring
  simp_rw [hY]
  rw [split_ret_prod]
  simp_rw [hf]
  split_ifs with hK
  · subst hK
    rw [Finset.prod_congr rfl (g := fun i => if i ∈ K then (1 - θ) / θ else 1)
      (fun i _ => by split_ifs <;> rfl), Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ K ↔ i ∈ K') := by
      by_contra hc; push_neg at hc; exact hK (Finset.ext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases h1 : i ∈ K <;> by_cases h2 : i ∈ K' <;> simp_all

theorem predict_identity (α : Finset (Fin n) → ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (x : Cube n) :
    ∑ T : Finset (Fin n), ret θ T * (mlpoly α (retain θ T x) - mlpoly α (sv x)) ^ 2 =
      ∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.Nonempty),
        ((1 - θ) / θ) ^ T.card * mlpoly (mlDeriv α T) (sv x) ^ 2 := by
  have hθ : θ ≠ 0 := h0.ne'
  have hs : ∀ i, sv x i ^ 2 = 1 := by intro i; simp only [sv, sgn]; split_ifs <;> norm_num
  set N := univ.filter (fun T : Finset (Fin n) => T.Nonempty)
  set d : Finset (Fin n) → ℝ := fun K => mlpoly (mlDeriv α K) (sv x)
  have hdiff : ∀ T, mlpoly α (retain θ T x) - mlpoly α (sv x) =
      ∑ K ∈ N, split_Y θ T (sv x) K * d K := by
    intro T
    rw [split_expand α hθ T x, ← Finset.sum_filter_add_sum_filter_not univ
      (fun K : Finset (Fin n) => K.Nonempty)]
    have : univ.filter (fun K : Finset (Fin n) => ¬ K.Nonempty) = {∅} := by
      ext K; simp [Finset.not_nonempty_iff_eq_empty]
    rw [this, Finset.sum_singleton]
    simp [split_Y, d, split_mlDeriv_empty]
    rfl
  simp_rw [hdiff, sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K hK => ?_
  rw [Finset.sum_comm]
  have : ∀ K', ∑ T, ret θ T * (split_Y θ T (sv x) K * d K * (split_Y θ T (sv x) K' * d K')) =
      d K * d K' * (if K = K' then ((1 - θ) / θ) ^ K.card else 0) := by
    intro K'
    rw [← split_EY hθ (sv x) hs K K', Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => by ring
  simp_rw [this]
  rw [Finset.sum_eq_single K]
  · simp; ring
  · intro K' _ hK'; simp [Ne.symm hK']
  · intro h; exact absurd hK h

/-! ### Linearity of `mlpoly` and `mlDeriv` -/

lemma split_mlpoly_sum {ι : Type*} (s : Finset ι) (β : ι → Finset (Fin n) → ℝ) (u : Fin n → ℝ) :
    mlpoly (fun J => ∑ t ∈ s, β t J) u = ∑ t ∈ s, mlpoly (β t) u := by
  unfold mlpoly; simp_rw [Finset.sum_mul]; exact Finset.sum_comm

lemma split_mlpoly_smul (c : ℝ) (β : Finset (Fin n) → ℝ) (u : Fin n → ℝ) :
    mlpoly (fun J => c * β J) u = c * mlpoly β u := by
  unfold mlpoly; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by ring

lemma split_mlpoly_zero (u : Fin n → ℝ) : mlpoly (fun _ => (0 : ℝ)) u = 0 := by simp [mlpoly]

lemma split_mlDeriv_sum {ι : Type*} (s : Finset ι) (β : ι → Finset (Fin n) → ℝ)
    (T : Finset (Fin n)) :
    mlDeriv (fun J => ∑ t ∈ s, β t J) T = fun J => ∑ t ∈ s, mlDeriv (β t) T J := by
  funext J; simp only [mlDeriv]; split_ifs <;> simp

lemma split_mlDeriv_smul (c : ℝ) (β : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    mlDeriv (fun J => c * β J) T = fun J => c * mlDeriv β T J := by
  funext J; simp only [mlDeriv]; split_ifs <;> simp

/-! ### Wick polynomials as multilinear polynomials -/

theorem wickR_eq_mlpoly (S : Finset (Cube n)) (I : Finset (Fin n)) (u : Fin n → ℝ) :
    wickR S I u = mlpoly (wickCoef S I) u := by
  unfold wickR mlpoly wickCoef
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter, show univ.filter (fun J => J ⊆ I) = I.powerset by ext; simp]
  exact Finset.sum_congr rfl fun J _ => by ring

theorem mlDeriv_wickCoef (S : Finset (Cube n)) {I T : Finset (Fin n)} (h : T ⊆ I) :
    mlDeriv (wickCoef S I) T = wickCoef S (I \ T) := by
  funext J
  simp only [mlDeriv, wickCoef]
  by_cases hd : Disjoint J T
  · rw [if_pos hd]
    have e1 : (J ∪ T ⊆ I) ↔ J ⊆ I \ T := by
      constructor
      · intro hJ; exact Finset.subset_sdiff.2 ⟨fun x hx => hJ (mem_union_left _ hx), hd⟩
      · intro hJ; exact Finset.union_subset (hJ.trans sdiff_subset) h
    have e2 : I \ (J ∪ T) = (I \ T) \ J := by
      ext x; simp only [mem_sdiff, mem_union]; tauto
    by_cases hJ : J ⊆ I \ T
    · rw [if_pos (e1.2 hJ), if_pos hJ, e2]
    · rw [if_neg (fun h' => hJ (e1.1 h')), if_neg hJ]
  · rw [if_neg hd]
    by_cases hJ : J ⊆ I \ T
    · exact absurd (Finset.subset_sdiff.1 hJ).2 hd
    · rw [if_neg hJ]

theorem mlDeriv_wickCoef_of_not (S : Finset (Cube n)) {I T : Finset (Fin n)} (h : ¬ T ⊆ I) :
    mlDeriv (wickCoef S I) T = 0 := by
  funext J
  simp only [mlDeriv, wickCoef, Pi.zero_apply]
  split_ifs with h1 h2
  · exact absurd ((Finset.subset_union_right).trans h2) h
  · rfl
  · rfl

theorem wickPair_eq (S : Finset (Cube n)) {j : ℕ} (M : Tens n j) (x : Cube n) :
    wickPair S M x = mlpoly (pairCoef S M) (sv x) := by
  unfold wickPair pairCoef
  rw [split_mlpoly_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : Function.Injective t
  · simp only [ht, if_true]
    rw [split_mlpoly_smul, ← wickR_eq_mlpoly]; rfl
  · simp only [ht, if_false]; rw [split_mlpoly_zero]

/-! ### Power-series facts used here (local copies of Wick facts) -/

lemma split_sqf_apply (I : Finset (Fin n)) (j : Fin n) : sqf I j = if j ∈ I then 1 else 0 := by
  classical
  simp [sqf, Finsupp.single_apply]

lemma split_sqf_injective : Function.Injective (sqf : Finset (Fin n) → Fin n →₀ ℕ) := by
  intro I J h
  ext j
  have := congrArg (fun e : Fin n →₀ ℕ => e j) h
  simp only [split_sqf_apply] at this
  by_cases hI : j ∈ I <;> by_cases hJ : j ∈ J <;> simp_all

lemma split_coeff_Tser_sqf (S : Finset (Cube n)) (I : Finset (Fin n)) :
    MvPowerSeries.coeff (sqf I) (Tser S) = mo S I := by
  classical
  simp only [Tser, Tpoly, MvPolynomial.coeff_coe, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJ; rw [if_neg]; exact fun h => hJ (split_sqf_injective h).symm
  · simp

lemma split_mo_empty {S : Finset (Cube n)} (hS : S.Nonempty) : mo S ∅ = 1 := by
  simp only [mo, chi, Finset.prod_empty]
  exact avgOn_const hS 1

lemma split_constantCoeff_Tser {S : Finset (Cube n)} (hS : S.Nonempty) :
    MvPowerSeries.constantCoeff (Tser S) = 1 := by
  have h0 : sqf (∅ : Finset (Fin n)) = 0 := by simp [sqf]
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← h0, split_coeff_Tser_sqf,
    split_mo_empty hS]

lemma split_cinv_empty {S : Finset (Cube n)} (hS : S.Nonempty) : cinv S ∅ = 1 := by
  have h0 : sqf (∅ : Finset (Fin n)) = 0 := by simp [sqf]
  rw [cinv, h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_inv,
    split_constantCoeff_Tser hS, inv_one]

/-- `∑_{J ⊆ I} E[x^J] [z^{I∖J}] T⁻¹ = [z^I] (T T⁻¹) = 1{I = ∅}`. -/
lemma split_wick_sum {S : Finset (Cube n)} (hS : S.Nonempty) (I : Finset (Fin n)) :
    ∑ J ∈ I.powerset, mo S J * cinv S (I \ J) = if I = ∅ then 1 else 0 := by
  classical
  have h1 : Tser S * (Tser S)⁻¹ = 1 :=
    MvPowerSeries.mul_inv_cancel _ (by rw [split_constantCoeff_Tser hS]; norm_num)
  have key := congrArg (MvPowerSeries.coeff (sqf I)) h1
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_one] at key
  have hz : sqf I = 0 ↔ I = ∅ := by
    constructor
    · intro h; apply split_sqf_injective; rw [h]; simp [sqf]
    · rintro rfl; simp [sqf]
  have e : (if sqf I = 0 then (1 : ℝ) else 0) = if I = ∅ then 1 else 0 := by
    by_cases h : I = ∅
    · rw [if_pos h, if_pos (hz.2 h)]
    · rw [if_neg h, if_neg (fun h' => h (hz.1 h'))]
  rw [← e, ← key]
  refine Finset.sum_bij' (fun J _ => (sqf J, sqf (I \ J))) (fun p _ => p.1.support) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    rw [Finset.mem_powerset] at hJ
    rw [Finset.mem_antidiagonal]
    simp only [sqf]
    rw [add_comm]; exact Finset.sum_sdiff hJ
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [Finset.mem_powerset]
    intro i hi
    rw [Finsupp.mem_support_iff] at hi
    have := congrArg (fun e : Fin n →₀ ℕ => e i) hp
    simp only [Finsupp.add_apply, split_sqf_apply] at this
    by_contra hiI; rw [if_neg hiI] at this; omega
  · intro J _
    ext i; simp [Finsupp.mem_support_iff, split_sqf_apply]
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have hpi : ∀ i, p.1 i + p.2 i = sqf I i := fun i => by
      have := congrArg (fun e : Fin n →₀ ℕ => e i) hp; simpa using this
    refine Prod.ext ?_ ?_
    · ext i
      have := hpi i
      rw [split_sqf_apply] at this
      rw [split_sqf_apply]
      simp only [Finsupp.mem_support_iff]
      by_cases hiI : i ∈ I <;> by_cases h1 : p.1 i = 0 <;> simp [hiI, h1] at this ⊢ <;> omega
    · ext i
      have := hpi i
      rw [split_sqf_apply] at this
      rw [split_sqf_apply]
      simp only [mem_sdiff, Finsupp.mem_support_iff]
      by_cases hiI : i ∈ I <;> by_cases h1 : p.1 i = 0 <;> simp [hiI, h1] at this ⊢ <;> omega
  · intro J _
    simp only [split_coeff_Tser_sqf, cinv]

/-- The Wick polynomials of positive order are centered. -/
lemma split_avg_wick {S : Finset (Cube n)} (hS : S.Nonempty) {I : Finset (Fin n)}
    (hI : I.Nonempty) : avgOn S (fun x => wick S I x) = 0 := by
  have : avgOn S (fun x => wick S I x) = ∑ J ∈ I.powerset, mo S J * cinv S (I \ J) := by
    simp only [wick, wickR]
    rw [avgOn_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [show (fun x => (∏ j ∈ J, sv x j) * cinv S (I \ J)) =
      (fun x => cinv S (I \ J) * chi J x) from funext fun x => by simp [chi, sv, mul_comm],
      avgOn_mul_left, mo, mul_comm]
  rw [this, split_wick_sum hS, if_neg hI.ne_empty]

lemma split_wick_empty {S : Finset (Cube n)} (hS : S.Nonempty) (x : Cube n) : wick S ∅ x = 1 := by
  simp [wick, wickR, split_cinv_empty hS]

lemma split_cleanAt_zero {S : Finset (Cube n)} (hS : S.Nonempty) (Q : ℝ) : CleanAt S 0 Q := by
  intro M
  have hw : ∀ x, wickPair S M x = M default := by
    intro x
    rw [wickPair, Fintype.sum_unique, if_pos (Function.injective_of_subsingleton _)]
    rw [show (univ.image (default : Fin 0 → Fin n)) = ∅ by ext; simp, split_wick_empty hS, mul_one]
  simp_rw [hw]
  rw [avgOn_const hS, frob, Fintype.sum_unique, pow_zero, one_mul]

/-! ### The derivative tensors and the bound under (12) -/

/-- Positions of `t` that carry a site outside `T`. -/
def split_C {j : ℕ} (T : Finset (Fin n)) (t : Fin j → Fin n) : Finset (Fin j) :=
  univ.filter (fun i => t i ∉ T)

/-- `t` read in order on the positions of `C`, when `|C| = j − a`. -/
def split_restC {j : ℕ} (a : ℕ) (C : Finset (Fin j)) (t : Fin j → Fin n) : Fin (j - a) → Fin n :=
  fun m => if h : C.card = j - a then t (C.orderEmbOfFin h m)
    else t ⟨m.1, lt_of_lt_of_le m.2 (Nat.sub_le j a)⟩

/-- The tuple left after deleting the positions that carry `T`. -/
def split_rest {j : ℕ} (a : ℕ) (T : Finset (Fin n)) (t : Fin j → Fin n) : Fin (j - a) → Fin n :=
  split_restC a (split_C T t) t

/-- Injective tuples whose image contains `T`. -/
def split_AT {j : ℕ} (T : Finset (Fin n)) : Finset (Fin j → Fin n) :=
  univ.filter (fun t => Function.Injective t ∧ T ⊆ univ.image t)

/-- The coefficient tensor of `∂_T ⟨M, W_j⟩`: insert `T` in all placements and orders. -/
def split_dten {j : ℕ} (a : ℕ) (M : Tens n j) (T : Finset (Fin n)) : Tens n (j - a) :=
  fun u => ∑ t ∈ split_AT T, if split_rest a T t = u then M t else 0

lemma split_mem_AT {j : ℕ} {T : Finset (Fin n)} {t : Fin j → Fin n} :
    t ∈ split_AT T ↔ Function.Injective t ∧ T ⊆ univ.image t := by
  simp [split_AT]

lemma split_card_C {j a : ℕ} {T : Finset (Fin n)} (hT : T.card = a) {t : Fin j → Fin n}
    (ht : t ∈ split_AT T) : (split_C T t).card = j - a := by
  rw [split_mem_AT] at ht
  have hP : (univ.filter (fun i => t i ∈ T)).image t = T := by
    ext y; constructor
    · intro hy; obtain ⟨i, hi, rfl⟩ := mem_image.1 hy; exact (mem_filter.1 hi).2
    · intro hy
      obtain ⟨i, _, hi⟩ := mem_image.1 (ht.2 hy)
      exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi ▸ hy⟩, hi⟩
  have hc := Finset.card_image_of_injective (univ.filter (fun i => t i ∈ T)) ht.1
  rw [hP] at hc
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin j)))
    (fun i => t i ∈ T)
  rw [card_univ, Fintype.card_fin, ← hc, hT] at this
  unfold split_C; omega

lemma split_rest_eq {j a : ℕ} {T : Finset (Fin n)} {t : Fin j → Fin n}
    (h : (split_C T t).card = j - a) (m : Fin (j - a)) :
    split_rest a T t m = t ((split_C T t).orderEmbOfFin h m) := by
  simp [split_rest, split_restC, h]

lemma split_rest_inj {j a : ℕ} {T : Finset (Fin n)} (hT : T.card = a) {t : Fin j → Fin n}
    (ht : t ∈ split_AT T) : Function.Injective (split_rest a T t) := by
  have hC := split_card_C hT ht
  intro m m' hm
  rw [split_rest_eq hC, split_rest_eq hC] at hm
  exact ((split_C T t).orderEmbOfFin hC).injective ((split_mem_AT.1 ht).1 hm)

lemma split_rest_image {j a : ℕ} {T : Finset (Fin n)} (hT : T.card = a) {t : Fin j → Fin n}
    (ht : t ∈ split_AT T) : univ.image (split_rest a T t) = univ.image t \ T := by
  have hC := split_card_C hT ht
  ext y
  simp only [mem_image, mem_univ, true_and, mem_sdiff]
  constructor
  · rintro ⟨m, rfl⟩
    rw [split_rest_eq hC]
    refine ⟨⟨_, rfl⟩, ?_⟩
    have := (split_C T t).orderEmbOfFin_mem hC m
    exact (mem_filter.1 this).2
  · rintro ⟨⟨i, rfl⟩, hi⟩
    have hiC : i ∈ split_C T t := mem_filter.2 ⟨mem_univ _, hi⟩
    have : i ∈ Set.range ((split_C T t).orderEmbOfFin hC) := by
      rw [Finset.range_orderEmbOfFin]; exact hiC
    obtain ⟨m, hm⟩ := this
    exact ⟨m, by rw [split_rest_eq hC, hm]⟩

/-- Step 1: `∂_T ⟨M, W_j⟩ = ∑_{t ⊇ T} M_t W_{t ∖ T}`. -/
lemma split_deriv_pair (S : Finset (Cube n)) {j : ℕ} (M : Tens n j) (T : Finset (Fin n))
    (x : Cube n) :
    mlpoly (mlDeriv (pairCoef S M) T) (sv x) =
      ∑ t ∈ split_AT T, M t * wick S (univ.image t \ T) x := by
  unfold pairCoef
  rw [split_mlDeriv_sum, split_mlpoly_sum, split_AT, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : Function.Injective t
  · simp only [ht, if_true, true_and]
    rw [split_mlDeriv_smul, split_mlpoly_smul]
    by_cases hT : T ⊆ univ.image t
    · rw [if_pos hT, mlDeriv_wickCoef S hT, ← wickR_eq_mlpoly]; rfl
    · rw [if_neg hT, mlDeriv_wickCoef_of_not S hT]
      simp [mlpoly]
  · simp only [ht, if_false, false_and]
    have : mlDeriv (fun _ : Finset (Fin n) => (0 : ℝ)) T = fun _ => 0 := by
      funext J; simp [mlDeriv]
    rw [this, split_mlpoly_zero]

/-- Step 2: the same derivative is `⟨M', W_{j−a}⟩` for the inserted tensor `M'`. -/
lemma split_pair_dten (S : Finset (Cube n)) {j a : ℕ} (M : Tens n j) {T : Finset (Fin n)}
    (hT : T.card = a) (x : Cube n) :
    wickPair S (split_dten a M T) x = ∑ t ∈ split_AT T, M t * wick S (univ.image t \ T) x := by
  unfold wickPair split_dten
  have e : ∀ u : Fin (j - a) → Fin n,
      (if Function.Injective u then
        (∑ t ∈ split_AT T, if split_rest a T t = u then M t else 0) * wick S (univ.image u) x
        else 0) =
      ∑ t ∈ split_AT T, if split_rest a T t = u then
        (if Function.Injective u then M t * wick S (univ.image u) x else 0) else 0 := by
    intro u
    by_cases hu : Function.Injective u
    · simp only [hu, if_true]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    · simp [hu]
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_ite_eq]
  simp only [mem_univ, if_true]
  rw [if_pos (split_rest_inj hT ht), split_rest_image hT ht]

/-- Position of the site `y` in `t`. -/
def split_pos {j : ℕ} (hj : 0 < j) (t : Fin j → Fin n) (y : Fin n) : Fin j :=
  if h : ∃ i, t i = y then h.choose else ⟨0, hj⟩

lemma split_pos_spec {j : ℕ} (hj : 0 < j) {t : Fin j → Fin n} {y : Fin n} (h : ∃ i, t i = y) :
    t (split_pos hj t y) = y := by
  unfold split_pos; rw [dif_pos h]; exact h.choose_spec

/-- The fiber of `t ↦ rest t` over `u` has at most `j!/(j−a)!` elements. -/
lemma split_fiber_card {j a : ℕ} (hj : 0 < j) {T : Finset (Fin n)} (hT : T.card = a)
    (u : Fin (j - a) → Fin n) :
    ((split_AT T).filter (fun t => split_rest a T t = u)).card ≤ j.descFactorial a := by
  classical
  let φ : (Fin j → Fin n) → (T → Fin j) := fun t y => split_pos hj t y.1
  have hex : ∀ t : Fin j → Fin n, t ∈ split_AT T → ∀ y ∈ T, ∃ i, t i = y := by
    intro t ht y hy
    obtain ⟨i, _, hi⟩ := mem_image.1 ((split_mem_AT.1 ht).2 hy); exact ⟨i, hi⟩
  have htarget : (univ.filter (fun ψ : T → Fin j => Function.Injective ψ)).card =
      j.descFactorial a := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding T (Fin j)),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hT]
  rw [← htarget]
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro t ht
    have ht' := (mem_filter.1 ht).1
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    intro y1 y2 h12
    have e1 := split_pos_spec hj (hex t ht' y1.1 y1.2)
    have e2 := split_pos_spec hj (hex t ht' y2.1 y2.2)
    apply Subtype.ext
    rw [← e1, ← e2]; exact congrArg t h12
  · intro t ht t' ht' hφ
    have hA := (mem_filter.1 ht).1
    have hA' := (mem_filter.1 ht').1
    have hu := (mem_filter.1 ht).2
    have hu' := (mem_filter.1 ht').2
    have hinj := (split_mem_AT.1 hA).1
    have hinj' := (split_mem_AT.1 hA').1
    have key : ∀ (s s' : Fin j → Fin n), s ∈ split_AT T → s' ∈ split_AT T → φ s = φ s' →
        ∀ i, s i ∈ T → s' i = s i := by
      intro s s' hs hs' hss i hi
      have hsi : split_pos hj s (s i) = i :=
        (split_mem_AT.1 hs).1 (split_pos_spec hj (hex s hs (s i) hi))
      have := congrFun hss ⟨s i, hi⟩
      simp only [φ] at this
      rw [hsi] at this
      have h2 := split_pos_spec hj (hex s' hs' (s i) hi)
      rw [← this] at h2; exact h2
    have hiff : ∀ i, (t i ∈ T ↔ t' i ∈ T) := by
      intro i; constructor
      · intro h; rw [key t t' hA hA' hφ i h]; exact h
      · intro h; rw [key t' t hA' hA hφ.symm i h]; exact h
    have hCeq : split_C T t = split_C T t' := by
      ext i; simp [split_C, hiff i]
    have hC := split_card_C hT hA
    funext i
    by_cases hi : t i ∈ T
    · exact (key t t' hA hA' hφ i hi).symm
    · have hiC : i ∈ split_C T t := mem_filter.2 ⟨mem_univ _, hi⟩
      have : i ∈ Set.range ((split_C T t).orderEmbOfFin hC) := by
        rw [Finset.range_orderEmbOfFin]; exact hiC
      obtain ⟨m, hm⟩ := this
      have h1 : split_rest a T t m = t i := by rw [split_rest_eq hC, hm]
      have h2 : split_rest a T t' m = t' i := by
        unfold split_rest; rw [← hCeq]; unfold split_restC; rw [dif_pos hC, hm]
      rw [← h1, ← h2, hu, hu']

/-- Step 4: summed Frobenius mass of the inserted tensors. -/
lemma split_dten_sum {j a : ℕ} (hj : 0 < j) (M : Tens n j) :
    ∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = a),
        ∑ u : Fin (j - a) → Fin n, split_dten a M T u ^ 2
      ≤ (j.descFactorial a : ℝ) * j.choose a * ∑ t, M t ^ 2 := by
  classical
  have h1 : ∀ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = a),
      ∑ u : Fin (j - a) → Fin n, split_dten a M T u ^ 2 ≤
        (j.descFactorial a : ℝ) * ∑ t ∈ split_AT T, M t ^ 2 := by
    intro T hT
    have hT' : T.card = a := (mem_filter.1 hT).2
    have e : ∀ u, split_dten a M T u =
        ∑ t ∈ (split_AT T).filter (fun t => split_rest a T t = u), M t := by
      intro u; rw [split_dten, Finset.sum_filter]
    calc ∑ u : Fin (j - a) → Fin n, split_dten a M T u ^ 2
        ≤ ∑ u : Fin (j - a) → Fin n, (j.descFactorial a : ℝ) *
            ∑ t ∈ (split_AT T).filter (fun t => split_rest a T t = u), M t ^ 2 := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [e]
          have hcs := sq_sum_le_card_mul_sum_sq
            (s := (split_AT T).filter (fun t => split_rest a T t = u)) (f := fun t => M t)
          refine hcs.trans (mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          exact_mod_cast split_fiber_card hj hT' u
      _ = (j.descFactorial a : ℝ) * ∑ t ∈ split_AT T, M t ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  gcongr
  have e2 : ∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = a), ∑ t ∈ split_AT T, M t ^ 2
      = ∑ t, M t ^ 2 * ((univ.filter (fun T : Finset (Fin n) => T.card = a)).filter
          (fun T => t ∈ split_AT T)).card := by
    have hin : ∀ T : Finset (Fin n), ∑ t ∈ split_AT T, M t ^ 2 =
        ∑ t, if t ∈ split_AT T then M t ^ 2 else 0 := fun T => by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_congr rfl (fun T _ => hin T), Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [e2, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [mul_comm]
  gcongr
  have hsub : (univ.filter (fun T : Finset (Fin n) => T.card = a)).filter
      (fun T => t ∈ split_AT T) ⊆ (univ.image t).powersetCard a := by
    intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    exact mem_powersetCard.2 ⟨(split_mem_AT.1 hT.2).2, hT.1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_powersetCard] at this
  have hc : (univ.image t).card ≤ j := by
    have := Finset.card_image_le (s := (univ : Finset (Fin j))) (f := t)
    rwa [card_univ, Fintype.card_fin] at this
  exact_mod_cast this.trans (Nat.choose_le_choose a hc)

lemma split_fact_div {j a : ℕ} (ha : a ≤ j) :
    ((j.factorial : ℝ) / (j - a).factorial) = j.descFactorial a := by
  have := Nat.factorial_mul_descFactorial ha
  have hpos : ((j - a).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [div_eq_iff hpos, ← this]; push_cast; ring

/-- Corrected form of `deriv_energy`: the bound needs `1 ≤ a` (at `a = 0` it would be the
order-`j` cleanliness that fails at the failing order). -/
theorem deriv_energy_pos {S : Finset (Cube n)} (hS : S.Nonempty) {Q : ℝ} (hQ : 0 ≤ Q) {j a : ℕ}
    (ha1 : 1 ≤ a) (ha : a ≤ j) (M : Tens n j) (hlow : ∀ i < j, CleanAt S i Q) :
    ∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = a),
        avgOn S (fun x => mlpoly (mlDeriv (pairCoef S M) T) (sv x) ^ 2)
      ≤ ((j.factorial : ℝ) / (j - a).factorial) * j.choose a * Q ^ (2 * (j - a)) * frob M ^ 2 := by
  have hj : 0 < j := by omega
  have hstep : ∀ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = a),
      avgOn S (fun x => mlpoly (mlDeriv (pairCoef S M) T) (sv x) ^ 2) ≤
        Q ^ (2 * (j - a)) * ∑ u : Fin (j - a) → Fin n, split_dten a M T u ^ 2 := by
    intro T hT
    have hT' : T.card = a := (mem_filter.1 hT).2
    have e : ∀ x, mlpoly (mlDeriv (pairCoef S M) T) (sv x) = wickPair S (split_dten a M T) x := by
      intro x; rw [split_deriv_pair, split_pair_dten S M hT']
    simp_rw [e]
    have hc := hlow (j - a) (by omega) (split_dten a M T)
    have hX : 0 ≤ avgOn S (fun x => wickPair S (split_dten a M T) x ^ 2) :=
      avgOn_nonneg _ fun _ _ => sq_nonneg _
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
    rw [Real.sq_sqrt hX, mul_pow, frob, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ← pow_mul, mul_comm (j - a) 2] at this
    exact this
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum, split_fact_div ha, frob, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hQ2 : 0 ≤ Q ^ (2 * (j - a)) := pow_nonneg hQ _
  calc Q ^ (2 * (j - a)) * ∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = a),
        ∑ u : Fin (j - a) → Fin n, split_dten a M T u ^ 2
      ≤ Q ^ (2 * (j - a)) * ((j.descFactorial a : ℝ) * j.choose a * ∑ t, M t ^ 2) :=
        mul_le_mul_of_nonneg_left (split_dten_sum hj M) hQ2
    _ = _ := by ring

/-- For `|T| > j` the derivative vanishes. -/
lemma split_deriv_big (S : Finset (Cube n)) {j : ℕ} (M : Tens n j) {T : Finset (Fin n)}
    (hT : j < T.card) (x : Cube n) : mlpoly (mlDeriv (pairCoef S M) T) (sv x) = 0 := by
  rw [split_deriv_pair]
  refine Finset.sum_eq_zero fun t ht => ?_
  exfalso
  have h1 := Finset.card_le_card (split_mem_AT.1 ht).2
  have h2 := Finset.card_image_le (s := (univ : Finset (Fin j))) (f := t)
  rw [card_univ, Fintype.card_fin] at h2
  omega

/-! ### The geometric sum with `Q = 300000 h` -/

theorem geom_small {h j : ℕ} (hh : 1 ≤ h) (hj : j ≤ h) :
    ∑ a ∈ Finset.Icc 1 j, (7 : ℝ) ^ a * ((j.factorial : ℝ) / (j - a).factorial) * j.choose a
      / Qpar h ^ (2 * a) ≤ 1 / 10 ^ 10 := by
  set r : ℝ := 7 / 300000 ^ 2 with hr
  have hH : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hterm : ∀ a ∈ Finset.Icc 1 j, (7 : ℝ) ^ a * ((j.factorial : ℝ) / (j - a).factorial) *
      j.choose a / Qpar h ^ (2 * a) ≤ r ^ a := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [split_fact_div ha.2]
    have h1 : (j.descFactorial a : ℝ) ≤ (h : ℝ) ^ a := by
      have := (Nat.descFactorial_le_pow j a).trans (Nat.pow_le_pow_left hj a)
      exact_mod_cast this
    have h2 : (j.choose a : ℝ) ≤ (h : ℝ) ^ a := by
      have := (Nat.choose_le_pow j a).trans (Nat.pow_le_pow_left hj a)
      exact_mod_cast this
    have hQ : Qpar h ^ (2 * a) = ((300000 : ℝ) ^ 2) ^ a * ((h : ℝ) ^ a) ^ 2 := by
      rw [Qpar, mul_pow, ← pow_mul, ← pow_mul, mul_comm a 2]
    have hpos : 0 < Qpar h ^ (2 * a) := by rw [Qpar]; positivity
    rw [div_le_iff₀ hpos, hQ, hr, div_pow]
    have hhpos : 0 ≤ (h : ℝ) ^ a := by positivity
    calc (7 : ℝ) ^ a * (j.descFactorial a : ℝ) * j.choose a ≤ 7 ^ a * (h : ℝ) ^ a * (h : ℝ) ^ a := by
          gcongr
      _ = 7 ^ a / ((300000 : ℝ) ^ 2) ^ a * (((300000 : ℝ) ^ 2) ^ a * ((h : ℝ) ^ a) ^ 2) := by
          field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  have hIcc : Finset.Icc 1 j = Finset.Ico 1 (j + 1) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  refine (geom_sum_Ico_le_of_lt_one (by rw [hr]; positivity) (by rw [hr]; norm_num)).trans ?_
  rw [hr]; norm_num

/-! ### Threshold lemma: median, sign and layer cake -/

/-- `2a · 1{a < c}`. -/
def split_ind (c : ℝ) (a : ℝ) : ℝ := if a < c then 2 * a else 0

lemma split_ind_eq (c : ℝ) : split_ind c = Set.indicator (Set.Iio c) (fun a => 2 * a) := by
  funext a; simp [split_ind, Set.indicator_apply]

lemma split_ind_integrable (c K : ℝ) :
    IntervalIntegrable (split_ind c) MeasureTheory.volume 0 K := by
  rw [split_ind_eq, intervalIntegrable_iff]
  have : IntervalIntegrable (fun a : ℝ => 2 * a) MeasureTheory.volume 0 K :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 K
  exact (intervalIntegrable_iff.1 this).indicator measurableSet_Iio

/-- Layer cake for one value: `∫₀^K 2a 1{a < c} da = c₊²` when `c₊ ≤ K`. -/
lemma split_ind_integral {c K : ℝ} (hK : max c 0 ≤ K) :
    ∫ a in (0 : ℝ)..K, split_ind c a = (max c 0) ^ 2 := by
  set c' := max c 0 with hc'
  have hc0 : 0 ≤ c' := le_max_right _ _
  have hK0 : 0 ≤ K := hc0.trans hK
  have hne : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ≠ c' := by
    rw [MeasureTheory.ae_iff]; simp
  have hae : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ∈ Set.uIoc 0 K →
      split_ind c x = Set.indicator {x | x ≤ c'} (fun a => 2 * a) x := by
    filter_upwards [hne] with x hx hxI
    rw [Set.uIoc_of_le hK0] at hxI
    have hx0 : 0 < x := hxI.1
    simp only [split_ind, Set.indicator_apply, Set.mem_setOf_eq]
    by_cases h : x < c
    · rw [if_pos h, if_pos (le_of_lt (lt_of_lt_of_le h (le_max_left _ _)))]
    · rw [if_neg h, if_neg]
      intro hle
      have : c' = c := by
        rw [hc']; exact max_eq_left (by
          by_contra h0; push_neg at h0
          have : c' = 0 := by rw [hc']; exact max_eq_right h0.le
          linarith)
      push_neg at h
      exact hx (le_antisymm hle (this ▸ h))
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_indicator ⟨hc0, hK⟩,
    intervalIntegral.integral_const_mul, integral_id]
  ring

lemma split_ind_identity (v w a : ℝ) :
    100 * (split_ind v a + split_ind w a - 2 * split_ind (min v w) a) - split_ind v a =
      2 * a * (100 * (if (a < v) ≠ (a < w) then 1 else 0) - (if a < v then 1 else 0)) := by
  unfold split_ind
  by_cases h1 : a < v <;> by_cases h2 : a < w <;> simp [h1, h2, lt_min_iff] <;> ring

lemma split_minpos (v w : ℝ) :
    max v 0 ^ 2 + max w 0 ^ 2 - 2 * max (min v w) 0 ^ 2 = |max v 0 ^ 2 - max w 0 ^ 2| := by
  rcases le_total v w with h | h
  · rw [min_eq_left h]
    have : max v 0 ^ 2 ≤ max w 0 ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) 2
    rw [abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h]
    have : max w 0 ^ 2 ≤ max v 0 ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) 2
    rw [abs_of_nonneg (by linarith)]; ring

open Classical in
/-- The layer-cake core: if `100 E|v₊² − w₊²| < E v₊²`, some threshold `a ≥ 0` has
`100 P(1{v>a} ≠ 1{w>a}) < P(v > a)`. -/
lemma split_layer {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (v w : Ω → ℝ)
    (hvw : 100 * E P (fun ω => |max (v ω) 0 ^ 2 - max (w ω) 0 ^ 2|) <
      E P (fun ω => max (v ω) 0 ^ 2)) :
    ∃ a : ℝ, 0 ≤ a ∧
      100 * Pr P (fun ω => (a < v ω) ≠ (a < w ω)) < Pr P (fun ω => a < v ω) := by
  by_contra hcon
  push_neg at hcon
  set K : ℝ := ∑ ω, (|v ω| + |w ω|) with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun ω _ => by positivity
  have hle : ∀ ω, |v ω| + |w ω| ≤ K := fun ω =>
    Finset.single_le_sum (f := fun ω => |v ω| + |w ω|) (fun ω _ => by positivity) (mem_univ ω)
  have hv : ∀ ω, max (v ω) 0 ≤ K := fun ω => by
    have := hle ω; have := abs_nonneg (w ω)
    exact max_le (by linarith [le_abs_self (v ω)]) hK0
  have hw : ∀ ω, max (w ω) 0 ≤ K := fun ω => by
    have := hle ω; have := abs_nonneg (v ω)
    exact max_le (by linarith [le_abs_self (w ω)]) hK0
  have hm : ∀ ω, max (min (v ω) (w ω)) 0 ≤ K := fun ω =>
    (max_le_max (min_le_left _ _) le_rfl).trans (hv ω)
  let H : ℝ → ℝ := fun a => ∑ ω, P.μ ω * (100 * (split_ind (v ω) a + split_ind (w ω) a
    - 2 * split_ind (min (v ω) (w ω)) a) - split_ind (v ω) a)
  have hH : ∀ a ∈ Set.Icc 0 K, 0 ≤ H a := by
    intro a ha
    have hc := hcon a ha.1
    have key : H a = 2 * a * (100 * Pr P (fun ω => (a < v ω) ≠ (a < w ω)) -
        Pr P (fun ω => a < v ω)) := by
      simp only [H, split_ind_identity]
      rw [Pr_eq_E, Pr_eq_E, E_real, E_real, Finset.mul_sum, mul_sub, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [key]
    exact mul_nonneg (by linarith [ha.1]) (by linarith)
  have hint : ∫ a in (0 : ℝ)..K, H a =
      ∑ ω, P.μ ω * (100 * |max (v ω) 0 ^ 2 - max (w ω) 0 ^ 2| - max (v ω) 0 ^ 2) := by
    simp only [H]
    have hI := split_ind_integrable
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun ω _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
        intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
        split_ind_integral (hv ω), split_ind_integral (hw ω), split_ind_integral (hm ω),
        ← split_minpos]
      all_goals first
        | exact hI _ _
        | exact (hI _ _).add (hI _ _)
        | exact (hI _ _).const_mul _
        | exact ((hI _ _).add (hI _ _)).sub ((hI _ _).const_mul _)
        | exact (((hI _ _).add (hI _ _)).sub ((hI _ _).const_mul _)).const_mul _
    · intro ω _
      exact ((((hI _ _).add (hI _ _)).sub ((hI _ _).const_mul _)).const_mul _).sub (hI _ _)
        |>.const_mul _
  have h1 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hK0 hH
  rw [hint] at h1
  have h2 : ∑ ω, P.μ ω * (100 * |max (v ω) 0 ^ 2 - max (w ω) 0 ^ 2| - max (v ω) 0 ^ 2) =
      100 * E P (fun ω => |max (v ω) 0 ^ 2 - max (w ω) 0 ^ 2|) - E P (fun ω => max (v ω) 0 ^ 2) := by
    rw [E_real, E_real, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  linarith

lemma split_Pr_compl {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (A : Ω → Prop) [DecidablePred A] :
    Pr P A + Pr P (fun ω => ¬ A ω) = 1 := by
  rw [Pr, Pr, Finset.sum_filter_add_sum_filter_not, P.sum_one]

lemma split_median {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (f : Ω → ℝ) :
    ∃ m : ℝ, Pr P (fun ω => m < f ω) ≤ 1 / 2 ∧ Pr P (fun ω => f ω < m) ≤ 1 / 2 := by
  classical
  have := P.nonempty
  set V : Finset ℝ := univ.image f
  have hV : V.Nonempty := Finset.univ_nonempty.image f
  set C := V.filter (fun t => 1 / 2 ≤ Pr P (fun ω => f ω ≤ t))
  have hC : C.Nonempty := by
    refine ⟨V.max' hV, mem_filter.2 ⟨V.max'_mem hV, ?_⟩⟩
    have : Pr P (fun ω => f ω ≤ V.max' hV) = 1 := by
      rw [Pr, Finset.filter_true_of_mem fun ω _ => V.le_max' _ (mem_image_of_mem f (mem_univ ω)),
        P.sum_one]
    rw [this]; norm_num
  refine ⟨C.min' hC, ?_, ?_⟩
  · have h1 := (mem_filter.1 (C.min'_mem hC)).2
    have h2 := split_Pr_compl P (fun ω => f ω ≤ C.min' hC)
    have h3 : Pr P (fun ω => ¬ f ω ≤ C.min' hC) = Pr P (fun ω => C.min' hC < f ω) := by
      simp only [not_le]
    linarith
  · by_contra hgt
    push_neg at hgt
    have hL : (univ.filter (fun ω => f ω < C.min' hC)).Nonempty := by
      by_contra hL
      rw [Finset.not_nonempty_iff_eq_empty] at hL
      have : Pr P (fun ω => f ω < C.min' hC) = 0 := by rw [Pr, hL]; simp
      linarith
    obtain ⟨ω0, hω0, hmax⟩ := Finset.exists_max_image _ f hL
    have hge : Pr P (fun ω => f ω < C.min' hC) ≤ Pr P (fun ω => f ω ≤ f ω0) :=
      Pr_mono P fun ω hω => hmax ω (mem_filter.2 ⟨mem_univ _, hω⟩)
    have ht'C : f ω0 ∈ C := mem_filter.2 ⟨mem_image_of_mem f (mem_univ _), by linarith⟩
    have h1 := C.min'_le _ ht'C
    have h2 : f ω0 < C.min' hC := (mem_filter.1 hω0).2
    linarith

lemma split_possq (x y : ℝ) :
    |max x 0 ^ 2 - max y 0 ^ 2| ≤ 1001 * (x - y) ^ 2 + max x 0 ^ 2 / 1000 := by
  set X := max x 0
  set Y := max y 0
  have hX : 0 ≤ X := le_max_right _ _
  have hY : 0 ≤ Y := le_max_right _ _
  have he : |X - Y| ≤ |x - y| := abs_max_sub_max_le_abs x y 0
  have h1 : |X ^ 2 - Y ^ 2| = |X - Y| * (X + Y) := by
    rw [show X ^ 2 - Y ^ 2 = (X - Y) * (X + Y) by ring, abs_mul, abs_of_nonneg (add_nonneg hX hY)]
  have h2 : Y ≤ X + |X - Y| := by
    have := neg_abs_le (X - Y); linarith
  have h3 : (x - y) ^ 2 = |x - y| ^ 2 := (sq_abs _).symm
  have h4 : |X - Y| * (X + Y) ≤ |x - y| * (2 * X + |x - y|) := by
    have hd := abs_nonneg (X - Y)
    calc |X - Y| * (X + Y) ≤ |X - Y| * (2 * X + |X - Y|) :=
          mul_le_mul_of_nonneg_left (by linarith) hd
      _ ≤ |x - y| * (2 * X + |x - y|) :=
          mul_le_mul he (by linarith) (by positivity) (abs_nonneg _)
  rw [h1, h3]
  nlinarith [sq_nonneg (1000 * |x - y| - X), abs_nonneg (x - y)]

lemma split_E_sq_shift {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (f : Ω → ℝ) (m : ℝ) :
    E P (fun ω => (f ω - m) ^ 2) = E P (fun ω => f ω ^ 2) - 2 * m * E P f + m ^ 2 := by
  simp only [E_real]
  have h := P.sum_one
  calc ∑ ω, P.μ ω * (f ω - m) ^ 2
      = ∑ ω, (P.μ ω * f ω ^ 2 - 2 * m * (P.μ ω * f ω) + m ^ 2 * P.μ ω) :=
        Finset.sum_congr rfl fun ω _ => by ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h]
        ring

open Classical in
/-- Corrected form of `threshold_exists`: the statement needs `E f = 0` (a constant `f` has no
threshold with `0 < P ≤ 1/2`). In the refinement lemma `f = ⟨M, W_j⟩` with `j ≥ 1` is centered. -/
theorem threshold_exists_centered {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (f g : Ω → ℝ)
    (hfg : E P (fun ω => (g ω - f ω) ^ 2) ≤ 1 / 10 ^ 10 * E P (fun ω => f ω ^ 2))
    (hf : 0 < E P (fun ω => f ω ^ 2)) (hmean : E P f = 0) :
    ∃ σ m a : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 < Pr P (fun ω => a < σ * (f ω - m)) ∧ Pr P (fun ω => a < σ * (f ω - m)) ≤ 1 / 2 ∧
      Pr P (fun ω => (a < σ * (f ω - m)) ≠ (a < σ * (g ω - m)))
        ≤ Pr P (fun ω => a < σ * (f ω - m)) / 100 := by
  obtain ⟨m, hm1, hm2⟩ := split_median P f
  set Up := E P (fun ω => max (f ω - m) 0 ^ 2)
  set Um := E P (fun ω => max (m - f ω) 0 ^ 2)
  have hsum : Up + Um = E P (fun ω => f ω ^ 2) + m ^ 2 := by
    have hsq := split_E_sq_shift P f m
    rw [hmean] at hsq
    rw [show E P (fun ω => f ω ^ 2) + m ^ 2 = E P (fun ω => (f ω - m) ^ 2) by rw [hsq]; ring,
      ← E_add]
    congr 1; funext ω
    rcases le_total (f ω) m with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  -- choose the sign with the larger positive part
  obtain ⟨σ, hσ, hU, hP0⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      E P (fun ω => (f ω ^ 2)) / 2 ≤ E P (fun ω => max (σ * (f ω - m)) 0 ^ 2) ∧
      Pr P (fun ω => 0 < σ * (f ω - m)) ≤ 1 / 2 := by
    have hm0 : 0 ≤ m ^ 2 := sq_nonneg m
    by_cases hc : Um ≤ Up
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · simp only [one_mul]; change _ ≤ Up; linarith
      · refine (Pr_mono P fun ω h => ?_).trans hm1
        simp only [one_mul] at h; linarith
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · have : E P (fun ω => max (-1 * (f ω - m)) 0 ^ 2) = Um := by
          congr 1; funext ω; ring_nf
        rw [this]; push_neg at hc; linarith
      · refine (Pr_mono P fun ω h => ?_).trans hm2
        linarith
  set v : Ω → ℝ := fun ω => σ * (f ω - m)
  set w : Ω → ℝ := fun ω => σ * (g ω - m)
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hd : E P (fun ω => (v ω - w ω) ^ 2) = E P (fun ω => (g ω - f ω) ^ 2) := by
    congr 1; funext ω
    simp only [v, w]
    have : (σ * (f ω - m) - σ * (g ω - m)) ^ 2 = σ ^ 2 * (g ω - f ω) ^ 2 := by ring
    rw [this, hσ2, one_mul]
  set U := E P (fun ω => max (v ω) 0 ^ 2)
  have hUpos : 0 < U := by
    have : E P (fun ω => f ω ^ 2) / 2 ≤ U := hU
    linarith
  have hvw : 100 * E P (fun ω => |max (v ω) 0 ^ 2 - max (w ω) 0 ^ 2|) < U := by
    have h1 : E P (fun ω => |max (v ω) 0 ^ 2 - max (w ω) 0 ^ 2|) ≤
        1001 * E P (fun ω => (v ω - w ω) ^ 2) + U / 1000 := by
      have := E_mono P (fun ω => split_possq (v ω) (w ω))
      rw [E_add, E_mul_left] at this
      have e : E P (fun ω => max (v ω) 0 ^ 2 / 1000) = U / 1000 := by
        rw [show (fun ω => max (v ω) 0 ^ 2 / 1000) = fun ω => (1 / 1000) * max (v ω) 0 ^ 2 from
          funext fun ω => by ring, E_mul_left]; ring
      rw [e] at this; exact this
    have hU' : E P (fun ω => f ω ^ 2) / 2 ≤ U := hU
    rw [hd] at h1
    nlinarith
  obtain ⟨a, ha0, ha⟩ := split_layer P v w hvw
  have hdis0 : 0 ≤ Pr P (fun ω => (a < v ω) ≠ (a < w ω)) := Pr_nonneg P _
  refine ⟨σ, m, a, hσ, ?_, ?_, ?_⟩
  · linarith
  · exact (Pr_mono P fun ω h => lt_of_le_of_lt ha0 h).trans hP0
  · linarith

open Classical in
/-- `threshold_exists` as fixed in the blueprint is false: for `f = g = 1` no threshold event has
probability in `(0, 1/2]`. -/
theorem threshold_exists_false :
    ¬ (∀ (P : FinProb Unit) (f g : Unit → ℝ),
      E P (fun ω => (g ω - f ω) ^ 2) ≤ 1 / 10 ^ 10 * E P (fun ω => f ω ^ 2) →
      0 < E P (fun ω => f ω ^ 2) →
      ∃ σ m a : ℝ, (σ = 1 ∨ σ = -1) ∧
        0 < Pr P (fun ω => a < σ * (f ω - m)) ∧ Pr P (fun ω => a < σ * (f ω - m)) ≤ 1 / 2 ∧
        Pr P (fun ω => (a < σ * (f ω - m)) ≠ (a < σ * (g ω - m)))
          ≤ Pr P (fun ω => a < σ * (f ω - m)) / 100) := by
  intro H
  let P : FinProb Unit := ⟨fun _ => 1, fun _ => one_pos, by simp⟩
  obtain ⟨σ, m, a, _, h1, h2, _⟩ := H P (fun _ => 1) (fun _ => 1) (by simp [E_real, P])
    (by simp [E_real, P])
  by_cases h : a < σ * (1 - m)
  · have : Pr P (fun _ : Unit => a < σ * (1 - m)) = 1 := by simp [Pr, h, P]
    rw [this] at h2; norm_num at h2
  · have : Pr P (fun _ : Unit => a < σ * (1 - m)) = 0 := by simp [Pr, h]
    rw [this] at h1; exact lt_irrefl _ h1

/-! ### One split: (13) and the drift `ΔΨ ≥ 4 ΔL` -/

lemma split_ret_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (T : Finset (Fin n)) : 0 < ret θ T := by
  unfold ret
  have : 0 < 1 - θ := by linarith
  positivity

/-- Joint law of `(X, T₀)`: `X` uniform on `S`, `T₀` the `θ`-retention set. -/
def split_law (S : Finset (Cube n)) (hS : S.Nonempty) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    FinProb ({x // x ∈ S} × Finset (Fin n)) where
  μ p := ret θ p.2 / S.card
  pos p := div_pos (split_ret_pos h0 h1 p.2) (by exact_mod_cast hS.card_pos)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    simp_rw [← Finset.sum_div, sum_ret]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp

lemma split_E_law (S : Finset (Cube n)) (hS : S.Nonempty) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (G : Cube n → Finset (Fin n) → ℝ) :
    E (split_law S hS h0 h1) (fun p => G p.1.1 p.2) =
      avgOn S (fun x => ∑ T, ret θ T * G x T) := by
  rw [E_real, Fintype.sum_prod_type, avgOn, Finset.sum_div]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [split_law]; ring

lemma split_Pr_law (S : Finset (Cube n)) (hS : S.Nonempty) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (A : Cube n → Finset (Fin n) → Prop) [∀ x T, Decidable (A x T)] :
    Pr (split_law S hS h0 h1) (fun p => A p.1.1 p.2) =
      ∑ T, ret θ T * (((S.filter (fun x => A x T)).card : ℝ) / S.card) := by
  rw [Pr_eq_E, split_E_law S hS h0 h1 (fun x T => if A x T then (1 : ℝ) else 0), avgOn,
    Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.mul_sum, Finset.sum_boole, mul_div_assoc]

lemma split_Pr_congr {Ω : Type*} [Fintype Ω] (P : FinProb Ω) {A B : Ω → Prop} [DecidablePred A]
    [DecidablePred B] (h : ∀ ω, A ω ↔ B ω) : Pr P A = Pr P B := by
  unfold Pr; congr 1; ext ω; simp [h ω]

/-- The predictor read from the retained coordinates only. -/
def split_retY (θ : ℝ) (T : Finset (Fin n)) (y : T → Bool) : Fin n → ℝ :=
  fun i => if h : i ∈ T then sgn (y ⟨i, h⟩) / θ else 0

lemma split_retain_eq (θ : ℝ) (T : Finset (Fin n)) (x : Cube n) :
    retain θ T x = split_retY θ T (resT T x) := by
  funext i; by_cases h : i ∈ T <;> simp [retain, split_retY, resT, h]

/-- The prediction error of the failing test is at most `10⁻¹⁰ ‖f‖²`. -/
lemma split_pred_error {S : Finset (Cube n)} (hS : S.Nonempty) {h j : ℕ} (hh : 1 ≤ h)
    (hjh : j ≤ h) (M : Tens n j) (hlow : ∀ i < j, CleanAt S i (Qpar h))
    (hM : Qpar h ^ (2 * j) * frob M ^ 2 < avgOn S (fun x => wickPair S M x ^ 2)) :
    avgOn S (fun x => ∑ T, ret (1 / 8) T *
        (mlpoly (pairCoef S M) (retain (1 / 8) T x) - mlpoly (pairCoef S M) (sv x)) ^ 2)
      ≤ 1 / 10 ^ 10 * avgOn S (fun x => wickPair S M x ^ 2) := by
  set Q := Qpar h with hQdef
  have hQ : 0 < Q := by rw [hQdef, Qpar]; have : (1 : ℝ) ≤ h := by exact_mod_cast hh
                        positivity
  set α := pairCoef S M
  have h7 : (1 - (1 / 8 : ℝ)) / (1 / 8) = 7 := by norm_num
  simp_rw [predict_identity α (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) _, h7]
  rw [avgOn_sum]
  simp_rw [avgOn_mul_left]
  set N := univ.filter (fun T : Finset (Fin n) => T.Nonempty)
  set F : Finset (Fin n) → ℝ := fun T => (7 : ℝ) ^ T.card *
    avgOn S (fun x => mlpoly (mlDeriv α T) (sv x) ^ 2)
  have hgroup : ∑ T ∈ N, F T =
      ∑ a ∈ Finset.Icc 1 n, ∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = a), F T := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := N) (t := Finset.Icc 1 n) (g := Finset.card)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      congr 1
      ext T
      simp only [N, mem_filter, mem_univ, true_and, Finset.mem_Icc] at ha ⊢
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro hT; refine ⟨Finset.card_pos.1 (by omega), hT⟩
    · intro T hT
      simp only [N, mem_filter, mem_univ, true_and] at hT
      rw [Finset.mem_Icc]
      exact ⟨Finset.card_pos.2 hT, by simpa using Finset.card_le_univ T⟩
  set G : ℕ → ℝ := fun a => (7 : ℝ) ^ a * ((j.factorial : ℝ) / (j - a).factorial) * j.choose a *
    Q ^ (2 * (j - a)) * frob M ^ 2
  have hG0 : ∀ a, 0 ≤ G a := fun a => by
    simp only [G]
    have : 0 ≤ ((j.factorial : ℝ) / (j - a).factorial) := by positivity
    have : 0 ≤ Q ^ (2 * (j - a)) := by positivity
    positivity
  have hlevel : ∀ a ∈ Finset.Icc 1 n,
      ∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = a), F T ≤ if a ≤ j then G a else 0 := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have e : ∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = a), F T =
        (7 : ℝ) ^ a * ∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = a),
          avgOn S (fun x => mlpoly (mlDeriv α T) (sv x) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun T hT => by simp only [F, (mem_filter.1 hT).2]
    rw [e]
    split_ifs with haj
    · have := deriv_energy_pos hS hQ.le ha.1 haj M hlow
      simp only [G]
      have h7 : (0 : ℝ) ≤ 7 ^ a := by positivity
      calc (7 : ℝ) ^ a * _ ≤ 7 ^ a * (((j.factorial : ℝ) / (j - a).factorial) * j.choose a *
            Q ^ (2 * (j - a)) * frob M ^ 2) := mul_le_mul_of_nonneg_left this h7
        _ = _ := by ring
    · push_neg at haj
      have : ∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = a),
          avgOn S (fun x => mlpoly (mlDeriv α T) (sv x) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hT' : j < T.card := by rw [(mem_filter.1 hT).2]; exact haj
        have hz : ∀ x, mlpoly (mlDeriv α T) (sv x) = 0 := fun x => split_deriv_big S M hT' x
        simp [hz, avgOn]
      rw [this, mul_zero]
  have hsum : ∑ a ∈ Finset.Icc 1 n, (if a ≤ j then G a else 0) ≤ ∑ a ∈ Finset.Icc 1 j, G a := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => hG0 a
    intro a ha; simp only [mem_filter, Finset.mem_Icc] at ha ⊢; omega
  have hgeom : ∑ a ∈ Finset.Icc 1 j, G a ≤ Q ^ (2 * j) * frob M ^ 2 * (1 / 10 ^ 10) := by
    have e : ∀ a ∈ Finset.Icc 1 j, G a = Q ^ (2 * j) * frob M ^ 2 *
        ((7 : ℝ) ^ a * ((j.factorial : ℝ) / (j - a).factorial) * j.choose a / Q ^ (2 * a)) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      simp only [G]
      have : Q ^ (2 * (j - a)) = Q ^ (2 * j) / Q ^ (2 * a) := by
        rw [div_eq_mul_inv, ← pow_sub₀ Q hQ.ne' (by omega : 2 * a ≤ 2 * j)]; congr 1; omega
      rw [this]; field_simp
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_small hh hjh) (by positivity)
  change ∑ T ∈ N, F T ≤ _
  rw [hgroup]
  calc _ ≤ ∑ a ∈ Finset.Icc 1 n, (if a ≤ j then G a else 0) := Finset.sum_le_sum hlevel
    _ ≤ _ := hsum
    _ ≤ _ := hgeom
    _ ≤ _ := by nlinarith

theorem split_step {S : Finset (Cube n)} (hS : S.Nonempty) {h : ℕ} (hh : 1 ≤ h)
    (hbad : ¬ CleanTo S h (Qpar h)) :
    ∃ S1 : Finset (Cube n), S1 ⊆ S ∧ S1.Nonempty ∧ (S \ S1).Nonempty ∧
      4 * Real.binEntropy ((S1.card : ℝ) / S.card) ≤
        ((S1.card : ℝ) * Psi (1 / 8) S1 + ((S \ S1).card : ℝ) * Psi (1 / 8) (S \ S1)) / S.card
          - Psi (1 / 8) S := by
  classical
  set Q := Qpar h with hQdef
  -- the smallest failing order
  have hex : ∃ j, j ≤ h ∧ ¬ CleanAt S j Q := by
    unfold CleanTo at hbad; push_neg at hbad; exact hbad
  obtain ⟨hjh, hjbad⟩ := Nat.find_spec hex
  set j := Nat.find hex with hjdef
  have hlow : ∀ i < j, CleanAt S i Q := fun i hi => by
    by_contra hc; exact Nat.find_min hex hi ⟨le_trans hi.le hjh, hc⟩
  have hj1 : 1 ≤ j := by
    by_contra h0; push_neg at h0
    have hj0 : j = 0 := by omega
    exact hjbad (hj0 ▸ split_cleanAt_zero hS Q)
  obtain ⟨M, hM⟩ : ∃ M : Tens n j, Q ^ j * frob M <
      Real.sqrt (avgOn S (fun x => wickPair S M x ^ 2)) := by
    have := hjbad; unfold CleanAt at this; push_neg at this; exact this
  have hQ0 : 0 ≤ Q := by rw [hQdef, Qpar]; positivity
  have hM2 : Q ^ (2 * j) * frob M ^ 2 < avgOn S (fun x => wickPair S M x ^ 2) := by
    have := (Real.lt_sqrt (mul_nonneg (pow_nonneg hQ0 j) (Real.sqrt_nonneg _))).1 hM
    rwa [mul_pow, ← pow_mul, mul_comm j 2] at this
  set f : Cube n → ℝ := fun x => wickPair S M x with hfdef
  set α := pairCoef S M
  have hfα : ∀ x, f x = mlpoly α (sv x) := fun x => wickPair_eq S M x
  set fh : Cube n → Finset (Fin n) → ℝ := fun x T => mlpoly α (retain (1 / 8) T x)
  -- centering
  have hmean0 : avgOn S f = 0 := by
    simp only [hfdef, wickPair]
    rw [avgOn_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : Function.Injective t
    · simp only [ht, if_true]
      rw [avgOn_mul_left, split_avg_wick hS ⟨_, mem_image_of_mem t (mem_univ ⟨0, hj1⟩)⟩, mul_zero]
    · simp [ht, avgOn]
  have h0 : (0 : ℝ) < 1 / 8 := by norm_num
  have h1 : (1 / 8 : ℝ) < 1 := by norm_num
  set P := split_law S hS h0 h1
  have hEf2 : E P (fun p => f p.1.1 ^ 2) = avgOn S (fun x => f x ^ 2) := by
    rw [split_E_law S hS h0 h1 (fun x _ => f x ^ 2)]
    simp_rw [← Finset.sum_mul, sum_ret, one_mul]
  have hEf : E P (fun p => f p.1.1) = 0 := by
    rw [split_E_law S hS h0 h1 (fun x _ => f x)]
    simp_rw [← Finset.sum_mul, sum_ret, one_mul]; exact hmean0
  have hErr : E P (fun p => (fh p.1.1 p.2 - f p.1.1) ^ 2) ≤ 1 / 10 ^ 10 * E P (fun p => f p.1.1 ^ 2) := by
    rw [split_E_law S hS h0 h1 (fun x T => (fh x T - f x) ^ 2), hEf2]
    calc _ = avgOn S (fun x => ∑ T, ret (1 / 8) T * (mlpoly (pairCoef S M) (retain (1 / 8) T x)
          - mlpoly (pairCoef S M) (sv x)) ^ 2) := by
          congr 1; funext x; congr 1; funext T; rw [hfα]
      _ ≤ _ := split_pred_error hS hh hjh M hlow hM2
  have hpos : 0 < E P (fun p => f p.1.1 ^ 2) := by
    rw [hEf2]; have : 0 ≤ Q ^ (2 * j) * frob M ^ 2 := mul_nonneg (pow_nonneg hQ0 _) (sq_nonneg _)
    linarith
  obtain ⟨σ, m, a, hσ, hp0, hp1, hpe⟩ := threshold_exists_centered P (fun p => f p.1.1)
    (fun p => fh p.1.1 p.2) hErr hpos hEf
  obtain ⟨S1, hS1⟩ : ∃ S1 : Finset (Cube n), S1 = S.filter (fun x => a < σ * (f x - m)) :=
    ⟨_, rfl⟩
  have hS1sub : S1 ⊆ S := by rw [hS1]; exact filter_subset _ _
  have hpS1 : Pr P (fun p => a < σ * (f p.1.1 - m)) = (S1.card : ℝ) / S.card := by
    rw [split_Pr_law S hS h0 h1 (fun x _ => a < σ * (f x - m))]
    simp_rw [← Finset.sum_mul, sum_ret, one_mul]
    rw [hS1]
  -- the fiber error in the form used by `fano_avg`
  let Bhat : (T : Finset (Fin n)) → (T → Bool) → Bool := fun T y =>
    decide (a < σ * (mlpoly α (split_retY (1 / 8) T y) - m))
  have hfilt : ∀ T, S.filter (fun x => decide (x ∈ S1) ≠ Bhat T (resT T x)) =
      S.filter (fun x => (a < σ * (f x - m)) ≠ (a < σ * (fh x T - m))) := by
    intro T
    refine Finset.filter_congr fun x hx => ?_
    have hx1 : (x ∈ S1) ↔ a < σ * (f x - m) := by rw [hS1, mem_filter]; simp [hx]
    simp only [Bhat, fh, split_retain_eq, ne_eq, decide_eq_decide, hx1, eq_iff_iff]
  set err := ∑ T : Finset (Fin n), ret (1 / 8) T *
      (((S.filter (fun x => decide (x ∈ S1) ≠ Bhat T (resT T x))).card : ℝ) / S.card) with herr
  have herrPr : err = Pr P (fun p => (a < σ * (f p.1.1 - m)) ≠ (a < σ * (fh p.1.1 p.2 - m))) := by
    rw [herr, split_Pr_law S hS h0 h1 (fun x T => (a < σ * (f x - m)) ≠ (a < σ * (fh x T - m)))]
    exact Finset.sum_congr rfl fun T _ => by rw [hfilt T]
  set p := (S1.card : ℝ) / S.card with hpdef
  have hp0' : 0 < p := by rw [← hpS1]; exact hp0
  have hp1' : p ≤ 1 / 2 := by rw [← hpS1]; exact hp1
  have herr1 : err ≤ p / 100 := by
    rw [herrPr, ← hpS1]
    refine le_trans (le_of_eq ?_) hpe
    exact split_Pr_congr P fun _ => Iff.rfl
  have herr0 : 0 ≤ err := by rw [herrPr]; exact Pr_nonneg P _
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hne1 : S1.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < S1.card := by
      have := hp0'; rw [hpdef] at this; exact (div_pos_iff_of_pos_right hSc).1 this
    exact_mod_cast this
  have hne2 : (S \ S1).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro he
    have hsub : S ⊆ S1 := Finset.sdiff_eq_empty_iff_subset.1 he
    have hEq : S1 = S := Finset.Subset.antisymm hS1sub hsub
    have : p = 1 := by rw [hpdef, hEq]; field_simp
    linarith
  refine ⟨S1, hS1sub, hne1, hne2, ?_⟩
  rw [split_Psi hS1sub hne1 hne2 h0]
  have hfano := fano_avg hS1sub hS h0 h1 Bhat (by rw [← herr]; linarith)
  rw [← herr] at hfano
  have hmono : Real.binEntropy err ≤ Real.binEntropy (p / 100) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨herr0, by norm_num; linarith⟩
      ⟨by positivity, by norm_num; linarith⟩ herr1
  have hhund := binEntropy_hundredth hp0' hp1'
  rw [← hpdef] at hfano
  have h8 : ((1 : ℝ) / 8)⁻¹ = 8 := by norm_num
  rw [h8]
  linarith

/-! ### Building partitions -/

/-- A partition of `S` from pairwise disjoint nonempty parts with union `S`. -/
def split_mkPart {α : Type*} [DecidableEq α] (S : Finset α) (F : Finset (Finset α))
    (hdisj : (F : Set (Finset α)).PairwiseDisjoint id) (hsup : F.sup id = S) (hne : ∅ ∉ F) :
    Finpartition S where
  parts := F
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 hdisj
  sup_parts := hsup
  bot_notMem := by rw [Finset.bot_eq_empty]; exact hne

lemma split_empty_notMem {α : Type*} [DecidableEq α] {S : Finset α} (P : Finpartition S) :
    ∅ ∉ P.parts := fun h => P.ne_bot h rfl

/-- Gluing partitions of two disjoint pieces of `S`. -/
def split_glue {α : Type*} [DecidableEq α] {S S1 S2 : Finset α} (P1 : Finpartition S1)
    (P2 : Finpartition S2) (hd : Disjoint S1 S2) (hU : S1 ∪ S2 = S) : Finpartition S :=
  split_mkPart S (P1.parts ∪ P2.parts)
    (by
      rw [Finset.coe_union, Set.pairwiseDisjoint_union]
      refine ⟨P1.disjoint, P2.disjoint, fun c1 h1 c2 h2 _ => ?_⟩
      exact hd.mono (P1.le h1) (P2.le h2))
    (by rw [Finset.sup_union, P1.sup_parts, P2.sup_parts]; exact hU)
    (by
      rw [Finset.mem_union, not_or]
      exact ⟨split_empty_notMem P1, split_empty_notMem P2⟩)

lemma split_glue_parts {α : Type*} [DecidableEq α] {S S1 S2 : Finset α} (P1 : Finpartition S1)
    (P2 : Finpartition S2) (hd : Disjoint S1 S2) (hU : S1 ∪ S2 = S) :
    (split_glue P1 P2 hd hU).parts = P1.parts ∪ P2.parts := rfl

lemma split_parts_disjoint {α : Type*} [DecidableEq α] {S1 S2 : Finset α} (P1 : Finpartition S1)
    (P2 : Finpartition S2) (hd : Disjoint S1 S2) : Disjoint P1.parts P2.parts := by
  rw [Finset.disjoint_left]
  intro c h1 h2
  have hc := P1.nonempty_of_mem_parts h1
  obtain ⟨x, hx⟩ := hc
  exact Finset.disjoint_left.1 hd (P1.le h1 hx) (P2.le h2 hx)

/-! ### `E L* ≤ (4/3) l` -/

lemma split_mean_aux {h : ℕ} (hh : 1 ≤ h) : ∀ (N : ℕ) (S : Finset (Cube n)), S.card = N →
    S.Nonempty → ∃ P : Finpartition S, (∀ c ∈ P.parts, CleanTo c h (Qpar h)) ∧
      (S.card : ℝ) * (Psi (1 / 8) S - 4 * info S) ≤
        ∑ c ∈ P.parts, (c.card : ℝ) * (Psi (1 / 8) c - 4 * info c) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S hSN hS
  by_cases hc : CleanTo S h (Qpar h)
  · refine ⟨Finpartition.indiscrete hS.ne_empty, ?_, ?_⟩
    · intro c hc'
      rw [Finpartition.indiscrete_parts, mem_singleton] at hc'
      rw [hc']; exact hc
    · rw [Finpartition.indiscrete_parts, sum_singleton]
  · obtain ⟨S1, hsub, hne1, hne2, hdrift⟩ := split_step hS hh hc
    have hlt1 : S1.card < N := by
      rw [← hSN]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun he => ?_⟩)
      rw [he, sdiff_self] at hne2; exact Finset.not_nonempty_empty hne2
    have hlt2 : (S \ S1).card < N := by
      rw [← hSN]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, fun he => ?_⟩)
      obtain ⟨x, hx⟩ := hne1
      have : x ∈ S \ S1 := by rw [he]; exact hsub hx
      exact (mem_sdiff.1 this).2 hx
    obtain ⟨P1, hc1, hi1⟩ := ih _ hlt1 S1 rfl hne1
    obtain ⟨P2, hc2, hi2⟩ := ih _ hlt2 (S \ S1) rfl hne2
    have hd : Disjoint S1 (S \ S1) := disjoint_sdiff
    have hU : S1 ∪ (S \ S1) = S := Finset.union_sdiff_of_subset hsub
    refine ⟨split_glue P1 P2 hd hU, ?_, ?_⟩
    · intro c hc'
      rw [split_glue_parts, mem_union] at hc'
      rcases hc' with h1 | h2
      · exact hc1 c h1
      · exact hc2 c h2
    · rw [split_glue_parts, Finset.sum_union (split_parts_disjoint P1 P2 hd)]
      have hinfo := split_info hsub hne1 hne2
      have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
      set X := (S1.card : ℝ) * info S1 + ((S \ S1).card : ℝ) * info (S \ S1)
      set Y := (S1.card : ℝ) * Psi (1 / 8) S1 + ((S \ S1).card : ℝ) * Psi (1 / 8) (S \ S1)
      have hcomb : 4 * (X / S.card - info S) ≤ Y / S.card - Psi (1 / 8) S := by
        rw [hinfo]; exact hdrift
      have := mul_le_mul_of_nonneg_right hcomb hs.le
      have e1 : (X / S.card - info S) * S.card = X - info S * S.card := by
        rw [sub_mul, div_mul_cancel₀ _ hs.ne']
      have e2 : (Y / S.card - Psi (1 / 8) S) * S.card = Y - Psi (1 / 8) S * S.card := by
        rw [sub_mul, div_mul_cancel₀ _ hs.ne']
      rw [mul_assoc, e1, e2] at this
      have hX : X = (S1.card : ℝ) * info S1 + ((S \ S1).card : ℝ) * info (S \ S1) := rfl
      have hY : Y = (S1.card : ℝ) * Psi (1 / 8) S1 + ((S \ S1).card : ℝ) * Psi (1 / 8) (S \ S1) :=
        rfl
      nlinarith

theorem mean_partition {S : Finset (Cube n)} (hS : S.Nonempty) {h : ℕ} (hh : 1 ≤ h) :
    ∃ P : Finpartition S, (∀ c ∈ P.parts, CleanTo c h (Qpar h)) ∧
      3 * ∑ c ∈ P.parts, (c.card : ℝ) / S.card * info c ≤ 4 * info S := by
  obtain ⟨P, hcl, hinv⟩ := split_mean_aux hh S.card S rfl hS
  refine ⟨P, hcl, ?_⟩
  have h0 : (0 : ℝ) < 1 / 8 := by norm_num
  have h1 : (1 / 8 : ℝ) ≤ 1 := by norm_num
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hPsi : ∑ c ∈ P.parts, (c.card : ℝ) * (Psi (1 / 8) c - 4 * info c) ≤
      ∑ c ∈ P.parts, (c.card : ℝ) * (info c - 4 * info c) := by
    refine Finset.sum_le_sum fun c hc => ?_
    have := Psi_le_info (P.nonempty_of_mem_parts hc) h0 h1
    have : (0 : ℝ) ≤ c.card := Nat.cast_nonneg _
    nlinarith
  have hroot := Psi_nonneg hS h0 h1
  have e : ∑ c ∈ P.parts, (c.card : ℝ) * (info c - 4 * info c) =
      -3 * ∑ c ∈ P.parts, (c.card : ℝ) * info c := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  have e2 : ∑ c ∈ P.parts, (c.card : ℝ) / S.card * info c =
      (∑ c ∈ P.parts, (c.card : ℝ) * info c) / S.card := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => by ring
  rw [e2, mul_div_assoc', div_le_iff₀ hs]
  nlinarith

/-! ### The tail (11) by restarting on the rejected cells -/

lemma split_info_lt {A R : Finset (Cube n)} (hA : A.Nonempty) (hR : R.Nonempty) {u : ℝ}
    (h : Real.exp (-u) * A.card < R.card) : info R < info A + u := by
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hRc : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have := Real.log_lt_log (by positivity) h
  rw [Real.log_mul (Real.exp_pos _).ne' hAc.ne', Real.log_exp] at this
  unfold info
  rw [Real.log_div h2.ne' hRc.ne', Real.log_div h2.ne' hAc.ne']
  linarith

lemma split_ref_aux {A : Finset (Cube n)} (hA : A.Nonempty) {h : ℕ} (hh : 1 ≤ h) :
    ∀ (N : ℕ) (R : Finset (Cube n)), R.card = N → R.Nonempty →
      ∃ P : Finpartition R, (∀ c ∈ P.parts, CleanTo c h (Qpar h)) ∧
        ∀ u : ℝ, 0 ≤ u →
          ∑ c ∈ P.parts.filter (fun c => 4 * (info A + u) < info c), (c.card : ℝ)
            ≤ Real.exp (-u) * A.card := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro R hRN hR
  obtain ⟨PR, hcl, hmean⟩ := mean_partition hR hh
  set good := PR.parts.filter (fun c => info c ≤ 4 * info R) with hgood
  set bad := PR.parts.filter (fun c => ¬ info c ≤ 4 * info R) with hbad
  set R' := bad.sup id with hR'
  have hRc : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  -- some cell is kept (Markov)
  have hgood_ne : good.Nonempty := by
    by_contra hg
    rw [Finset.not_nonempty_iff_eq_empty] at hg
    have hall : ∀ c ∈ PR.parts, 4 * info R < info c := fun c hc => by
      by_contra hle; push_neg at hle
      have : c ∈ good := mem_filter.2 ⟨hc, hle⟩
      rw [hg] at this; exact Finset.notMem_empty _ this
    have hsum1 : ∑ c ∈ PR.parts, (c.card : ℝ) / R.card = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, PR.sum_card_parts]; field_simp
    have hgt : 4 * info R < ∑ c ∈ PR.parts, (c.card : ℝ) / R.card * info c := by
      calc 4 * info R = ∑ c ∈ PR.parts, (c.card : ℝ) / R.card * (4 * info R) := by
            rw [← Finset.sum_mul, hsum1, one_mul]
        _ < _ := Finset.sum_lt_sum_of_nonempty (PR.parts_nonempty hR.ne_empty) fun c hc =>
            mul_lt_mul_of_pos_left (hall c hc)
              (div_pos (by exact_mod_cast (PR.nonempty_of_mem_parts hc).card_pos) hRc)
    have hinfoR := info_nonneg hR
    linarith
  have hgood_sub : good ⊆ PR.parts := filter_subset _ _
  have hbad_sub : bad ⊆ PR.parts := filter_subset _ _
  have hdisjR' : ∀ c ∈ good, Disjoint c R' := by
    intro c hc
    rw [hR', Finset.disjoint_sup_right]
    intro c' hc'
    refine PR.disjoint (hgood_sub hc) (hbad_sub hc') ?_
    rintro rfl
    exact (mem_filter.1 hc').2 (mem_filter.1 hc).2
  have hR'sub : R' ⊆ R := Finset.sup_le fun c hc => PR.le (hbad_sub hc)
  have hR'lt : R'.card < N := by
    rw [← hRN]
    obtain ⟨c0, hc0⟩ := hgood_ne
    obtain ⟨x, hx⟩ := PR.nonempty_of_mem_parts (hgood_sub hc0)
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hR'sub, fun he => ?_⟩)
    have hxR : x ∈ R := PR.le (hgood_sub hc0) hx
    rw [← he] at hxR
    exact Finset.disjoint_left.1 (hdisjR' c0 hc0) hx hxR
  -- partition of the rejected union
  obtain ⟨P', hcl', htail'⟩ : ∃ P' : Finpartition R', (∀ c ∈ P'.parts, CleanTo c h (Qpar h)) ∧
      ∀ u : ℝ, 0 ≤ u →
        ∑ c ∈ P'.parts.filter (fun c => 4 * (info A + u) < info c), (c.card : ℝ)
          ≤ Real.exp (-u) * A.card := by
    by_cases hR'e : R'.Nonempty
    · exact ih _ hR'lt R' rfl hR'e
    · rw [Finset.not_nonempty_iff_eq_empty] at hR'e
      refine ⟨split_mkPart R' ∅ (by simp) (by rw [hR'e]; rfl) (by simp), ?_, ?_⟩
      · intro c hc; exact absurd hc (Finset.notMem_empty c)
      · intro u _
        show ∑ c ∈ (∅ : Finset (Finset (Cube n))).filter _, (c.card : ℝ) ≤ _
        rw [Finset.filter_empty, Finset.sum_empty]; positivity
  -- glue the kept cells with the partition of the rejected union
  have hdisj : ((good ∪ P'.parts : Finset (Finset (Cube n))) : Set (Finset (Cube n))).PairwiseDisjoint
      id := by
    rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    refine ⟨PR.disjoint.subset (by exact_mod_cast hgood_sub), P'.disjoint, fun c hc c' hc' _ => ?_⟩
    exact (hdisjR' c hc).mono_right (P'.le hc')
  have hsup : (good ∪ P'.parts).sup id = R := by
    rw [Finset.sup_union, P'.sup_parts, hR', ← Finset.sup_union, hgood, hbad,
      Finset.filter_union_filter_not_eq, PR.sup_parts]
  have hne : (∅ : Finset (Cube n)) ∉ good ∪ P'.parts := by
    rw [Finset.mem_union, not_or]
    exact ⟨fun h' => split_empty_notMem PR (hgood_sub h'), split_empty_notMem P'⟩
  refine ⟨split_mkPart R (good ∪ P'.parts) hdisj hsup hne, ?_, ?_⟩
  · intro c hc
    change c ∈ good ∪ P'.parts at hc
    rw [mem_union] at hc
    rcases hc with h1 | h2
    · exact hcl c (hgood_sub h1)
    · exact hcl' c h2
  · intro u hu
    change ∑ c ∈ (good ∪ P'.parts).filter (fun c => 4 * (info A + u) < info c), (c.card : ℝ) ≤ _
    by_cases hcase : (R.card : ℝ) ≤ Real.exp (-u) * A.card
    · refine le_trans ?_ hcase
      have htot : ∑ c ∈ good ∪ P'.parts, (c.card : ℝ) = R.card := by
        have := (split_mkPart R (good ∪ P'.parts) hdisj hsup hne).sum_card_parts
        exact_mod_cast this
      rw [← htot]
      exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    · push_neg at hcase
      have hlt := split_info_lt hA hR hcase
      have hempty : good.filter (fun c => 4 * (info A + u) < info c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro c hc
        have := (mem_filter.1 hc).2
        linarith
      rw [Finset.filter_union, hempty, Finset.empty_union]
      exact htail' u hu

theorem refinement_lemma {A : Finset (Cube n)} (hA : A.Nonempty) {h : ℕ} (hh : 1 ≤ h) :
    Nonempty (SideRef A h (Qpar h)) := by
  obtain ⟨P, hcl, htail⟩ := split_ref_aux hA hh A.card A rfl hA
  exact ⟨⟨P, hcl, htail⟩⟩

/-- `deriv_energy` as fixed in the blueprint is false at `a = 0`: then the left side is
`E⟨M, W_j⟩²` and `hlow` says nothing at order `j`. Counterexample: `n = j = 1`, `S` the cube,
`Q = 0`, `M = 1`. -/
theorem deriv_energy_false : ¬ (∀ (n : ℕ) (S : Finset (Cube n)), S.Nonempty → ∀ Q : ℝ, 0 ≤ Q →
    ∀ (j a : ℕ), a ≤ j → ∀ M : Tens n j, (∀ i < j, CleanAt S i Q) →
      ∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = a),
          avgOn S (fun x => mlpoly (mlDeriv (pairCoef S M) T) (sv x) ^ 2)
        ≤ ((j.factorial : ℝ) / (j - a).factorial) * j.choose a * Q ^ (2 * (j - a)) *
          frob M ^ 2) := by
  intro H
  have hS : (univ : Finset (Cube 1)).Nonempty := univ_nonempty
  have key := H 1 univ hS 0 le_rfl 1 0 (Nat.zero_le _) (fun _ => 1) (fun i hi => by
    have : i = 0 := by omega
    subst this; exact split_cleanAt_zero hS 0)
  have hf : univ.filter (fun T : Finset (Fin 1) => T.card = 0) = {∅} := by
    ext T; simp [Finset.card_eq_zero]
  rw [hf, Finset.sum_singleton, split_mlDeriv_empty] at key
  simp only [zero_pow (by norm_num : 2 * (1 - 0) ≠ 0), mul_zero, zero_mul] at key
  set c := cinv (univ : Finset (Cube 1)) {0}
  have hw : ∀ x : Cube 1, mlpoly (pairCoef univ (fun _ : Fin 1 → Fin 1 => (1 : ℝ))) (sv x) =
      c + sv x 0 := by
    intro x
    rw [← wickPair_eq, wickPair, Fintype.sum_unique, if_pos (Function.injective_of_subsingleton _),
      one_mul]
    have himg : univ.image (default : Fin 1 → Fin 1) = {0} := by
      ext i; simp [Fin.fin_one_eq_zero i]
    rw [himg, wick, wickR, ← Finset.insert_empty, Finset.sum_powerset_insert (Finset.notMem_empty _),
      Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton]
    simp [split_cinv_empty hS, c]
  simp_rw [hw] at key
  let x1 : Cube 1 := fun _ => true
  let x0 : Cube 1 := fun _ => false
  have hne : x1 ≠ x0 := by intro h; have := congrFun h 0; simp [x1, x0] at this
  have hsum : (c + sv x1 0) ^ 2 + (c + sv x0 0) ^ 2 ≤ ∑ x : Cube 1, (c + sv x 0) ^ 2 :=
    Finset.add_le_sum (f := fun x : Cube 1 => (c + sv x 0) ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ _) (mem_univ _) hne
  have hv1 : sv x1 0 = 1 := by simp [sv, sgn, x1]
  have hv0 : sv x0 0 = -1 := by simp [sv, sgn, x0]
  rw [hv1, hv0] at hsum
  have hpos : 0 < avgOn (univ : Finset (Cube 1)) (fun x => (c + sv x 0) ^ 2) := by
    unfold avgOn
    have hc : (0 : ℝ) < (univ : Finset (Cube 1)).card := by exact_mod_cast univ_nonempty.card_pos
    exact div_pos (by nlinarith [sq_nonneg c]) hc
  linarith

end Split

end XorFG.Choi

#print axioms XorFG.Choi.predict_identity
#print axioms XorFG.Choi.wickR_eq_mlpoly
#print axioms XorFG.Choi.mlDeriv_wickCoef
#print axioms XorFG.Choi.mlDeriv_wickCoef_of_not
#print axioms XorFG.Choi.wickPair_eq
#print axioms XorFG.Choi.deriv_energy_pos
#print axioms XorFG.Choi.deriv_energy_false
#print axioms XorFG.Choi.geom_small
#print axioms XorFG.Choi.threshold_exists_centered
#print axioms XorFG.Choi.threshold_exists_false
#print axioms XorFG.Choi.split_step
#print axioms XorFG.Choi.mean_partition
#print axioms XorFG.Choi.refinement_lemma
