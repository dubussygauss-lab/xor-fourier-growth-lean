import XorFG.Prob
import XorFG.Potential
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 3 hypercube estimates (Correia, "Fourier growth of XOR fibers")

Bonami inequality eq (hyper) (`bonami`, `bonami_norm`), the `1/2`-net (`exists_net`),
Lemma 3.1 (i) eq (proj) (`proj_bound`, `mean_D_bound`), Lemma 3.1 (ii) eq (slice)
(`slice_entropy`, `slice_bound`), Lemma 3.2 eq (phi-bound) and eq (F-pot) (`phi_bound`,
`F_bound`), root cleanliness (`root_linear_clean`, `root_clean_var`) and the parameters of
eq (params) (`proj_bound_params`, `potential_bounds_params`, `root_clean_params`).
See `NOTES_Hypercube.md`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped RealInnerProductSpace

namespace XorFG.Hypercube

open XorFG.Prob

/-! ## Part A. The cube, characters, and the Bonami inequality (eq:hyper) -/

/-- The cube `{-1,1}^n`, coordinates as booleans. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sgn_true : sgn true = 1 := rfl
@[simp] lemma sgn_false : sgn false = -1 := rfl
lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]
lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]
lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]

lemma card_cube (n : ℕ) : (Fintype.card (Cube n) : ℝ) = 2 ^ n := by
  simp [Fintype.card_bool]

/-- Uniform probability on the cube. -/
def unif (n : ℕ) : FinProb (Cube n) where
  μ := fun _ => 1 / 2 ^ n
  pos := fun _ => by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube]
    field_simp

/-- Uniform average over the cube. -/
def avg {n : ℕ} (f : Cube n → ℝ) : ℝ := E (unif n) f

lemma avg_eq {n : ℕ} (f : Cube n → ℝ) : avg f = (∑ x, f x) / 2 ^ n := by
  rw [avg, E_real, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [unif]; ring

lemma avg_mono {n : ℕ} {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  E_mono _ h

lemma avg_nonneg {n : ℕ} {f : Cube n → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  E_nonneg _ h

/-- The character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ := ∏ i ∈ S, sgn (x i)

lemma chi_eq_prod_univ {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    chi S x = ∏ i, if i ∈ S then sgn (x i) else 1 := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, chi]

lemma abs_chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : |chi S x| = 1 := by
  rw [chi, Finset.abs_prod]; simp [abs_sgn]

lemma chi_sq {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : chi S x ^ 2 = 1 := by
  rw [← sq_abs, abs_chi]; norm_num

lemma chi_insert {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (x : Cube n) :
    chi (insert i S) x = sgn (x i) * chi S x := by
  rw [chi, Finset.prod_insert hi, chi]

/-- Sum over the cube of a product of coordinate functions. -/
lemma sum_prod_cube {n : ℕ} (g : Fin n → Bool → ℝ) :
    ∑ x : Cube n, ∏ i, g i (x i) = ∏ i, (g i true + g i false) := by
  have := (Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) g).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  exact Finset.prod_congr rfl fun i _ => by rw [Fintype.sum_bool]

/-- Orthonormality of characters. -/
lemma avg_chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) :
    avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  rw [avg_eq]
  have h : ∀ x : Cube n, chi S x * chi T x =
      ∏ i, ((if i ∈ S then sgn (x i) else 1) * (if i ∈ T then sgn (x i) else 1)) := by
    intro x
    rw [chi_eq_prod_univ, chi_eq_prod_univ, ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [sum_prod_cube (fun i b => (if i ∈ S then sgn b else 1) * (if i ∈ T then sgn b else 1))]
  split_ifs with hST
  · subst hST
    have : ∀ i : Fin n, ((if i ∈ S then sgn true else 1) * (if i ∈ S then sgn true else 1) +
        (if i ∈ S then sgn false else 1) * (if i ∈ S then sgn false else 1)) = 2 := by
      intro i; split_ifs <;> norm_num
    simp_rw [this]
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra hc
      push Not at hc
      exact hST (Finset.ext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp_all

lemma avg_chi {n : ℕ} (S : Finset (Fin n)) : avg (chi S) = if S = ∅ then 1 else 0 := by
  have e : chi S = fun x => chi S x * chi ∅ x := by funext x; simp [chi]
  rw [e, avg_chi_mul_chi]

lemma avg_const {n : ℕ} (c : ℝ) : avg (fun _ : Cube n => c) = c := E_const _ c

lemma avg_add {n : ℕ} (f g : Cube n → ℝ) : avg (fun x => f x + g x) = avg f + avg g :=
  E_add _ f g

lemma avg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cube n → ℝ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := E_sum _ s f

lemma avg_mul_left {n : ℕ} (c : ℝ) (f : Cube n → ℝ) : avg (fun x => c * f x) = c * avg f :=
  E_mul_left _ c f

/-- Parseval for a combination of distinct characters. -/
lemma avg_sq_sum_chi {n : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℝ) (Sα : ι → Finset (Fin n))
    (hinj : Set.InjOn Sα s) :
    avg (fun x => (∑ a ∈ s, w a * chi (Sα a) x) ^ 2) = ∑ a ∈ s, w a ^ 2 := by
  have h : ∀ x, (∑ a ∈ s, w a * chi (Sα a) x) ^ 2 =
      ∑ a ∈ s, ∑ b ∈ s, (w a * w b) * (chi (Sα a) x * chi (Sα b) x) := by
    intro x; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [h]
  rw [avg_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [avg_sum]
  simp_rw [avg_mul_left, avg_chi_mul_chi]
  rw [Finset.sum_eq_single a]
  · simp [sq]
  · intro b hb hba
    rw [ite_eq_right_iff.mpr (fun h => absurd h ?_)]
    · ring
    intro h; exact hba (hinj hb ha h.symm)
  · intro h; exact absurd ha h

/-! ### The one-coordinate decomposition -/

lemma sum_cube_succ {n : ℕ} (g : Cube (n + 1) → ℝ) :
    ∑ x, g x = ∑ x : Cube n, (g (Fin.cons true x) + g (Fin.cons false x)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  rfl

lemma avg_succ {n : ℕ} (g : Cube (n + 1) → ℝ) :
    avg g = avg (fun x : Cube n => (g (Fin.cons true x) + g (Fin.cons false x)) / 2) := by
  rw [avg_eq, avg_eq, sum_cube_succ, ← Finset.sum_div, div_div, pow_succ, mul_comm (2 ^ n)]

/-- Even part in the first coordinate. -/
def half0 {n : ℕ} (f : Cube (n + 1) → ℝ) : Cube n → ℝ :=
  fun x => (f (Fin.cons true x) + f (Fin.cons false x)) / 2

/-- Odd part in the first coordinate. -/
def half1 {n : ℕ} (f : Cube (n + 1) → ℝ) : Cube n → ℝ :=
  fun x => (f (Fin.cons true x) - f (Fin.cons false x)) / 2

lemma cons_true_eq {n : ℕ} (f : Cube (n + 1) → ℝ) (x : Cube n) :
    f (Fin.cons true x) = half0 f x + half1 f x := by unfold half0 half1; ring

lemma cons_false_eq {n : ℕ} (f : Cube (n + 1) → ℝ) (x : Cube n) :
    f (Fin.cons false x) = half0 f x - half1 f x := by unfold half0 half1; ring

/-- The noise-weighted energy `N_λ(f) = Σ_S λ^{|S|} \hat f(S)^2`, defined by recursion on the
first coordinate (no Fourier coefficients needed). -/
def wN (lam : ℝ) : (n : ℕ) → (Cube n → ℝ) → ℝ
  | 0, f => f default ^ 2
  | n + 1, f => wN lam n (half0 f) + lam * wN lam n (half1 f)

lemma wN_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : ∀ (n : ℕ) (f : Cube n → ℝ), 0 ≤ wN lam n f
  | 0, f => by simp only [wN]; positivity
  | n + 1, f => by
    simp only [wN]
    have := wN_nonneg hlam n (half0 f)
    have := wN_nonneg hlam n (half1 f)
    positivity

lemma avg_zero_dim (f : Cube 0 → ℝ) : avg f = f default := by
  rw [avg_eq, Fintype.sum_unique]; simp only [pow_zero, div_one]
  exact congrArg f (Subsingleton.elim _ _)

/-- Parseval: `N_1(f) = E[f²]`. -/
lemma wN_one : ∀ (n : ℕ) (f : Cube n → ℝ), wN 1 n f = avg (fun x => f x ^ 2)
  | 0, f => by rw [avg_zero_dim]; rfl
  | n + 1, f => by
    rw [wN, wN_one n, wN_one n, one_mul, ← avg_add, avg_succ]
    congr 1; funext x
    rw [cons_true_eq f, cons_false_eq f]; ring

lemma wN_zero_fun (lam : ℝ) : ∀ (n : ℕ), wN lam n (fun _ => 0) = 0
  | 0 => by simp [wN]
  | n + 1 => by
    have h0 : half0 (fun _ : Cube (n+1) => (0:ℝ)) = fun _ => 0 := by funext x; simp [half0]
    have h1 : half1 (fun _ : Cube (n+1) => (0:ℝ)) = fun _ => 0 := by funext x; simp [half1]
    rw [wN, h0, h1, wN_zero_fun lam n]; ring

/-! ### Two-point inequality -/

lemma sum_range_even (g : ℕ → ℝ) (hg : ∀ i, g (2 * i + 1) = 0) :
    ∀ m : ℕ, ∑ k ∈ range (2 * m + 1), g k = ∑ i ∈ range (m + 1), g (2 * i)
  | 0 => by simp
  | m + 1 => by
    have : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by ring
    rw [this, sum_range_succ, sum_range_succ, sum_range_even g hg m, hg m, add_zero,
      sum_range_succ (fun i => g (2 * i)) (m + 1)]
    congr 2

/-- Binomial ratio inequality `C(2m,2i) ≤ C(m,i) (2m-1)^i`. -/
lemma choose_ratio {m : ℕ} (hm : 1 ≤ m) :
    ∀ i : ℕ, ((2 * m).choose (2 * i) : ℝ) ≤ (m.choose i : ℝ) * (2 * (m : ℝ) - 1) ^ i
  | 0 => by simp
  | i + 1 => by
    have hlam : (1 : ℝ) ≤ 2 * (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    by_cases hi : m < i + 1
    · have h1 : (2 * m).choose (2 * (i + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h1, Nat.cast_zero]
      positivity
    · push Not at hi
      have IH := choose_ratio hm i
      -- Pascal-type identities
      have e1 := Nat.choose_succ_right_eq (2 * m) (2 * i + 1)
      have e2 := Nat.choose_succ_right_eq (2 * m) (2 * i)
      have e3 := Nat.choose_succ_right_eq m i
      have hsub1 : ((2 * m - (2 * i + 1) : ℕ) : ℝ) = 2 * (m : ℝ) - 2 * i - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hsub2 : ((2 * m - 2 * i : ℕ) : ℝ) = 2 * (m : ℝ) - 2 * i := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hsub3 : ((m - i : ℕ) : ℝ) = (m : ℝ) - i := by
        rw [Nat.cast_sub (by omega)]
      have E1 : ((2 * m).choose (2 * i + 1 + 1) : ℝ) * (2 * i + 1 + 1) =
          ((2 * m).choose (2 * i + 1) : ℝ) * (2 * m - 2 * i - 1) := by
        rw [← hsub1]; exact_mod_cast e1
      have E2 : ((2 * m).choose (2 * i + 1) : ℝ) * (2 * i + 1) =
          ((2 * m).choose (2 * i) : ℝ) * (2 * m - 2 * i) := by
        rw [← hsub2]; exact_mod_cast e2
      have E3 : (m.choose (i + 1) : ℝ) * (i + 1) = (m.choose i : ℝ) * (m - i) := by
        rw [← hsub3]; exact_mod_cast e3
      have hidx : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
      rw [hidx]
      set a := ((2 * m).choose (2 * i) : ℝ)
      set a1 := ((2 * m).choose (2 * i + 1) : ℝ)
      set a2 := ((2 * m).choose (2 * i + 1 + 1) : ℝ)
      set β := (m.choose i : ℝ)
      set β1 := (m.choose (i + 1) : ℝ)
      set lam := 2 * (m : ℝ) - 1
      have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
      have hpos : (0 : ℝ) < (2 * i + 1 + 1) * (2 * i + 1) := by positivity
      have hlp : 0 ≤ lam ^ i := by positivity
      have hβ1 : 0 ≤ β1 := by positivity
      have key : a2 * ((2 * i + 1 + 1) * (2 * i + 1)) ≤
          (β1 * lam ^ (i + 1)) * ((2 * i + 1 + 1) * (2 * i + 1)) := by
        have s1 : a2 * ((2 * i + 1 + 1) * (2 * i + 1)) =
            a * (2 * m - 2 * i) * (2 * m - 2 * i - 1) := by
          calc a2 * ((2 * i + 1 + 1) * (2 * i + 1))
              = (a2 * (2 * i + 1 + 1)) * (2 * i + 1) := by ring
            _ = (a1 * (2 * i + 1)) * (2 * m - 2 * i - 1) := by rw [E1]; ring
            _ = a * (2 * m - 2 * i) * (2 * m - 2 * i - 1) := by rw [E2]
        have hA : 0 ≤ (2 * (m : ℝ) - 2 * i) * (2 * m - 2 * i - 1) := by
          apply mul_nonneg <;> linarith
        have s2 : a * (2 * m - 2 * i) * (2 * m - 2 * i - 1) ≤
            β * lam ^ i * ((2 * m - 2 * i) * (2 * m - 2 * i - 1)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right IH hA
        have s3 : β * lam ^ i * ((2 * m - 2 * i) * (2 * m - 2 * i - 1)) =
            (β1 * (i + 1)) * (2 * lam ^ i * (2 * m - 2 * i - 1)) := by
          rw [E3]; ring
        have s4 : (2 * (m : ℝ) - 2 * i - 1) ≤ lam * (2 * i + 1) := by
          have : (0 : ℝ) ≤ i := by positivity
          simp only [lam]; nlinarith
        have s5 : (β1 * (i + 1)) * (2 * lam ^ i * (2 * m - 2 * i - 1)) ≤
            (β1 * (i + 1)) * (2 * lam ^ i * (lam * (2 * i + 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left s4 (by positivity)
        calc a2 * ((2 * i + 1 + 1) * (2 * i + 1)) ≤
              (β1 * (i + 1)) * (2 * lam ^ i * (lam * (2 * i + 1))) := by
              rw [s1]; exact s2.trans (s3 ▸ s5)
          _ = (β1 * lam ^ (i + 1)) * ((2 * i + 1 + 1) * (2 * i + 1)) := by ring
      exact le_of_mul_le_mul_right key hpos

/-- Two-point inequality `E_ε (c + ε e)^{2m} ≤ (c² + (2m-1) e²)^m`. -/
lemma two_point {m : ℕ} (hm : 1 ≤ m) (c e : ℝ) :
    ((c + e) ^ (2 * m) + (c - e) ^ (2 * m)) / 2 ≤ (c ^ 2 + (2 * (m : ℝ) - 1) * e ^ 2) ^ m := by
  set lam := 2 * (m : ℝ) - 1
  have hA : (c + e) ^ (2 * m) + (c - e) ^ (2 * m) =
      ∑ k ∈ range (2 * m + 1), (e ^ k * c ^ (2 * m - k) * ((2 * m).choose k) * (1 + (-1) ^ k)) := by
    rw [add_comm c e, add_pow, sub_eq_neg_add, add_pow, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow]; ring
  have hB : (c ^ 2 + lam * e ^ 2) ^ m =
      ∑ i ∈ range (m + 1), ((lam * e ^ 2) ^ i * (c ^ 2) ^ (m - i) * (m.choose i)) := by
    rw [add_comm, add_pow]
  rw [hA, hB, sum_range_even _ (fun i => by rw [Odd.neg_one_pow ⟨i, rfl⟩]; ring), Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (-1 : ℝ) ^ (2 * i) = 1 := by rw [pow_mul]; simp
  rw [hpow]
  have hc : c ^ (2 * m - 2 * i) = (c ^ 2) ^ (m - i) := by
    rw [← pow_mul]; congr 1; omega
  have he : e ^ (2 * i) = (e ^ 2) ^ i := by rw [pow_mul]
  rw [hc, he]
  have hnn : 0 ≤ (e ^ 2) ^ i * (c ^ 2) ^ (m - i) := by positivity
  have := choose_ratio hm i
  calc (e ^ 2) ^ i * (c ^ 2) ^ (m - i) * ((2 * m).choose (2 * i) : ℝ) * (1 + 1) / 2
      = ((e ^ 2) ^ i * (c ^ 2) ^ (m - i)) * ((2 * m).choose (2 * i) : ℝ) := by ring
    _ ≤ ((e ^ 2) ^ i * (c ^ 2) ^ (m - i)) * ((m.choose i : ℝ) * lam ^ i) :=
        mul_le_mul_of_nonneg_left this hnn
    _ = (lam * e ^ 2) ^ i * (c ^ 2) ^ (m - i) * (m.choose i) := by rw [mul_pow]; ring

/-! ### Minkowski in `L_m` and the inductive Bonami step -/

lemma minkowski_pow {n m : ℕ} (hm : 1 ≤ m) {u v : Cube n → ℝ} (hu : ∀ x, 0 ≤ u x)
    (hv : ∀ x, 0 ≤ v x) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h1 : avg (fun x => u x ^ m) ≤ U ^ m) (h2 : avg (fun x => v x ^ m) ≤ V ^ m) :
    avg (fun x => (u x + v x) ^ m) ≤ (U + V) ^ m := by
  have hm0 : m ≠ 0 := by omega
  have k1 : mom (unif n) m u ≤ U := by
    rw [mom_le_iff _ hm0 _ hU]
    have e : (fun ω => |u ω| ^ m) = fun x => u x ^ m := by funext x; rw [abs_of_nonneg (hu x)]
    rw [e]; exact h1
  have k2 : mom (unif n) m v ≤ V := by
    rw [mom_le_iff _ hm0 _ hV]
    have e : (fun ω => |v ω| ^ m) = fun x => v x ^ m := by funext x; rw [abs_of_nonneg (hv x)]
    rw [e]; exact h2
  have k3 := (mom_add_le (unif n) hm u v).trans (add_le_add k1 k2)
  rw [mom_le_iff _ hm0 _ (add_nonneg hU hV)] at k3
  have e : (fun ω => |u ω + v ω| ^ m) = fun x => (u x + v x) ^ m := by
    funext x; rw [abs_of_nonneg (add_nonneg (hu x) (hv x))]
  rw [e] at k3; exact k3

/-- General Bonami: `E[f^{2m}] ≤ N_{2m-1}(f)^m` for every function on the cube. -/
theorem bonami_wN {m : ℕ} (hm : 1 ≤ m) :
    ∀ (n : ℕ) (f : Cube n → ℝ), avg (fun x => f x ^ (2 * m)) ≤ (wN (2 * (m : ℝ) - 1) n f) ^ m
  | 0, f => by
    rw [avg_zero_dim]; simp only [wN]; rw [pow_mul]
  | n + 1, f => by
    set lam := 2 * (m : ℝ) - 1
    have hlam : 0 ≤ lam := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      simp only [lam]; linarith
    rw [avg_succ]
    have step1 : avg (fun x : Cube n => (f (Fin.cons true x) ^ (2 * m) +
        f (Fin.cons false x) ^ (2 * m)) / 2) ≤
        avg (fun x => ((half0 f x) ^ 2 + lam * (half1 f x) ^ 2) ^ m) := by
      apply avg_mono; intro x
      rw [cons_true_eq f, cons_false_eq f]
      exact two_point hm _ _
    refine step1.trans ?_
    simp only [wN]
    apply minkowski_pow hm (fun x => by positivity) (fun x => by positivity)
      (wN_nonneg hlam n _) (mul_nonneg hlam (wN_nonneg hlam n _))
    · have := bonami_wN hm n (half0 f)
      simpa [← pow_mul] using this
    · have := bonami_wN hm n (half1 f)
      have e : (fun x => (lam * half1 f x ^ 2) ^ m) =
          fun x => lam ^ m * half1 f x ^ (2 * m) := by
        funext x; rw [mul_pow, ← pow_mul]
      rw [e, avg_mul_left, mul_pow]
      exact mul_le_mul_of_nonneg_left this (pow_nonneg hlam m)

/-! ### Homogeneous polynomials -/

/-- Homogeneous degree-`j` multilinear polynomials: the span of `χ_S` with `|S| = j`. -/
def Homog (n j : ℕ) : Submodule ℝ (Cube n → ℝ) :=
  Submodule.span ℝ {g | ∃ S : Finset (Fin n), S.card = j ∧ g = chi S}

lemma chi_mem_homog {n : ℕ} (S : Finset (Fin n)) : chi S ∈ Homog n S.card :=
  Submodule.subset_span ⟨S, rfl, rfl⟩

/-- A linear combination of characters of size `j` is homogeneous of degree `j`. -/
lemma sum_chi_mem_homog {n j : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (Sα : ι → Finset (Fin n)) (hS : ∀ a ∈ s, (Sα a).card = j) :
    (fun x => ∑ a ∈ s, w a * chi (Sα a) x) ∈ Homog n j := by
  have : (fun x => ∑ a ∈ s, w a * chi (Sα a) x) = ∑ a ∈ s, w a • chi (Sα a) := by
    funext x; simp [Finset.sum_apply]
  rw [this]
  refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
  rw [← hS a ha]; exact chi_mem_homog _

/-- `tl S = {i : succ i ∈ S}`. -/
def tl {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) := univ.filter (fun i => i.succ ∈ S)

lemma chi_cons {n : ℕ} (S : Finset (Fin (n + 1))) (b : Bool) (x : Cube n) :
    chi S (Fin.cons b x) = (if (0 : Fin (n + 1)) ∈ S then sgn b else 1) * chi (tl S) x := by
  rw [chi_eq_prod_univ, Fin.prod_univ_succ, chi_eq_prod_univ]
  simp [tl]

lemma card_tl {n : ℕ} (S : Finset (Fin (n + 1))) :
    S.card = (tl S).card + if (0 : Fin (n + 1)) ∈ S then 1 else 0 := by
  have h1 : ∀ {m : ℕ} (T : Finset (Fin m)), T.card = ∑ i, if i ∈ T then 1 else 0 := by
    intro m T
    rw [Finset.sum_boole]; simp
  rw [h1 S, h1 (tl S), Fin.sum_univ_succ, add_comm]
  simp [tl]

/-- `half0` and `half1` as linear maps. -/
def half0L (n : ℕ) : (Cube (n + 1) → ℝ) →ₗ[ℝ] (Cube n → ℝ) where
  toFun := half0
  map_add' f g := by funext x; simp [half0]; ring
  map_smul' c f := by funext x; simp [half0]; ring

def half1L (n : ℕ) : (Cube (n + 1) → ℝ) →ₗ[ℝ] (Cube n → ℝ) where
  toFun := half1
  map_add' f g := by funext x; simp [half1]; ring
  map_smul' c f := by funext x; simp [half1]; ring

lemma half0_chi {n : ℕ} (S : Finset (Fin (n + 1))) :
    half0 (chi S) = if (0 : Fin (n + 1)) ∈ S then 0 else chi (tl S) := by
  funext x
  simp only [half0, chi_cons]
  split_ifs <;> simp

lemma half1_chi {n : ℕ} (S : Finset (Fin (n + 1))) :
    half1 (chi S) = if (0 : Fin (n + 1)) ∈ S then chi (tl S) else 0 := by
  funext x
  simp only [half1, chi_cons]
  split_ifs <;> simp

lemma half0_mem_homog {n j : ℕ} {f : Cube (n + 1) → ℝ} (hf : f ∈ Homog (n + 1) j) :
    half0 f ∈ Homog n j := by
  have : Homog (n + 1) j ≤ (Homog n j).comap (half0L n) := by
    rw [Homog, Submodule.span_le]
    rintro g ⟨S, hS, rfl⟩
    show half0 (chi S) ∈ Homog n j
    rw [half0_chi]
    split_ifs with h0
    · exact Submodule.zero_mem _
    · have := card_tl S
      rw [ite_eq_right h0, add_zero] at this
      rw [← hS, this]; exact chi_mem_homog _
  exact this hf

lemma half1_mem_homog {n j : ℕ} {f : Cube (n + 1) → ℝ} (hf : f ∈ Homog (n + 1) j) :
    half1 f ∈ Homog n (j - 1) := by
  have : Homog (n + 1) j ≤ (Homog n (j - 1)).comap (half1L n) := by
    rw [Homog, Submodule.span_le]
    rintro g ⟨S, hS, rfl⟩
    show half1 (chi S) ∈ Homog n (j - 1)
    rw [half1_chi]
    split_ifs with h0
    · have := card_tl S
      rw [ite_eq_left h0] at this
      have : (tl S).card = j - 1 := by omega
      rw [← this]; exact chi_mem_homog _
    · exact Submodule.zero_mem _
  exact this hf

lemma half1_eq_zero_of_homog_zero {n : ℕ} {f : Cube (n + 1) → ℝ} (hf : f ∈ Homog (n + 1) 0) :
    half1 f = 0 := by
  have : Homog (n + 1) 0 ≤ LinearMap.ker (half1L n) := by
    rw [Homog, Submodule.span_le]
    rintro g ⟨S, hS, rfl⟩
    show half1 (chi S) = 0
    rw [half1_chi, ite_eq_right]
    have := card_tl S
    intro h0; rw [ite_eq_left h0] at this; omega
  exact this hf

/-- For homogeneous `f` of degree `j`, `N_λ(f) = λ^j E[f²]`. -/
theorem wN_homog (lam : ℝ) :
    ∀ (n j : ℕ) (f : Cube n → ℝ), f ∈ Homog n j → wN lam n f = lam ^ j * avg (fun x => f x ^ 2)
  | 0, j, f, hf => by
    rw [← wN_one]
    rcases j with _ | j
    · simp [wN]
    · -- in dimension 0 there is no set of size `j+1`, so `f = 0`
      have : Homog 0 (j + 1) = ⊥ := by
        rw [Homog, Submodule.span_eq_bot]
        rintro g ⟨S, hS, rfl⟩
        exfalso
        have := S.card_le_univ; rw [Fintype.card_fin] at this; omega
      rw [this, Submodule.mem_bot] at hf
      subst hf
      have h0 : (0 : Cube 0 → ℝ) = fun _ => 0 := rfl
      rw [h0, wN_zero_fun, wN_zero_fun]; ring
  | n + 1, j, f, hf => by
    rw [wN, avg_succ]
    have e : (fun x : Cube n => (f (Fin.cons true x) ^ 2 + f (Fin.cons false x) ^ 2) / 2) =
        fun x => half0 f x ^ 2 + half1 f x ^ 2 := by
      funext x; rw [cons_true_eq f, cons_false_eq f]; ring
    simp only [e]
    rw [avg_add, wN_homog lam n j _ (half0_mem_homog hf)]
    rcases j with _ | j
    · have h1 := half1_eq_zero_of_homog_zero hf
      have h1' : half1 f = fun _ => 0 := h1
      rw [h1']; simp [wN_zero_fun, avg_const]
    · rw [wN_homog lam n j _ (half1_mem_homog hf)]
      ring

/-- **eq (hyper)**, power form: `E[f^{2m}] ≤ ((2m-1)^j E[f²])^m` for homogeneous degree-`j` `f`. -/
theorem bonami {n j m : ℕ} (hm : 1 ≤ m) {f : Cube n → ℝ} (hf : f ∈ Homog n j) :
    avg (fun x => f x ^ (2 * m)) ≤ ((2 * (m : ℝ) - 1) ^ j * avg (fun x => f x ^ 2)) ^ m := by
  rw [← wN_homog _ n j f hf]
  exact bonami_wN hm n f

/-- **eq (hyper)**, norm form: `‖f‖_{2m}² ≤ (2m-1)^j E[f²]`. -/
theorem bonami_norm {n j m : ℕ} (hm : 1 ≤ m) {f : Cube n → ℝ} (hf : f ∈ Homog n j) :
    mom (unif n) (2 * m) f ^ 2 ≤ (2 * (m : ℝ) - 1) ^ j * avg (fun x => f x ^ 2) := by
  have hlam : 0 ≤ 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hc : 0 ≤ (2 * (m : ℝ) - 1) ^ j * avg (fun x => f x ^ 2) :=
    mul_nonneg (pow_nonneg hlam j) (avg_nonneg fun x => sq_nonneg _)
  have h2m : 2 * m ≠ 0 := by omega
  have key : mom (unif n) (2 * m) f ≤ Real.sqrt ((2 * (m : ℝ) - 1) ^ j * avg (fun x => f x ^ 2)) := by
    rw [mom_le_iff _ h2m _ (Real.sqrt_nonneg _), pow_mul, Real.sq_sqrt hc]
    have e : (fun ω => |f ω| ^ (2 * m)) = fun x => f x ^ (2 * m) := by
      funext x; rw [pow_mul, sq_abs, ← pow_mul]
    rw [e]; exact bonami hm hf
  calc mom (unif n) (2 * m) f ^ 2 ≤ Real.sqrt ((2 * (m : ℝ) - 1) ^ j * avg (fun x => f x ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (mom_nonneg _ _ _) key 2
    _ = _ := Real.sq_sqrt hc

/-! ## Part B. Conditioning on an atom -/

/-- Uniform average over a finite set (an atom, a slice or an event). -/
def avgOn {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ S, f x) / S.card

/-- Information of an atom: `J_A = -ln(|S|/2^n)`. -/
def info {n : ℕ} (S : Finset (Cube n)) : ℝ := Real.log (2 ^ n / S.card)

lemma avgOn_mono {α : Type*} (S : Finset α) {f g : α → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    avgOn S f ≤ avgOn S g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

lemma avgOn_nonneg {α : Type*} (S : Finset α) {f : α → ℝ} (h : ∀ x ∈ S, 0 ≤ f x) :
    0 ≤ avgOn S f :=
  div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

lemma avgOn_sum {α ι : Type*} (S : Finset α) (s : Finset ι) (f : ι → α → ℝ) :
    avgOn S (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avgOn S (f i) := by
  simp only [avgOn]; rw [Finset.sum_comm, Finset.sum_div]

lemma avgOn_mul_left {α : Type*} (S : Finset α) (c : ℝ) (f : α → ℝ) :
    avgOn S (fun x => c * f x) = c * avgOn S f := by
  simp only [avgOn]; rw [← Finset.mul_sum]; ring

lemma avgOn_const {α : Type*} {S : Finset α} (hS : S.Nonempty) (c : ℝ) :
    avgOn S (fun _ => c) = c := by
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simp only [avgOn, Finset.sum_const, nsmul_eq_mul]; field_simp

lemma exp_info {n : ℕ} {S : Finset (Cube n)} (hS : S.Nonempty) :
    Real.exp (info S) = 2 ^ n / S.card := by
  rw [info, Real.exp_log]; have := hS.card_pos; positivity

/-- Conditioning on an atom multiplies a nonnegative expectation by at most `e^{J_A}`. -/
lemma avgOn_le_exp_info {n : ℕ} {S : Finset (Cube n)} (hS : S.Nonempty) {f : Cube n → ℝ}
    (hf : ∀ x, 0 ≤ f x) : avgOn S f ≤ Real.exp (info S) * avg f := by
  rw [exp_info hS, avg_eq, avgOn]
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hsub : ∑ x ∈ S, f x ≤ ∑ x, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hf x)
  calc (∑ x ∈ S, f x) / S.card ≤ (∑ x, f x) / S.card := div_le_div_of_nonneg_right hsub hc.le
    _ = 2 ^ n / S.card * ((∑ x, f x) / 2 ^ n) := by field_simp

/-- Power-mean (Jensen) inequality for an average. -/
lemma avgOn_pow_le {α : Type*} {S : Finset α} (hS : S.Nonempty) {z : α → ℝ}
    (hz : ∀ x ∈ S, 0 ≤ z x) (m : ℕ) : (avgOn S z) ^ m ≤ avgOn S (fun x => z x ^ m) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have := Real.pow_arith_mean_le_arith_mean_pow S (fun _ => 1 / (S.card : ℝ)) z
    (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) hz m
  simp only [avgOn]
  convert this using 1
  · rw [Finset.sum_div]; congr 1; exact Finset.sum_congr rfl fun x _ => by ring
  · rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring

lemma abs_avgOn_le {α : Type*} (S : Finset α) (f : α → ℝ) :
    |avgOn S f| ≤ avgOn S (fun x => |f x|) := by
  simp only [avgOn]
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma avgOn_sq_le {α : Type*} {S : Finset α} (hS : S.Nonempty) (f : α → ℝ) (m : ℕ) :
    (avgOn S f) ^ (2 * m) ≤ avgOn S (fun x => f x ^ (2 * m)) := by
  have h1 : (avgOn S f) ^ (2 * m) ≤ (avgOn S (fun x => |f x|)) ^ (2 * m) := by
    rw [← (even_two_mul m).pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_avgOn_le S f) _
  refine h1.trans ((avgOn_pow_le hS (fun x _ => abs_nonneg (f x)) (2 * m)).trans ?_)
  apply le_of_eq; congr 1; funext x; rw [(even_two_mul m).pow_abs]

/-- Mean of a homogeneous polynomial on an event of mass `≥ 2^{-m}`:
`(E[g | E])² ≤ 2 (2m-1)^j E[g²]`. -/
theorem mean_event_sq {n j m : ℕ} (hm : 1 ≤ m) {g : Cube n → ℝ} (hg : g ∈ Homog n j)
    {Ev : Finset (Cube n)} (hEv : Ev.Nonempty) (hmass : (2 : ℝ) ^ n ≤ 2 ^ m * Ev.card) :
    (avgOn Ev g) ^ 2 ≤ 2 * (2 * (m : ℝ) - 1) ^ j * avg (fun x => g x ^ 2) := by
  have hlam : 0 ≤ 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hc : (0 : ℝ) < Ev.card := by exact_mod_cast hEv.card_pos
  have hJ : Real.exp (info Ev) ≤ 2 ^ m := by
    rw [exp_info hEv, div_le_iff₀ hc]; linarith
  have h1 := avgOn_sq_le hEv g m
  have h2 := avgOn_le_exp_info hEv (f := fun x => g x ^ (2 * m)) (fun x => (even_two_mul m).pow_nonneg _)
  have h3 := bonami hm hg
  have hA : 0 ≤ avg (fun x => g x ^ (2 * m)) := avg_nonneg fun x => (even_two_mul m).pow_nonneg _
  have key : ((avgOn Ev g) ^ 2) ^ m ≤ (2 * (2 * (m : ℝ) - 1) ^ j * avg (fun x => g x ^ 2)) ^ m := by
    rw [← pow_mul]
    calc (avgOn Ev g) ^ (2 * m) ≤ Real.exp (info Ev) * avg (fun x => g x ^ (2 * m)) := h1.trans h2
      _ ≤ 2 ^ m * ((2 * (m : ℝ) - 1) ^ j * avg (fun x => g x ^ 2)) ^ m :=
          mul_le_mul hJ h3 hA (by positivity)
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by omega)
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hlam j)) (avg_nonneg fun x => sq_nonneg _)) key

/-! ## Part C. A `1/2`-net of the unit sphere of size `≤ 5^r` (volume/packing argument) -/

section Net

open MeasureTheory Metric

/-- Packing bound: a set of unit vectors with pairwise distances `> 1/2` in `ℝ^r` has at most
`5^r` elements (disjoint radius-`1/4` balls inside the radius-`5/4` ball). -/
lemma card_le_of_separated {r : ℕ} (T : Finset (EuclideanSpace ℝ (Fin r)))
    (hunit : ∀ θ ∈ T, ‖θ‖ = 1) (hsep : ∀ θ ∈ T, ∀ θ' ∈ T, θ ≠ θ' → 1 / 2 < dist θ θ') :
    T.card ≤ 5 ^ r := by
  set μ : Measure (EuclideanSpace ℝ (Fin r)) := volume
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := finrank_euclideanSpace_fin
  have hdisj : (T : Set (EuclideanSpace ℝ (Fin r))).PairwiseDisjoint (fun θ => ball θ (1 / 4)) := by
    intro θ hθ θ' hθ' hne
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    have h1 := mem_ball.mp hz
    have h2 := mem_ball.mp hz'
    have := hsep θ hθ θ' hθ' hne
    have := dist_triangle_left θ θ' z
    linarith
  have hsub : (⋃ θ ∈ T, ball θ (1 / 4)) ⊆ ball (0 : EuclideanSpace ℝ (Fin r)) (5 / 4) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨θ, hθ, hz⟩ := hz
    rw [mem_ball, dist_zero_right]
    have h1 := mem_ball.mp hz
    have : ‖z‖ ≤ ‖z - θ‖ + ‖θ‖ := by
      have := norm_add_le (z - θ) θ; simpa using this
    rw [← dist_eq_norm, hunit θ hθ] at this
    linarith
  have hmeas := measure_biUnion_finset (μ := μ) hdisj (fun θ _ => measurableSet_ball)
  have hle := measure_mono (μ := μ) hsub
  rw [hmeas] at hle
  simp only [Measure.addHaar_ball_of_pos μ _ (by norm_num : (0 : ℝ) < 1 / 4),
    Measure.addHaar_ball_of_pos μ _ (by norm_num : (0 : ℝ) < 5 / 4), hfr, Finset.sum_const,
    nsmul_eq_mul] at hle
  have hb0 : μ (ball 0 1) ≠ 0 := (isOpen_ball.measure_pos μ ⟨0, mem_ball_self one_pos⟩).ne'
  have hbt : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hle
  have hle2 := (ENNReal.mul_le_mul_iff_left hb0 hbt).mp hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle2
  have h5 : ((5 : ℝ) / 4) ^ r = 5 ^ r * (1 / 4) ^ r := by rw [← mul_pow]; norm_num
  rw [h5] at hle2
  have hq : (0 : ℝ) < (1 / 4) ^ r := by positivity
  have : (T.card : ℝ) ≤ 5 ^ r := le_of_mul_le_mul_right hle2 hq
  exact_mod_cast this

/-- Existence of a `1/2`-net: at most `5^r` unit vectors such that every nonzero `v`
satisfies `‖v‖ ≤ 2 |⟪θ, v⟫|` for some net point `θ`. -/
theorem exists_net (r : ℕ) : ∃ N : Finset (EuclideanSpace ℝ (Fin r)), N.card ≤ 5 ^ r ∧
    (∀ θ ∈ N, ‖θ‖ = 1) ∧ ∀ v, v ≠ 0 → ∃ θ ∈ N, ‖v‖ ≤ 2 * |⟪θ, v⟫| := by
  classical
  let Sep : Finset (EuclideanSpace ℝ (Fin r)) → Prop := fun T =>
    (∀ θ ∈ T, ‖θ‖ = 1) ∧ ∀ θ ∈ T, ∀ θ' ∈ T, θ ≠ θ' → 1 / 2 < dist θ θ'
  let P : ℕ → Prop := fun k => ∃ T, T.card = k ∧ Sep T
  have P0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  set k := Nat.findGreatest P (5 ^ r)
  obtain ⟨T, hTk, hTu, hTs⟩ : P k := Nat.findGreatest_spec (Nat.zero_le _) P0
  refine ⟨T, hTk ▸ Nat.findGreatest_le _, hTu, ?_⟩
  -- maximality: every unit vector is within `1/2` of `T`
  have hcover : ∀ u, ‖u‖ = 1 → ∃ θ ∈ T, dist u θ ≤ 1 / 2 := by
    intro u hu
    by_contra hc
    push Not at hc
    have huT : u ∉ T := fun h => by
      have := hc u h; rw [dist_self] at this; norm_num at this
    have hsep' : Sep (insert u T) := by
      refine ⟨fun θ hθ => ?_, fun θ hθ θ' hθ' hne => ?_⟩
      · rcases Finset.mem_insert.mp hθ with rfl | h
        · exact hu
        · exact hTu θ h
      · rcases Finset.mem_insert.mp hθ with rfl | h <;>
          rcases Finset.mem_insert.mp hθ' with rfl | h'
        · exact absurd rfl hne
        · exact hc θ' h'
        · rw [dist_comm]; exact hc θ h
        · exact hTs θ h θ' h' hne
    have hcard : (insert u T).card = k + 1 := by rw [Finset.card_insert_of_notMem huT, hTk]
    have hle : k + 1 ≤ 5 ^ r := hcard ▸ card_le_of_separated _ hsep'.1 hsep'.2
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hle ⟨_, hcard, hsep'⟩
  intro v hv
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  obtain ⟨θ, hθ, hd⟩ := hcover u hu
  refine ⟨θ, hθ, ?_⟩
  have h1 : ‖θ - u‖ ^ 2 = ‖θ‖ ^ 2 - 2 * ⟪θ, u⟫ + ‖u‖ ^ 2 := norm_sub_sq_real θ u
  rw [hTu θ hθ, hu] at h1
  have h2 : ‖θ - u‖ ≤ 1 / 2 := by rw [← dist_eq_norm, dist_comm]; exact hd
  have h3 : ‖θ - u‖ ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2; norm_num at this ⊢; linarith
  have h4 : ⟪θ, u⟫ ≥ 7 / 8 := by linarith
  have h5 : ⟪θ, v⟫ = ‖v‖ * ⟪θ, u⟫ := by
    simp only [u, inner_smul_right]; field_simp
  rw [h5, abs_mul, abs_norm]
  have : |⟪θ, u⟫| ≥ 7 / 8 := le_trans h4 (le_abs_self _)
  nlinarith

end Net

/-- The net transported to an arbitrary subspace `K` of a finite-dimensional inner product
space. -/
theorem exists_net_submodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Submodule ℝ E) :
    ∃ N : Finset E, N.card ≤ 5 ^ Module.finrank ℝ K ∧ (∀ θ ∈ N, ‖θ‖ = 1 ∧ θ ∈ K) ∧
      ∀ v ∈ K, v ≠ 0 → ∃ θ ∈ N, ‖v‖ ≤ 2 * |⟪θ, v⟫| := by
  classical
  set e := (stdOrthonormalBasis ℝ K).repr
  obtain ⟨N', hcard, hunit, hnet⟩ := exists_net (Module.finrank ℝ K)
  refine ⟨N'.image (fun θ => ((e.symm θ : K) : E)), (Finset.card_image_le).trans hcard, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨θ', hθ', rfl⟩ := Finset.mem_image.mp hθ
    refine ⟨?_, (e.symm θ').2⟩
    exact (e.symm.norm_map θ').trans (hunit θ' hθ')
  · intro v hv hv0
    set w : K := ⟨v, hv⟩
    have hw0 : e w ≠ 0 := by
      intro h
      apply hv0
      have : w = 0 := by simpa using h
      simpa [w] using congrArg Subtype.val this
    obtain ⟨θ', hθ', hle⟩ := hnet (e w) hw0
    refine ⟨_, Finset.mem_image_of_mem _ hθ', ?_⟩
    have h1 : ‖e w‖ = ‖v‖ := by rw [LinearIsometryEquiv.norm_map]; rfl
    have h2 : ⟪θ', e w⟫ = ⟪((e.symm θ' : K) : E), v⟫ := by
      have := e.inner_map_map (e.symm θ') w
      rw [LinearIsometryEquiv.apply_symm_apply] at this
      rw [this, Submodule.coe_inner]
    rw [← h1, ← h2]; exact hle

/-! ## Part D. Lemma 3.1 (i): projections of `D` on an atom (eq:proj) -/

section Proj

/-- Index set of `D`: subsets `S ⊆ J₀` with `|S| = k - 1`. -/
abbrev DIdx (n k : ℕ) (J0 : Finset (Fin n)) := {S : Finset (Fin n) // S ⊆ J0 ∧ S.card = k - 1}

/-- The vector `D(x) = (χ_S(x)/s)_{S ⊆ J₀, |S| = k-1}`. -/
def Dvec {n : ℕ} (k : ℕ) (J0 : Finset (Fin n)) (s : ℝ) (x : Cube n) :
    EuclideanSpace ℝ (DIdx n k J0) :=
  WithLp.toLp 2 (fun S => chi S.1 x / s)

variable {n k : ℕ} {J0 : Finset (Fin n)}

lemma inner_Dvec (s : ℝ) (θ : EuclideanSpace ℝ (DIdx n k J0)) (x : Cube n) :
    ⟪θ, Dvec k J0 s x⟫ = ∑ S : DIdx n k J0, (θ S / s) * chi S.1 x := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [Dvec]; ring

lemma inner_Dvec_homog (s : ℝ) (θ : EuclideanSpace ℝ (DIdx n k J0)) :
    (fun x => ⟪θ, Dvec k J0 s x⟫) ∈ Homog n (k - 1) := by
  have : (fun x => ⟪θ, Dvec k J0 s x⟫) = fun x => ∑ S : DIdx n k J0, (θ S / s) * chi S.1 x := by
    funext x; exact inner_Dvec s θ x
  rw [this]
  exact sum_chi_mem_homog _ _ _ fun S _ => S.2.2

lemma norm_sq_euclid {ι : Type*} [Fintype ι] (θ : EuclideanSpace ℝ ι) :
    ‖θ‖ ^ 2 = ∑ i, θ i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

lemma avg_inner_Dvec_sq {s : ℝ} (hs : s ≠ 0) (θ : EuclideanSpace ℝ (DIdx n k J0)) :
    avg (fun x => ⟪θ, Dvec k J0 s x⟫ ^ 2) = ‖θ‖ ^ 2 / s ^ 2 := by
  have : (fun x => ⟪θ, Dvec k J0 s x⟫ ^ 2) =
      fun x => (∑ S : DIdx n k J0, (θ S / s) * chi S.1 x) ^ 2 := by
    funext x; rw [inner_Dvec]
  rw [this, avg_sq_sum_chi _ _ _ (Subtype.val_injective.injOn), norm_sq_euclid, Finset.sum_div]
  exact Finset.sum_congr rfl fun S _ => by rw [div_pow]

/-- **Lemma 3.1 (i), eq (proj)**, with the constant condition as a hypothesis:
if `20 e⁴ (2B-1)^{k-1} ≤ B s²`, then on every atom with `J_A ≤ 4B`, every orthogonal projection
`P` of rank `≤ B` satisfies `E[‖P D‖²] ≤ B`. -/
theorem proj_bound_of {B : ℕ} (hB : 1 ≤ B) {s : ℝ} (hs0 : 0 < s)
    (hs : 20 * Real.exp 4 * (2 * (B : ℝ) - 1) ^ (k - 1) ≤ B * s ^ 2)
    {S : Finset (Cube n)} (hS : S.Nonempty) (hJ : info S ≤ 4 * B)
    (K : Submodule ℝ (EuclideanSpace ℝ (DIdx n k J0))) (hK : Module.finrank ℝ K ≤ B) :
    avgOn S (fun x => ‖K.starProjection (Dvec k J0 s x)‖ ^ 2) ≤ B := by
  classical
  obtain ⟨N, hNcard, hNunit, hNnet⟩ := exists_net_submodule K
  set P := K.starProjection
  set D := Dvec k J0 s
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hlam : (1 : ℝ) ≤ 2 * (B : ℝ) - 1 := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  -- pointwise net bound
  have hpt : ∀ x, ‖P (D x)‖ ^ (2 * B) ≤ 4 ^ B * ∑ θ ∈ N, ⟪θ, D x⟫ ^ (2 * B) := by
    intro x
    have hmem : P (D x) ∈ K := K.starProjection_apply_mem _
    by_cases h0 : P (D x) = 0
    · rw [h0, norm_zero, zero_pow (by omega)]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun θ _ => (even_two_mul B).pow_nonneg _)
    · obtain ⟨θ, hθ, hle⟩ := hNnet _ hmem h0
      have hθK := (hNunit θ hθ).2
      have hin : ⟪θ, P (D x)⟫ = ⟪θ, D x⟫ := by
        rw [← K.inner_starProjection_left_eq_right, (K.starProjection_eq_self_iff).mpr hθK]
      rw [hin] at hle
      calc ‖P (D x)‖ ^ (2 * B) ≤ (2 * |⟪θ, D x⟫|) ^ (2 * B) :=
            pow_le_pow_left₀ (norm_nonneg _) hle _
        _ = 4 ^ B * ⟪θ, D x⟫ ^ (2 * B) := by
            rw [mul_pow, pow_mul, pow_mul, pow_mul, sq_abs]; norm_num
        _ ≤ 4 ^ B * ∑ θ ∈ N, ⟪θ, D x⟫ ^ (2 * B) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.single_le_sum (f := fun θ => ⟪θ, D x⟫ ^ (2 * B))
              (fun θ _ => (even_two_mul B).pow_nonneg _) hθ
  -- moment bound for each net direction
  have hexp : Real.exp (info S) ≤ Real.exp 4 ^ B := by
    rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by linarith)
  set c := (2 * (B : ℝ) - 1) ^ (k - 1) / s ^ 2
  have hc0 : 0 ≤ c := by positivity
  have hdir : ∀ θ ∈ N, avgOn S (fun x => ⟪θ, D x⟫ ^ (2 * B)) ≤ Real.exp 4 ^ B * c ^ B := by
    intro θ hθ
    have h1 := avgOn_le_exp_info hS (f := fun x => ⟪θ, D x⟫ ^ (2 * B))
      (fun x => (even_two_mul B).pow_nonneg _)
    have h2 := bonami hB (inner_Dvec_homog (J0 := J0) (k := k) s θ)
    rw [avg_inner_Dvec_sq hs0.ne', (hNunit θ hθ).1] at h2
    simp only [one_pow, one_div] at h2
    have hA : 0 ≤ avg (fun x => ⟪θ, D x⟫ ^ (2 * B)) :=
      avg_nonneg fun x => (even_two_mul B).pow_nonneg _
    calc avgOn S (fun x => ⟪θ, D x⟫ ^ (2 * B))
        ≤ Real.exp (info S) * avg (fun x => ⟪θ, D x⟫ ^ (2 * B)) := h1
      _ ≤ Real.exp 4 ^ B * c ^ B := by
          apply mul_le_mul hexp _ hA (by positivity)
          convert h2 using 2
          simp only [c, div_eq_mul_inv]
  have htot : avgOn S (fun x => ‖P (D x)‖ ^ (2 * B)) ≤ (20 * Real.exp 4 * c) ^ B := by
    calc avgOn S (fun x => ‖P (D x)‖ ^ (2 * B))
        ≤ avgOn S (fun x => 4 ^ B * ∑ θ ∈ N, ⟪θ, D x⟫ ^ (2 * B)) :=
          avgOn_mono S fun x _ => hpt x
      _ = 4 ^ B * ∑ θ ∈ N, avgOn S (fun x => ⟪θ, D x⟫ ^ (2 * B)) := by
          rw [avgOn_mul_left, avgOn_sum]
      _ ≤ 4 ^ B * ∑ θ ∈ N, Real.exp 4 ^ B * c ^ B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdir) (by positivity)
      _ = 4 ^ B * (N.card * (Real.exp 4 ^ B * c ^ B)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 ^ B * (5 ^ B * (Real.exp 4 ^ B * c ^ B)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : N.card ≤ 5 ^ B :=
            hNcard.trans (Nat.pow_le_pow_right (by norm_num) hK)
          exact_mod_cast this
      _ = (20 * Real.exp 4 * c) ^ B := by
          rw [mul_pow, mul_pow, show (20 : ℝ) = 4 * 5 by norm_num, mul_pow]; ring
  have hcB : 20 * Real.exp 4 * c ≤ B := by
    simp only [c]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    exact hs
  have hfin : (avgOn S (fun x => ‖P (D x)‖ ^ 2)) ^ B ≤ (B : ℝ) ^ B := by
    calc (avgOn S (fun x => ‖P (D x)‖ ^ 2)) ^ B
        ≤ avgOn S (fun x => (‖P (D x)‖ ^ 2) ^ B) := avgOn_pow_le hS (fun x _ => by positivity) B
      _ = avgOn S (fun x => ‖P (D x)‖ ^ (2 * B)) := by simp_rw [← pow_mul]
      _ ≤ (20 * Real.exp 4 * c) ^ B := htot
      _ ≤ (B : ℝ) ^ B := pow_le_pow_left₀ (by positivity) hcB B
  exact le_of_pow_le_pow_left₀ (by omega) hB0.le hfin

/-- Vector average over a finite set. -/
def vavg {α V : Type*} [AddCommGroup V] [Module ℝ V] (S : Finset α) (f : α → V) : V :=
  (S.card : ℝ)⁻¹ • ∑ x ∈ S, f x

lemma norm_vavg_sq_le {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Finset α} (hS : S.Nonempty) (f : α → V) :
    ‖vavg S f‖ ^ 2 ≤ avgOn S (fun x => ‖f x‖ ^ 2) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h1 : ‖vavg S f‖ ≤ avgOn S (fun x => ‖f x‖) := by
    rw [vavg, norm_smul, norm_inv, Real.norm_natCast, avgOn, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  calc ‖vavg S f‖ ^ 2 ≤ (avgOn S (fun x => ‖f x‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ avgOn S (fun x => ‖f x‖ ^ 2) := avgOn_pow_le hS (fun x _ => norm_nonneg _) 2

lemma map_vavg {α V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (T : V →ₗ[ℝ] W) (S : Finset α) (f : α → V) : T (vavg S f) = vavg S (fun x => T (f x)) := by
  simp [vavg, map_sum]

/-- **Lemma 3.1 (i)**, second claim: `‖b‖² ≤ B` for the conditional mean `b = E[D | atom]`. -/
theorem mean_D_bound_of {B : ℕ} (hB : 1 ≤ B) {s : ℝ} (hs0 : 0 < s)
    (hs : 20 * Real.exp 4 * (2 * (B : ℝ) - 1) ^ (k - 1) ≤ B * s ^ 2)
    {S : Finset (Cube n)} (hS : S.Nonempty) (hJ : info S ≤ 4 * B) :
    ‖vavg S (Dvec k J0 s)‖ ^ 2 ≤ B := by
  classical
  set b := vavg S (Dvec k J0 s)
  set K : Submodule ℝ (EuclideanSpace ℝ (DIdx n k J0)) := ℝ ∙ b
  have hK : Module.finrank ℝ K ≤ B := by
    have := finrank_span_le_card (R := ℝ) ({b} : Set (EuclideanSpace ℝ (DIdx n k J0)))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    exact this.trans hB
  have hb : K.starProjection b = b := (K.starProjection_eq_self_iff).mpr (Submodule.mem_span_singleton_self b)
  have h1 : b = vavg S (fun x => K.starProjection (Dvec k J0 s x)) := by
    conv_lhs => rw [← hb]
    exact map_vavg (K.starProjection : _ →L[ℝ] _).toLinearMap S _
  rw [h1]
  exact (norm_vavg_sq_le hS _).trans (proj_bound_of hB hs0 hs hS hJ K hK)

/-- The paper's scale `s = 256 (2B)^{(k-2)/2}`. -/
def sParam (k B : ℕ) : ℝ := 256 * Real.sqrt (2 * (B : ℝ)) ^ (k - 2)

lemma sParam_pos (k B : ℕ) (hB : 1 ≤ B) : 0 < sParam k B := by
  have h1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have : (0 : ℝ) < Real.sqrt (2 * B) := Real.sqrt_pos.mpr (by linarith)
  unfold sParam; positivity

lemma sParam_sq (k B : ℕ) : sParam k B ^ 2 = 65536 * (2 * (B : ℝ)) ^ (k - 2) := by
  unfold sParam
  rw [mul_pow, ← pow_mul, mul_comm (k - 2) 2, pow_mul, Real.sq_sqrt (by positivity)]
  norm_num

lemma exp_four_lt : Real.exp 4 < 55 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [this]
  calc Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)
    _ < 55 := by norm_num

/-- The constant condition of `proj_bound_of` holds for `s = 256 (2B)^{(k-2)/2}`, `k ≥ 2`. -/
lemma sParam_cond {k B : ℕ} (hk : 2 ≤ k) (hB : 1 ≤ B) :
    20 * Real.exp 4 * (2 * (B : ℝ) - 1) ^ (k - 1) ≤ B * sParam k B ^ 2 := by
  rw [sParam_sq]
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h1 : (2 * (B : ℝ) - 1) ^ (k - 1) ≤ (2 * B) ^ (k - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : (2 * (B : ℝ)) ^ (k - 1) = 2 * B * (2 * B) ^ (k - 2) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
  have hq : 0 ≤ (2 * (B : ℝ)) ^ (k - 2) := by positivity
  have he := exp_four_lt
  calc 20 * Real.exp 4 * (2 * (B : ℝ) - 1) ^ (k - 1)
      ≤ 20 * Real.exp 4 * (2 * B * (2 * B) ^ (k - 2)) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 20 * 55 * (2 * B * (2 * B) ^ (k - 2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    _ ≤ B * (65536 * (2 * B) ^ (k - 2)) := by nlinarith

/-- **Lemma 3.1 (i), eq (proj)**, at the paper's `s`: for `k ≥ 2`, `B ≥ 1`, on every atom with
`J_A ≤ 4B`, every orthogonal projection of rank `≤ B` has `E[‖P D‖²] ≤ B`. -/
theorem proj_bound {B : ℕ} (hk : 2 ≤ k) (hB : 1 ≤ B) {S : Finset (Cube n)} (hS : S.Nonempty)
    (hJ : info S ≤ 4 * B) (K : Submodule ℝ (EuclideanSpace ℝ (DIdx n k J0)))
    (hK : Module.finrank ℝ K ≤ B) :
    avgOn S (fun x => ‖K.starProjection (Dvec k J0 (sParam k B) x)‖ ^ 2) ≤ B :=
  proj_bound_of hB (sParam_pos k B hB) (sParam_cond hk hB) hS hJ K hK

/-- **Lemma 3.1 (i)**, `‖b‖² ≤ B`, at the paper's `s`. -/
theorem mean_D_bound {B : ℕ} (hk : 2 ≤ k) (hB : 1 ≤ B) {S : Finset (Cube n)} (hS : S.Nonempty)
    (hJ : info S ≤ 4 * B) : ‖vavg S (Dvec k J0 (sParam k B))‖ ^ 2 ≤ B :=
  mean_D_bound_of hB (sParam_pos k B hB) (sParam_cond hk hB) hS hJ

end Proj

/-! ## Part E. Lemma 3.1 (ii): slice entropy (eq:slice) -/

section Slice

variable {n : ℕ} (I : Finset (Fin n))

/-- `A(x) = (x_i)_{i ∈ I}`, padded by zeros outside `I`. -/
def Avec (x : Cube n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if i ∈ I then sgn (x i) else 0)

/-- Projection killing the `I` coordinates; its level sets are the `x_{J₀}`-fibres. -/
def piJ (x : Cube n) : Cube n := fun j => if j ∈ I then false else x j

lemma piJ_eq_iff {x y : Cube n} : piJ I x = piJ I y ↔ ∀ j, j ∉ I → x j = y j := by
  constructor
  · intro h j hj
    have := congrFun h j; simpa [piJ, hj] using this
  · intro h; funext j; by_cases hj : j ∈ I <;> simp [piJ, hj, h]

/-- The slice of an atom through `x`: points of `S` with the same `x_{J₀}`. -/
def slice (S : Finset (Cube n)) (x : Cube n) : Finset (Cube n) :=
  S.filter (fun x' => piJ I x' = piJ I x)

/-- `f_sl(x) = E[A | x_{J₀}, atom]`. -/
def fsl (S : Finset (Cube n)) (x : Cube n) : EuclideanSpace ℝ (Fin n) := vavg (slice I S x) (Avec I)

lemma mem_slice_self {S : Finset (Cube n)} {x : Cube n} (hx : x ∈ S) : x ∈ slice I S x := by
  simp [slice, hx]

variable {I}

/-- Sum over a `J₀`-fibre of a product over `I`. -/
lemma sum_fiber (y : Cube n) (h : Fin n → Bool → ℝ) :
    ∑ x ∈ univ.filter (fun x : Cube n => piJ I x = piJ I y), ∏ i ∈ I, h i (x i) =
      ∏ i ∈ I, (h i true + h i false) := by
  classical
  let g : Fin n → Bool → ℝ := fun i b => if i ∈ I then h i b else (if b = y i then 1 else 0)
  have hpt : ∀ x : Cube n, (if piJ I x = piJ I y then ∏ i ∈ I, h i (x i) else 0) =
      ∏ i, g i (x i) := by
    intro x
    simp only [g]
    rw [Finset.prod_ite, Finset.prod_boole]
    have e1 : (univ.filter (fun i : Fin n => i ∈ I)) = I := by ext; simp
    rw [e1]
    by_cases hx : piJ I x = piJ I y
    · have hx' := (piJ_eq_iff I).mp hx
      rw [ite_eq_left hx, ite_eq_left]
      · ring
      intro i hi; simp at hi; exact hx' i hi
    · rw [ite_eq_right hx, ite_eq_right]
      · ring
      intro hc; apply hx; rw [piJ_eq_iff]; intro j hj; exact hc j (by simp [hj])
  rw [Finset.sum_filter]
  simp_rw [hpt]
  rw [sum_prod_cube]
  have : ∀ i, g i true + g i false = if i ∈ I then h i true + h i false else 1 := by
    intro i; simp only [g]; split_ifs <;> cases y i <;> simp_all
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

lemma card_fiber (y : Cube n) :
    ((univ.filter (fun x : Cube n => piJ I x = piJ I y)).card : ℝ) = 2 ^ I.card := by
  have := sum_fiber (I := I) y (fun _ _ => 1)
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  rw [this, Finset.prod_const]; norm_num

lemma inner_Avec (w : EuclideanSpace ℝ (Fin n)) (x : Cube n) :
    ⟪w, Avec I x⟫ = ∑ i ∈ I, w i * sgn (x i) := by
  rw [PiLp.inner_apply]
  simp only [Avec]
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ I)]
  have e1 : (univ.filter (fun i : Fin n => i ∈ I)) = I := by ext; simp
  rw [e1, Finset.sum_eq_zero (s := univ.filter (fun i => i ∉ I)), add_zero]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [hi]; ring
  · intro i hi; simp at hi; simp [hi]

/-- Single slice: a nonempty subset `T` of one fibre has mean `w` with `‖w‖² ≤ 2 ln(2^{|I|}/|T|)`. -/
theorem slice_mean_bound {T : Finset (Cube n)} (hT : T.Nonempty) (y : Cube n)
    (hTy : ∀ x ∈ T, piJ I x = piJ I y) :
    ‖vavg T (Avec I)‖ ^ 2 ≤ 2 * Real.log (2 ^ I.card / T.card) := by
  set w := vavg T (Avec I)
  have hc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  -- ‖w‖² = avg ⟪w, A⟫
  have h1 : ‖w‖ ^ 2 = avgOn T (fun x => ⟪w, Avec I x⟫) := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [show w = vavg T (Avec I) from rfl]
    conv_lhs => rw [vavg, inner_smul_right, inner_sum]
    rw [avgOn, div_eq_inv_mul]; rfl
  -- Jensen for exp
  have h2 : Real.exp (‖w‖ ^ 2) ≤ avgOn T (fun x => Real.exp ⟪w, Avec I x⟫) := by
    rw [h1]
    have := (convexOn_exp).map_sum_le (t := T) (w := fun _ => (T.card : ℝ)⁻¹)
      (p := fun x => ⟪w, Avec I x⟫) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    simp only [avgOn, div_eq_inv_mul, Finset.mul_sum]
    exact this
  -- enlarge to the fibre
  have h3 : avgOn T (fun x => Real.exp ⟪w, Avec I x⟫) ≤
      (∑ x ∈ univ.filter (fun x : Cube n => piJ I x = piJ I y), Real.exp ⟪w, Avec I x⟫) / T.card := by
    apply div_le_div_of_nonneg_right _ hc.le
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp [hTy x hx]
    · intro _ _ _; exact (Real.exp_pos _).le
  -- fibre sum = ∏ 2 cosh ≤ 2^{|I|} e^{‖w‖²/2}
  have h4 : ∑ x ∈ univ.filter (fun x : Cube n => piJ I x = piJ I y), Real.exp ⟪w, Avec I x⟫ ≤
      2 ^ I.card * Real.exp (‖w‖ ^ 2 / 2) := by
    have e : ∀ x : Cube n, Real.exp ⟪w, Avec I x⟫ = ∏ i ∈ I, Real.exp (w i * sgn (x i)) := by
      intro x; rw [inner_Avec, Real.exp_sum]
    simp_rw [e]
    rw [sum_fiber y (fun i b => Real.exp (w i * sgn b))]
    have hcosh : ∀ i ∈ I, Real.exp (w i * sgn true) + Real.exp (w i * sgn false) ≤
        2 * Real.exp (w i ^ 2 / 2) := by
      intro i _
      have := Real.cosh_le_exp_half_sq (w i)
      rw [Real.cosh_eq] at this
      simp only [sgn_true, sgn_false, mul_one, mul_neg_one]
      linarith
    calc ∏ i ∈ I, (Real.exp (w i * sgn true) + Real.exp (w i * sgn false))
        ≤ ∏ i ∈ I, (2 * Real.exp (w i ^ 2 / 2)) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) hcosh
      _ = 2 ^ I.card * Real.exp (∑ i ∈ I, w i ^ 2 / 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Real.exp_sum]
      _ ≤ 2 ^ I.card * Real.exp (‖w‖ ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          rw [norm_sq_euclid, ← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => sq_nonneg _)
  have h5 : Real.exp (‖w‖ ^ 2) ≤ 2 ^ I.card / T.card * Real.exp (‖w‖ ^ 2 / 2) := by
    calc Real.exp (‖w‖ ^ 2) ≤ _ := h2.trans h3
      _ ≤ 2 ^ I.card * Real.exp (‖w‖ ^ 2 / 2) / T.card := div_le_div_of_nonneg_right h4 hc.le
      _ = _ := by ring
  have hpos : 0 < (2 : ℝ) ^ I.card / T.card := by positivity
  have h6 := Real.log_le_log (Real.exp_pos _) h5
  rw [Real.log_exp, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h6
  linarith

lemma slice_eq_of_mem {S : Finset (Cube n)} {y x : Cube n}
    (hx : x ∈ S.filter (fun x' => piJ I x' = y)) :
    slice I S x = S.filter (fun x' => piJ I x' = y) := by
  rw [Finset.mem_filter] at hx
  ext x'; simp [slice, hx.2]

/-- Tower property over slices: for `g` constant on `x_{J₀}`-fibres,
`Σ_{x∈S} g(x) A(x) = Σ_{x∈S} g(x) f_sl(x)`. -/
lemma sum_smul_Avec_eq_fsl (S : Finset (Cube n)) (g : Cube n → ℝ)
    (hg : ∀ x x', piJ I x = piJ I x' → g x = g x') :
    ∑ x ∈ S, g x • Avec I x = ∑ x ∈ S, g x • fsl I S x := by
  classical
  have hmap : ∀ x ∈ S, piJ I x ∈ S.image (piJ I) := fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hmap, ← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun y hy => ?_
  set F := S.filter (fun x' => piJ I x' = y)
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hy
  have hF : x0 ∈ F := by simp [F, hx0]
  have hgc : ∀ x ∈ F, g x = g x0 := fun x hx => hg x x0 (Finset.mem_filter.mp hx).2
  have hFc : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr ⟨x0, hF⟩
  have e1 : ∑ x ∈ F, g x • Avec I x = g x0 • ∑ x ∈ F, Avec I x := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x hx => by rw [hgc x hx]
  have e2 : ∑ x ∈ F, g x • fsl I S x = g x0 • ∑ x ∈ F, vavg F (Avec I) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [hgc x hx, fsl, slice_eq_of_mem hx]
  rw [e1, e2]
  congr 1
  rw [Finset.sum_const, vavg, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hFc.ne',
    one_smul]

/-- The atom mean of `A` equals the atom mean of `f_sl`. -/
lemma vavg_Avec_eq (S : Finset (Cube n)) : vavg S (Avec I) = vavg S (fsl I S) := by
  have := sum_smul_Avec_eq_fsl (I := I) S (fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_smul] at this
  rw [vavg, vavg, this]

lemma sum_inv_card_slice (S : Finset (Cube n)) :
    ∑ x ∈ S, (1 / ((slice I S x).card : ℝ)) = (S.image (piJ I)).card := by
  classical
  have hmap : ∀ x ∈ S, piJ I x ∈ S.image (piJ I) := fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hy
  set F := S.filter (fun x' => piJ I x' = piJ I x0)
  have hF : x0 ∈ F := by simp [F, hx0]
  have hFc : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr ⟨x0, hF⟩
  rw [Finset.sum_congr rfl (fun x hx => by rw [slice_eq_of_mem hx]), Finset.sum_const,
    nsmul_eq_mul]
  simp only [Nat.cast_one]; rw [mul_one_div]; exact div_self hFc.ne'

lemma card_image_piJ_le (S : Finset (Cube n)) :
    ((S.image (piJ I)).card : ℝ) * 2 ^ I.card ≤ 2 ^ n := by
  classical
  set t := S.image (piJ I)
  set s := univ.filter (fun x : Cube n => piJ I x ∈ t)
  have hst : ∀ x ∈ s, piJ I x ∈ t := fun x hx => (Finset.mem_filter.mp hx).2
  have h1 := Finset.card_eq_sum_card_fiberwise hst
  have h2 : ∀ y ∈ t, ((s.filter (fun x => piJ I x = y)).card : ℝ) = 2 ^ I.card := by
    intro y hy
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hy
    have : s.filter (fun x => piJ I x = piJ I x0) = univ.filter (fun x => piJ I x = piJ I x0) := by
      ext x; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hy, h⟩
    rw [this, card_fiber]
  have h3 : (s.card : ℝ) ≤ 2 ^ n := by
    rw [← card_cube n]; exact_mod_cast Finset.card_le_univ s
  have h4 : (s.card : ℝ) = ∑ y ∈ t, ((s.filter (fun x => piJ I x = y)).card : ℝ) := by
    exact_mod_cast h1
  rw [h4, Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul] at h3
  exact h3

/-- Averaged slice entropy: `E_S[ln(2^{|I|}/|slice|)] ≤ J_A` (convexity of `t ln t`, via
`ln t ≤ t - 1`). -/
lemma avg_log_slice_le {S : Finset (Cube n)} (hS : S.Nonempty) :
    avgOn S (fun x => Real.log (2 ^ I.card / (slice I S x).card)) ≤ info S := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hsl : ∀ x ∈ S, (0 : ℝ) < (slice I S x).card := fun x hx => by
    exact_mod_cast Finset.card_pos.mpr ⟨x, mem_slice_self I hx⟩
  have hpt : ∀ x ∈ S, Real.log (2 ^ I.card / (slice I S x).card) ≤
      info S + (2 ^ I.card * S.card / 2 ^ n * (1 / (slice I S x).card) - 1) := by
    intro x hx
    have hz : 0 < 2 ^ I.card * (S.card : ℝ) / 2 ^ n * (1 / (slice I S x).card) := by
      have := hsl x hx; positivity
    have e : Real.log (2 ^ I.card / (slice I S x).card) = info S +
        Real.log (2 ^ I.card * S.card / 2 ^ n * (1 / (slice I S x).card)) := by
      rw [info, ← Real.log_mul (by positivity) hz.ne']
      congr 1; have := hsl x hx; field_simp
    rw [e]
    have := Real.log_le_sub_one_of_pos hz
    linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_inv_card_slice,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
  have hkey : 2 ^ I.card * (S.card : ℝ) / 2 ^ n * (S.image (piJ I)).card ≤ S.card := by
    have := card_image_piJ_le (I := I) S
    rw [div_mul_eq_mul_div, div_le_iff₀ h2n]
    nlinarith
  rw [avgOn, div_le_iff₀ hc]
  linarith

/-- **Lemma 3.1 (ii), eq (slice)**: `E_S ‖f_sl‖² ≤ 2 J_A`. -/
theorem slice_entropy {S : Finset (Cube n)} (hS : S.Nonempty) :
    avgOn S (fun x => ‖fsl I S x‖ ^ 2) ≤ 2 * info S := by
  have hpt : ∀ x ∈ S, ‖fsl I S x‖ ^ 2 ≤ 2 * Real.log (2 ^ I.card / (slice I S x).card) := by
    intro x hx
    exact slice_mean_bound ⟨x, mem_slice_self I hx⟩ x (fun x' hx' => (Finset.mem_filter.mp hx').2)
  calc avgOn S (fun x => ‖fsl I S x‖ ^ 2)
      ≤ avgOn S (fun x => 2 * Real.log (2 ^ I.card / (slice I S x).card)) := avgOn_mono S hpt
    _ = 2 * avgOn S (fun x => Real.log (2 ^ I.card / (slice I S x).card)) := avgOn_mul_left _ _ _
    _ ≤ 2 * info S := by linarith [avg_log_slice_le (I := I) hS]

/-- **Lemma 3.1 (ii)**, first inequality: `‖a‖² ≤ E_S ‖f_sl‖²`. -/
theorem mean_A_le_slice {S : Finset (Cube n)} (hS : S.Nonempty) :
    ‖vavg S (Avec I)‖ ^ 2 ≤ avgOn S (fun x => ‖fsl I S x‖ ^ 2) := by
  rw [vavg_Avec_eq]; exact norm_vavg_sq_le hS _

/-- **Lemma 3.1 (ii)**, eq (slice) in the paper's form: `‖a‖² ≤ E‖f_sl‖² ≤ 2J_A ≤ 8B`
when `J_A ≤ 4B`. -/
theorem slice_bound {S : Finset (Cube n)} (hS : S.Nonempty) {B : ℝ} (hJ : info S ≤ 4 * B) :
    ‖vavg S (Avec I)‖ ^ 2 ≤ avgOn S (fun x => ‖fsl I S x‖ ^ 2) ∧
      avgOn S (fun x => ‖fsl I S x‖ ^ 2) ≤ 2 * info S ∧ 2 * info S ≤ 8 * B :=
  ⟨mean_A_le_slice hS, slice_entropy hS, by linarith⟩

end Slice

/-! ## Part F. Lemma 3.2: the bound `Φ(C₀) ≤ 14 L B` (eq:phi-bound) and `F ≤ 64 B` (eq:F-pot) -/

section PhiBound

open XorFG.Potential Matrix
open scoped Matrix.Norms.L2Operator

variable {α : Type*}

lemma inner_euclid {ι : Type*} [Fintype ι] (u w : EuclideanSpace ℝ ι) :
    ⟪u, w⟫ = ∑ i, u i * w i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

lemma avgOn_inner_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Finset α) (Z : α → V) (m : V) :
    avgOn S (fun x => ⟪Z x, m⟫) = ⟪vavg S Z, m⟫ := by
  rw [vavg, inner_smul_left, sum_inner, avgOn, div_eq_inv_mul]; simp

lemma avgOn_add (S : Finset α) (f g : α → ℝ) :
    avgOn S (fun x => f x + g x) = avgOn S f + avgOn S g := by
  simp only [avgOn, Finset.sum_add_distrib, add_div]

lemma avgOn_sub (S : Finset α) (f g : α → ℝ) :
    avgOn S (fun x => f x - g x) = avgOn S f - avgOn S g := by
  simp only [avgOn, Finset.sum_sub_distrib, sub_div]

/-- Variance identity `E‖Z - EZ‖² = E‖Z‖² - ‖EZ‖²`. -/
lemma avgOn_norm_sub_vavg_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Finset α} (hS : S.Nonempty) (Z : α → V) :
    avgOn S (fun x => ‖Z x - vavg S Z‖ ^ 2) = avgOn S (fun x => ‖Z x‖ ^ 2) - ‖vavg S Z‖ ^ 2 := by
  have e : ∀ x, ‖Z x - vavg S Z‖ ^ 2 =
      ‖Z x‖ ^ 2 - 2 * ⟪Z x, vavg S Z⟫ + ‖vavg S Z‖ ^ 2 := fun x => norm_sub_sq_real _ _
  simp_rw [e]
  rw [avgOn_add, avgOn_sub, avgOn_mul_left, avgOn_inner_left, avgOn_const hS,
    real_inner_self_eq_norm_sq]
  ring

lemma avgOn_norm_sub_vavg_sq_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Finset α} (hS : S.Nonempty) (Z : α → V) :
    avgOn S (fun x => ‖Z x - vavg S Z‖ ^ 2) ≤ avgOn S (fun x => ‖Z x‖ ^ 2) := by
  rw [avgOn_norm_sub_vavg_sq hS]; nlinarith [sq_nonneg ‖vavg S Z‖]

/-- Cauchy–Schwarz for averages. -/
lemma avgOn_mul_le {S : Finset α} (f g : α → ℝ) :
    avgOn S (fun x => f x * g x) ≤
      Real.sqrt (avgOn S (fun x => f x ^ 2)) * Real.sqrt (avgOn S (fun x => g x ^ 2)) := by
  rw [← Real.sqrt_mul (avgOn_nonneg S fun x _ => sq_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq S f g
  simp only [avgOn]
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Matrix acting on Euclidean vectors. -/
def Mv {p q : Type*} [Fintype q] (G : Matrix p q ℝ) (y : EuclideanSpace ℝ q) : EuclideanSpace ℝ p :=
  WithLp.toLp 2 (G *ᵥ WithLp.ofLp y)

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]

lemma norm_Mv_le (G : Matrix p q ℝ) (y : EuclideanSpace ℝ q) : ‖Mv G y‖ ≤ ‖G‖ * ‖y‖ := by
  have := G.l2_opNorm_mulVec (WithLp.ofLp y)
  simpa [Mv] using this

lemma Mv_add (G : Matrix p q ℝ) (y z : EuclideanSpace ℝ q) : Mv G (y + z) = Mv G y + Mv G z := by
  simp [Mv, mulVec_add]

lemma Mv_apply (G : Matrix p q ℝ) (y : EuclideanSpace ℝ q) (i : p) :
    Mv G y i = ∑ j, G i j * y j := by
  simp [Mv, mulVec, dotProduct]

/-- Cross-covariance-type matrix `M_{ij} = E_S[u_i w_j]`. -/
def crossMat (S : Finset α) (u : α → EuclideanSpace ℝ p) (w : α → EuclideanSpace ℝ q) :
    Matrix p q ℝ := fun i j => avgOn S (fun x => u x i * w x j)

lemma frobInner_crossMat (G : Matrix p q ℝ) (S : Finset α) (u : α → EuclideanSpace ℝ p)
    (w : α → EuclideanSpace ℝ q) :
    frobInner G (crossMat S u w) = avgOn S (fun x => ⟪u x, Mv G (w x)⟫) := by
  have e : ∀ x, ⟪u x, Mv G (w x)⟫ = ∑ i, ∑ j, G i j * (u x i * w x j) := by
    intro x
    rw [inner_euclid]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Mv_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [avgOn_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [avgOn_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [avgOn_mul_left]; rfl

/-- Covariance operator `T v = E[⟪Y, v⟫ Y]`. -/
def covOp (S : Finset α) (Yc : α → EuclideanSpace ℝ q) :
    EuclideanSpace ℝ q →ₗ[ℝ] EuclideanSpace ℝ q where
  toFun v := vavg S (fun x => ⟪Yc x, v⟫ • Yc x)
  map_add' v w := by simp [vavg, inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [vavg, inner_smul_right, mul_smul, Finset.smul_sum, smul_comm c]

lemma inner_covOp (S : Finset α) (Yc : α → EuclideanSpace ℝ q) (v w : EuclideanSpace ℝ q) :
    ⟪covOp S Yc v, w⟫ = avgOn S (fun x => ⟪Yc x, v⟫ * ⟪Yc x, w⟫) := by
  show ⟪vavg S (fun x => ⟪Yc x, v⟫ • Yc x), w⟫ = _
  rw [← avgOn_inner_left]
  congr 1; funext x; rw [inner_smul_left]; simp

lemma covOp_symm (S : Finset α) (Yc : α → EuclideanSpace ℝ q) : (covOp S Yc).IsSymmetric := by
  intro v w
  rw [inner_covOp, real_inner_comm, inner_covOp]
  congr 1; funext x; ring

/-- **Lemma 3.2, eq (phi-bound)**, abstract form. Let `X, Y` be vectors on a finite atom `S`
with centered energy `E‖X - EX‖² ≤ σ` and with `E‖P Y‖² ≤ B` for every orthogonal projection of
rank `≤ B` (eq:proj). Then the clipped potential of `C₀ = E[(X - EX)(Y - EY)ᵀ]` satisfies
`Φ(C₀) ≤ 2 L √(σB) + σ`. -/
theorem matPot_crossCov_le {S : Finset α} (hS : S.Nonempty) (X : α → EuclideanSpace ℝ p)
    (Y : α → EuclideanSpace ℝ q) {B : ℕ} (hB : 1 ≤ B) {σ : ℝ}
    (hX : avgOn S (fun x => ‖X x - vavg S X‖ ^ 2) ≤ σ)
    (hY : ∀ K : Submodule ℝ (EuclideanSpace ℝ q), Module.finrank ℝ K ≤ B →
      avgOn S (fun x => ‖K.starProjection (Y x)‖ ^ 2) ≤ B)
    {L : ℝ} (hL : 0 ≤ L) :
    matPot L (crossMat S (fun x => X x - vavg S X) (fun x => Y x - vavg S Y)) ≤
      2 * L * Real.sqrt (σ * B) + σ := by
  classical
  set Xc := fun x => X x - vavg S X
  set Yc := fun x => Y x - vavg S Y
  have hσ0 : 0 ≤ σ := le_trans (avgOn_nonneg S fun x _ => sq_nonneg _) hX
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  -- centered projection bound
  have hYc : ∀ K : Submodule ℝ (EuclideanSpace ℝ q), Module.finrank ℝ K ≤ B →
      avgOn S (fun x => ‖K.starProjection (Yc x)‖ ^ 2) ≤ B := by
    intro K hK
    have e : (fun x => K.starProjection (Yc x)) =
        fun x => K.starProjection (Y x) - vavg S (fun x => K.starProjection (Y x)) := by
      funext x
      simp only [Yc, map_sub]
      congr 1
      exact map_vavg (K.starProjection : _ →L[ℝ] _).toLinearMap S Y
    calc avgOn S (fun x => ‖K.starProjection (Yc x)‖ ^ 2)
        = avgOn S (fun x => ‖K.starProjection (Y x) -
            vavg S (fun x => K.starProjection (Y x))‖ ^ 2) := by
          congr 1; funext x; rw [congrFun e x]
      _ ≤ B := (avgOn_norm_sub_vavg_sq_le hS _).trans (hY K hK)
  -- spectral decomposition of the covariance
  set T := covOp S Yc
  have hT := covOp_symm S Yc
  set N := Module.finrank ℝ (EuclideanSpace ℝ q)
  set b := hT.eigenvectorBasis (rfl : Module.finrank ℝ (EuclideanSpace ℝ q) = N)
  set lam := hT.eigenvalues (rfl : Module.finrank ℝ (EuclideanSpace ℝ q) = N)
  have hTb : ∀ i, T (b i) = lam i • b i := by
    intro i; exact hT.apply_eigenvectorBasis rfl i
  set Q : EuclideanSpace ℝ q → ℝ := fun v => avgOn S (fun x => ⟪Yc x, v⟫ ^ 2)
  have hQ : ∀ v, Q v = ⟪T v, v⟫ := by
    intro v; rw [inner_covOp]; simp only [Q, sq]
  have hQb : ∀ i, Q (b i) = lam i := by
    intro i; rw [hQ, hTb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    ring
  -- `Q v = Σ λ_i ⟪b_i, v⟫²`
  have hQexp : ∀ v, Q v = ∑ i, lam i * ⟪b i, v⟫ ^ 2 := by
    intro v
    rw [hQ, ← b.sum_inner_mul_inner (T v) v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT v (b i), hTb, real_inner_smul_right, real_inner_comm v (b i)]; ring
  -- Bessel on a subfamily
  have hbessel : ∀ (U : Finset (Fin N)) (K : Submodule ℝ (EuclideanSpace ℝ q)),
      (∀ i ∈ U, b i ∈ K) → ∀ y, ∑ i ∈ U, ⟪b i, y⟫ ^ 2 ≤ ‖K.starProjection y‖ ^ 2 := by
    intro U K hUK y
    have := b.orthonormal.sum_inner_products_le (s := U) (x := K.starProjection y)
    convert this using 2 with i hi
    rw [← K.inner_starProjection_left_eq_right, (K.starProjection_eq_self_iff).mpr (hUK i hi),
      Real.norm_eq_abs, sq_abs]
  set Ts := univ.filter (fun i => 1 < lam i)
  have hTs : Ts.card ≤ B := by
    by_contra hc
    push Not at hc
    obtain ⟨Ts', hTs'sub, hTs'card⟩ := Finset.exists_subset_card_eq hc.le
    set K' : Submodule ℝ (EuclideanSpace ℝ q) := Submodule.span ℝ (Ts'.image b : Set _)
    have hK' : Module.finrank ℝ K' ≤ B := by
      have := finrank_span_finset_le_card (R := ℝ) (Ts'.image b)
      exact (this.trans Finset.card_image_le).trans hTs'card.le
    have hmemK' : ∀ i ∈ Ts', b i ∈ K' := fun i hi =>
      Submodule.subset_span (by simp only [Finset.coe_image]; exact Set.mem_image_of_mem _ hi)
    have hup := hYc K' hK'
    have hlow : ∑ i ∈ Ts', lam i ≤ avgOn S (fun x => ‖K'.starProjection (Yc x)‖ ^ 2) := by
      calc ∑ i ∈ Ts', lam i = ∑ i ∈ Ts', Q (b i) := by simp_rw [hQb]
        _ = avgOn S (fun x => ∑ i ∈ Ts', ⟪b i, Yc x⟫ ^ 2) := by
            rw [avgOn_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Q]; congr 1; funext x; rw [real_inner_comm]
        _ ≤ _ := avgOn_mono S fun x _ => hbessel Ts' K' hmemK' (Yc x)
    have hne : Ts'.Nonempty := by
      rw [← Finset.card_pos, hTs'card]; exact hB
    have hstrict : (B : ℝ) < ∑ i ∈ Ts', lam i := by
      calc (B : ℝ) = ∑ i ∈ Ts', (1 : ℝ) := by rw [Finset.sum_const, hTs'card]; simp
        _ < ∑ i ∈ Ts', lam i := Finset.sum_lt_sum_of_nonempty hne fun i hi =>
            (Finset.mem_filter.mp (hTs'sub hi)).2
    linarith
  set K : Submodule ℝ (EuclideanSpace ℝ q) := Submodule.span ℝ (Ts.image b : Set _)
  have hK : Module.finrank ℝ K ≤ B := by
    have := finrank_span_finset_le_card (R := ℝ) (Ts.image b)
    exact (this.trans Finset.card_image_le).trans hTs
  have hmemK : ∀ i ∈ Ts, b i ∈ K := fun i hi =>
    Submodule.subset_span (by simp only [Finset.coe_image]; exact Set.mem_image_of_mem _ hi)
  set P := K.starProjection
  -- on the complement of `K` the covariance is at most the identity
  have hperp : ∀ v, Q (v - P v) ≤ ‖v - P v‖ ^ 2 := by
    intro v
    set z := v - P v
    have hz0 : ∀ i ∈ Ts, ⟪b i, z⟫ = 0 := by
      intro i hi
      rw [real_inner_comm]
      exact K.starProjection_inner_eq_zero v (b i) (hmemK i hi)
    have hnz : ‖z‖ ^ 2 = ∑ i, ⟪b i, z⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner z z]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm z (b i)]; ring
    rw [hQexp, hnz]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ Ts
    · rw [hz0 i hi]; simp
    · have : lam i ≤ 1 := by
        simp only [Ts, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi; exact hi
      nlinarith [sq_nonneg ⟪b i, z⟫]
  have hPr : ∀ r, ‖r - P r‖ ^ 2 ≤ ‖r‖ ^ 2 := by
    intro r
    have h0 : ⟪P r, r - P r⟫ = 0 := by
      rw [real_inner_comm]; exact K.starProjection_inner_eq_zero r (P r) (K.starProjection_apply_mem r)
    have := norm_add_sq_real (P r) (r - P r)
    rw [add_sub_cancel, h0] at this
    nlinarith [sq_nonneg ‖P r‖]
  have hinnerP : ∀ r y, ⟪r, y - P y⟫ = ⟪y, r - P r⟫ := by
    intro r y
    rw [inner_sub_right, inner_sub_right, ← K.inner_starProjection_left_eq_right,
      real_inner_comm y r, real_inner_comm y (P r)]
  -- the two pieces of `Yc`
  set Y1 := fun x => P (Yc x)
  set Y2 := fun x => Yc x - P (Yc x)
  have hY1 : avgOn S (fun x => ‖Y1 x‖ ^ 2) ≤ B := hYc K hK
  set C2 := crossMat S Xc Y2
  -- `Σ C2² ≤ σ`
  have hC2 : ∑ i, ∑ j, C2 i j ^ 2 ≤ σ := by
    set F2 := ∑ i, ∑ j, C2 i j ^ 2
    have hF2 : F2 = avgOn S (fun x => ⟪Xc x, Mv C2 (Y2 x)⟫) := by
      rw [← frobInner_crossMat]; simp only [F2, frobInner, sq]; rfl
    have hMv : avgOn S (fun x => ‖Mv C2 (Y2 x)‖ ^ 2) ≤ F2 := by
      set r : p → EuclideanSpace ℝ q := fun i => WithLp.toLp 2 (C2 i)
      have hr : ∀ i y, Mv C2 y i = ⟪r i, y⟫ := by
        intro i y; rw [Mv_apply, inner_euclid]
      have e1 : ∀ x, ‖Mv C2 (Y2 x)‖ ^ 2 = ∑ i, ⟪Yc x, r i - P (r i)⟫ ^ 2 := by
        intro x; rw [norm_sq_euclid]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hr, hinnerP]
      simp_rw [e1]
      rw [avgOn_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc avgOn S (fun x => ⟪Yc x, r i - P (r i)⟫ ^ 2) = Q (r i - P (r i)) := rfl
        _ ≤ ‖r i - P (r i)‖ ^ 2 := hperp _
        _ ≤ ‖r i‖ ^ 2 := hPr _
        _ = ∑ j, C2 i j ^ 2 := by rw [norm_sq_euclid]
    have hF2nn : 0 ≤ F2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hle : F2 ≤ Real.sqrt σ * Real.sqrt F2 := by
      calc F2 = avgOn S (fun x => ⟪Xc x, Mv C2 (Y2 x)⟫) := hF2
        _ ≤ avgOn S (fun x => ‖Xc x‖ * ‖Mv C2 (Y2 x)‖) :=
            avgOn_mono S fun x _ => real_inner_le_norm _ _
        _ ≤ Real.sqrt (avgOn S (fun x => ‖Xc x‖ ^ 2)) *
              Real.sqrt (avgOn S (fun x => ‖Mv C2 (Y2 x)‖ ^ 2)) := avgOn_mul_le _ _
        _ ≤ Real.sqrt σ * Real.sqrt F2 := by
            apply mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hMv)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : Real.sqrt F2 ≤ Real.sqrt σ := by
      by_cases h0 : Real.sqrt F2 = 0
      · rw [h0]; exact Real.sqrt_nonneg _
      · have hpos : 0 < Real.sqrt F2 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
        have : Real.sqrt F2 * Real.sqrt F2 ≤ Real.sqrt σ * Real.sqrt F2 := by
          rw [Real.mul_self_sqrt hF2nn]; exact hle
        exact le_of_mul_le_mul_right this hpos
    have := (Real.sqrt_le_sqrt_iff hσ0).mp hsq
    exact this
  -- the bound for each admissible `G`
  unfold matPot clippedPot
  have : Nonempty (opBall p q L) := ⟨⟨0, zero_mem_opBall hL⟩⟩
  apply ciSup_le
  rintro ⟨_, G, hG, rfl⟩
  simp only [potObj]
  rw [inner_toFrob, norm_toFrob_sq]
  have hsplit : frobInner G (crossMat S Xc Yc) =
      avgOn S (fun x => ⟪Xc x, Mv G (Y1 x)⟫) + frobInner G C2 := by
    rw [frobInner_crossMat, frobInner_crossMat, ← avgOn_add]
    congr 1; funext x
    rw [← inner_add_right, ← Mv_add]
    simp only [Y1, Y2, add_sub_cancel]
  have hterm1 : avgOn S (fun x => ⟪Xc x, Mv G (Y1 x)⟫) ≤ L * Real.sqrt (σ * B) := by
    calc avgOn S (fun x => ⟪Xc x, Mv G (Y1 x)⟫)
        ≤ avgOn S (fun x => L * (‖Xc x‖ * ‖Y1 x‖)) := by
          apply avgOn_mono S; intro x _
          calc ⟪Xc x, Mv G (Y1 x)⟫ ≤ ‖Xc x‖ * ‖Mv G (Y1 x)‖ := real_inner_le_norm _ _
            _ ≤ ‖Xc x‖ * (L * ‖Y1 x‖) := by
                apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
                exact (norm_Mv_le G _).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
            _ = L * (‖Xc x‖ * ‖Y1 x‖) := by ring
      _ = L * avgOn S (fun x => ‖Xc x‖ * ‖Y1 x‖) := avgOn_mul_left _ _ _
      _ ≤ L * (Real.sqrt σ * Real.sqrt B) := by
          apply mul_le_mul_of_nonneg_left _ hL
          refine (avgOn_mul_le _ _).trans ?_
          exact mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY1)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = L * Real.sqrt (σ * B) := by rw [Real.sqrt_mul hσ0]
  have hterm2 : 2 * frobInner G C2 - ∑ i, ∑ j, G i j ^ 2 ≤ ∑ i, ∑ j, C2 i j ^ 2 := by
    simp only [frobInner, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      nlinarith [sq_nonneg (G i j - C2 i j)]
  rw [hsplit]
  nlinarith [hterm1, hterm2, hC2]

end PhiBound

/-! ### Instantiation on Alice's atom -/

section AliceAtom

open XorFG.Potential Matrix

variable {n k : ℕ} {I J0 : Finset (Fin n)}

lemma info_nonneg {S : Finset (Cube n)} (hS : S.Nonempty) : 0 ≤ info S := by
  apply Real.log_nonneg
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [le_div_iff₀ hc, one_mul, ← card_cube n]
  exact_mod_cast Finset.card_le_univ S

/-- `D` depends only on `x_{J₀}`, hence is constant on `x_{J₀}`-fibres when `I ∩ J₀ = ∅`. -/
lemma Dvec_const_fiber (hIJ : Disjoint I J0) (s : ℝ) {x x' : Cube n}
    (h : piJ I x = piJ I x') : Dvec k J0 s x = Dvec k J0 s x' := by
  have h' := (piJ_eq_iff I).mp h
  ext S'
  simp only [Dvec]
  congr 1
  unfold chi
  refine Finset.prod_congr rfl fun j hj => ?_
  have : j ∉ I := fun hjI => Finset.disjoint_left.mp hIJ hjI (S'.2.1 hj)
  rw [h' j this]

/-- The centered cross-covariance `C₀ = E[(A - a)(D - b)ᵀ]` of Alice's atom. -/
def C0mat (k : ℕ) (I J0 : Finset (Fin n)) (s : ℝ) (S : Finset (Cube n)) :
    Matrix (Fin n) (DIdx n k J0) ℝ :=
  crossMat S (fun x => Avec I x - vavg S (Avec I))
    (fun x => Dvec k J0 s x - vavg S (Dvec k J0 s))

/-- Since `D` is `x_{J₀}`-measurable, `C₀ = E[(f_sl - a)(D - b)ᵀ]`. -/
lemma C0mat_eq_fsl (hIJ : Disjoint I J0) (s : ℝ) (S : Finset (Cube n)) :
    C0mat k I J0 s S = crossMat S (fun x => fsl I S x - vavg S (fsl I S))
      (fun x => Dvec k J0 s x - vavg S (Dvec k J0 s)) := by
  ext i j
  simp only [C0mat, crossMat, avgOn]
  congr 1
  set g : Cube n → ℝ := fun x => (Dvec k J0 s x - vavg S (Dvec k J0 s)) j
  have hg : ∀ x x', piJ I x = piJ I x' → g x = g x' := by
    intro x x' h; simp only [g]; rw [Dvec_const_fiber hIJ s h]
  have key := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i)
    (sum_smul_Avec_eq_fsl (I := I) S g hg)
  simp only [WithLp.ofLp_sum] at key
  have hfa := vavg_Avec_eq (I := I) S
  rw [← hfa]
  simp only [PiLp.sub_apply, sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  simpa [g, mul_comm] using key

/-- **Lemma 3.2, eq (phi-bound)**: on an atom with `J_A ≤ 4B`, `0 ≤ Φ(C₀) ≤ 14 L B`
(for `k ≥ 2`, `B ≥ 1`, `L ≥ 1`, `I ∩ J₀ = ∅`, at the paper's `s`). -/
theorem phi_bound (hk : 2 ≤ k) (hIJ : Disjoint I J0) {B : ℕ} (hB : 1 ≤ B) {L : ℝ} (hL : 1 ≤ L)
    {S : Finset (Cube n)} (hS : S.Nonempty) (hJ : info S ≤ 4 * B) :
    0 ≤ matPot L (C0mat k I J0 (sParam k B) S) ∧
      matPot L (C0mat k I J0 (sParam k B) S) ≤ 14 * L * B := by
  refine ⟨matPot_nonneg (by linarith) _, ?_⟩
  rw [C0mat_eq_fsl hIJ]
  have hX : avgOn S (fun x => ‖fsl I S x - vavg S (fsl I S)‖ ^ 2) ≤ 8 * B := by
    refine (avgOn_norm_sub_vavg_sq_le hS _).trans ?_
    linarith [slice_entropy (I := I) hS]
  have h := matPot_crossCov_le hS (fsl I S) (Dvec k J0 (sParam k B)) hB hX
    (fun K hK => proj_bound hk hB hS hJ K hK) (by linarith : (0 : ℝ) ≤ L)
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have hsq : Real.sqrt (8 * B * B) ≤ 3 * B := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  calc matPot L _ ≤ 2 * L * Real.sqrt (8 * B * B) + 8 * B := h
    _ ≤ 2 * L * (3 * B) + 8 * L * B := by
        have : 0 ≤ 2 * L := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hsq this]
    _ = 14 * L * B := by ring

/-- **Lemma 3.2, eq (F-pot)**: for Alice's atom `S_A` and Bob's atom `S_B` (each a nonempty set of
the cube, with the same `I, J₀`) of total information `J_A + J_B ≤ 4B`,
`0 ≤ F ≤ 64 B` where `F = (Φ(C₀) + Φ(C₁))/L + 2‖a‖² + 2‖b‖² + 2‖u‖² + 2‖v‖²`. -/
theorem F_bound (hk : 2 ≤ k) (hIJ : Disjoint I J0) {B : ℕ} (hB : 1 ≤ B) {L : ℝ} (hL : 1 ≤ L)
    {SA SB : Finset (Cube n)} (hSA : SA.Nonempty) (hSB : SB.Nonempty)
    (hJ : info SA + info SB ≤ 4 * B) :
    let F : ℝ := (matPot L (C0mat k I J0 (sParam k B) SA) + matPot L (C0mat k I J0 (sParam k B) SB)) / L
      + 2 * ‖vavg SA (Avec I)‖ ^ 2 + 2 * ‖vavg SA (Dvec k J0 (sParam k B))‖ ^ 2
      + 2 * ‖vavg SB (Avec I)‖ ^ 2 + 2 * ‖vavg SB (Dvec k J0 (sParam k B))‖ ^ 2
    0 ≤ F ∧ F ≤ 64 * (B : ℝ) := by
  intro F
  have hA0 := info_nonneg hSA
  have hB0' := info_nonneg hSB
  have hJA : info SA ≤ 4 * B := by linarith
  have hJB : info SB ≤ 4 * B := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨p0, p1⟩ := phi_bound (I := I) hk hIJ hB hL hSA hJA
  obtain ⟨q0, q1⟩ := phi_bound (I := I) hk hIJ hB hL hSB hJB
  have ha := (slice_bound (I := I) hSA hJA)
  have hu := (slice_bound (I := I) hSB hJB)
  have hb := mean_D_bound (J0 := J0) hk hB hSA hJA
  have hv := mean_D_bound (J0 := J0) hk hB hSB hJB
  have hphi : (matPot L (C0mat k I J0 (sParam k B) SA) +
      matPot L (C0mat k I J0 (sParam k B) SB)) / L ≤ 28 * B := by
    rw [div_le_iff₀ hL0]; linarith
  have hphi0 : 0 ≤ (matPot L (C0mat k I J0 (sParam k B) SA) +
      matPot L (C0mat k I J0 (sParam k B) SB)) / L := by positivity
  constructor
  · simp only [F]; positivity
  · simp only [F]
    linarith [ha.1, ha.2.1, ha.2.2, hu.1, hu.2.1, hu.2.2]

end AliceAtom

/-! ## Part G. Cleanliness of the root (Definition 4.1 at the root) -/

section Root

open XorFG.Potential Matrix

variable {n k : ℕ} {I J0 : Finset (Fin n)}

lemma vavg_apply {α ι : Type*} [Fintype ι] (S : Finset α) (V : α → EuclideanSpace ℝ ι) (i : ι) :
    vavg S V i = avgOn S (fun x => V x i) := by
  simp [vavg, avgOn, div_eq_inv_mul]

lemma avgOn_univ (f : Cube n → ℝ) : avgOn univ f = avg f := by
  rw [avgOn, avg_eq, Finset.card_univ, card_cube]

/-- Mean of a vector of homogeneous polynomials on an event of mass `≥ 2^{-H}`. -/
lemma vavg_event_sq {ι : Type*} [Fintype ι] (V : Cube n → EuclideanSpace ℝ ι) {j H : ℕ}
    (hH : 1 ≤ H) {c : ℝ} (hc : 0 ≤ c)
    (hhom : ∀ θ, (fun x => ⟪θ, V x⟫) ∈ Homog n j)
    (hvar : ∀ θ, avg (fun x => ⟪θ, V x⟫ ^ 2) ≤ c * ‖θ‖ ^ 2)
    {Ev : Finset (Cube n)} (hEv : Ev.Nonempty) (hmass : (2 : ℝ) ^ n ≤ 2 ^ H * Ev.card) :
    ‖vavg Ev V‖ ^ 2 ≤ 2 * (2 * (H : ℝ) - 1) ^ j * c := by
  set θ := vavg Ev V
  have hlam : 0 ≤ 2 * (H : ℝ) - 1 := by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have h1 : ‖θ‖ ^ 2 = avgOn Ev (fun x => ⟪θ, V x⟫) := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [show θ = vavg Ev V from rfl]
    conv_lhs => rw [real_inner_comm]
    rw [← avgOn_inner_left]
    congr 1; funext x; rw [real_inner_comm]
  have h2 := mean_event_sq hH (hhom θ) hEv hmass
  rw [← h1] at h2
  have h3 : (‖θ‖ ^ 2) ^ 2 ≤ (2 * (2 * (H : ℝ) - 1) ^ j * c) * ‖θ‖ ^ 2 := by
    refine h2.trans ?_
    calc 2 * (2 * (H : ℝ) - 1) ^ j * avg (fun x => ⟪θ, V x⟫ ^ 2)
        ≤ 2 * (2 * (H : ℝ) - 1) ^ j * (c * ‖θ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hvar θ) (by positivity)
      _ = _ := by ring
  by_cases h0 : ‖θ‖ ^ 2 = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖θ‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
    rw [sq] at h3
    exact le_of_mul_le_mul_right h3 hpos

lemma inner_Avec_chi (θ : EuclideanSpace ℝ (Fin n)) (x : Cube n) :
    ⟪θ, Avec I x⟫ = ∑ i ∈ I, θ i * chi {i} x := by
  rw [inner_Avec]; simp [chi]

lemma inner_Avec_homog (θ : EuclideanSpace ℝ (Fin n)) : (fun x => ⟪θ, Avec I x⟫) ∈ Homog n 1 := by
  have : (fun x => ⟪θ, Avec I x⟫) = fun x => ∑ i ∈ I, θ i * chi {i} x := by
    funext x; exact inner_Avec_chi θ x
  rw [this]; exact sum_chi_mem_homog _ _ _ fun i _ => Finset.card_singleton i

lemma avg_inner_Avec_sq (θ : EuclideanSpace ℝ (Fin n)) :
    avg (fun x => ⟪θ, Avec I x⟫ ^ 2) ≤ 1 * ‖θ‖ ^ 2 := by
  have : (fun x => ⟪θ, Avec I x⟫ ^ 2) = fun x => (∑ i ∈ I, θ i * chi {i} x) ^ 2 := by
    funext x; rw [inner_Avec_chi]
  rw [this, avg_sq_sum_chi _ _ _ (Finset.singleton_injective.injOn), one_mul, norm_sq_euclid]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _

lemma vavg_univ_Avec : vavg (univ : Finset (Cube n)) (Avec I) = 0 := by
  ext i
  rw [vavg_apply, avgOn_univ]
  simp only [Avec, PiLp.zero_apply]
  by_cases hi : i ∈ I
  · simp only [hi, ite_true]
    have e : chi ({i} : Finset (Fin n)) = fun x => sgn (x i) := by funext x; simp [chi]
    rw [← e, avg_chi, ite_eq_right (Finset.singleton_nonempty i).ne_empty]
  · simp only [hi, ite_false]; exact avg_const 0

lemma vavg_univ_Dvec (hk : 2 ≤ k) (s : ℝ) : vavg (univ : Finset (Cube n)) (Dvec k J0 s) = 0 := by
  ext S'
  rw [vavg_apply, avgOn_univ]
  simp only [Dvec, PiLp.zero_apply]
  have hne : S'.1 ≠ ∅ := by
    intro h; have := S'.2.2; rw [h, Finset.card_empty] at this; omega
  have e : (fun x => chi S'.1 x / s) = fun x => s⁻¹ * chi S'.1 x := by
    funext x; ring
  rw [e, avg_mul_left, avg_chi, ite_eq_right hne, mul_zero]

/-- **Root linear cleanliness**: at the root `a = b = 0`, and for every event `E` of the cube of
mass `ρ ≥ δ = 2^{-H}` the conditional mean of `(A - a, D - b)` has squared norm
`≤ 2(2H-1) + 2(2H-1)^{k-1}/s² ≤ 8H`, provided `(2H-1)^{k-1} ≤ 2H s²`. -/
theorem root_linear_clean (hk : 2 ≤ k) {H : ℕ} (hH : 1 ≤ H) {s : ℝ} (hs : 0 < s)
    (hsH : (2 * (H : ℝ) - 1) ^ (k - 1) ≤ 2 * H * s ^ 2)
    {Ev : Finset (Cube n)} (hEv : Ev.Nonempty) (hmass : (1 / 2 : ℝ) ^ H ≤ Ev.card / 2 ^ n) :
    ‖vavg Ev (Avec I) - vavg univ (Avec I)‖ ^ 2 +
      ‖vavg Ev (Dvec k J0 s) - vavg univ (Dvec k J0 s)‖ ^ 2 ≤ 8 * H := by
  rw [vavg_univ_Avec, vavg_univ_Dvec hk, sub_zero, sub_zero]
  have hmass' : (2 : ℝ) ^ n ≤ 2 ^ H * Ev.card := by
    rw [le_div_iff₀ (by positivity), div_pow, one_pow] at hmass
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hmass
    linarith
  have hA := vavg_event_sq (Avec I) hH zero_le_one inner_Avec_homog avg_inner_Avec_sq hEv hmass'
  have hD := vavg_event_sq (Dvec k J0 s) hH (by positivity : (0 : ℝ) ≤ 1 / s ^ 2)
    (inner_Dvec_homog s) (fun θ => by rw [avg_inner_Dvec_sq hs.ne']; apply le_of_eq; ring)
    hEv hmass'
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hD' : 2 * (2 * (H : ℝ) - 1) ^ (k - 1) * (1 / s ^ 2) ≤ 4 * H := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hA' : 2 * (2 * (H : ℝ) - 1) ^ 1 * 1 ≤ 4 * H := by nlinarith
  linarith

/-- **Root centered variance (clean-var)**: at the root, for every unit Frobenius matrix `G`,
`Var ⟪G, (A - a)(D - b)ᵀ⟫ ≤ 1/s²`, hence `≤ 16 L²` once `1/s² ≤ 16 L²`. -/
theorem root_clean_var (hk : 2 ≤ k) (hIJ : Disjoint I J0) {s : ℝ} (hs : 0 < s)
    (G : Matrix (Fin n) (DIdx n k J0) ℝ) (hG : ∑ i, ∑ j, G i j ^ 2 = 1) :
    let Y0 : Cube n → ℝ := fun x => frobInner G (vecMulVec
      (fun i => (Avec I x - vavg univ (Avec I)) i) (fun j => (Dvec k J0 s x - vavg univ (Dvec k J0 s)) j))
    avg (fun x => (Y0 x - avg Y0) ^ 2) ≤ 1 / s ^ 2 := by
  intro Y0
  classical
  -- `Y0` is a combination of distinct characters `χ_{{i} ∪ S}`
  have hY : ∀ x, Y0 x = ∑ p ∈ I ×ˢ (univ : Finset (DIdx n k J0)),
      (G p.1 p.2 / s) * chi (insert p.1 p.2.1) x := by
    intro x
    simp only [Y0, vavg_univ_Avec, vavg_univ_Dvec hk, sub_zero, frobInner, vecMulVec_apply,
      Avec, Dvec]
    rw [Finset.sum_product]
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ I)]
    have e1 : (univ.filter (fun i : Fin n => i ∈ I)) = I := by ext; simp
    rw [e1, Finset.sum_eq_zero (s := univ.filter (fun i => i ∉ I)), add_zero]
    · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun S' _ => ?_
      have hiS : i ∉ S'.1 := fun h => Finset.disjoint_left.mp hIJ hi (S'.2.1 h)
      simp only [hi, ite_true]
      rw [chi_insert hiS]; ring
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
  have hinj : Set.InjOn (fun p : Fin n × DIdx n k J0 => insert p.1 p.2.1)
      (I ×ˢ (univ : Finset (DIdx n k J0)) : Finset _) := by
    rintro ⟨i, S1⟩ h1 ⟨i', S2⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
    simp only at heq
    have hi1 : i ∉ S1.1 := fun h => Finset.disjoint_left.mp hIJ h1.1 (S1.2.1 h)
    have hi2 : i' ∉ S2.1 := fun h => Finset.disjoint_left.mp hIJ h2.1 (S2.2.1 h)
    have hii : i = i' := by
      have : i ∈ insert i' S2.1 := heq ▸ Finset.mem_insert_self i S1.1
      rcases Finset.mem_insert.mp this with h | h
      · exact h
      · exact absurd (S2.2.1 h) (Finset.disjoint_left.mp hIJ h1.1)
    subst hii
    have : S1.1 = S2.1 := by
      rw [← Finset.erase_insert hi1, ← Finset.erase_insert hi2, heq]
    exact Prod.ext rfl (Subtype.ext this)
  have hsq : avg (fun x => Y0 x ^ 2) ≤ 1 / s ^ 2 := by
    have e : (fun x => Y0 x ^ 2) = fun x => (∑ p ∈ I ×ˢ (univ : Finset (DIdx n k J0)),
        (G p.1 p.2 / s) * chi (insert p.1 p.2.1) x) ^ 2 := by funext x; rw [hY]
    rw [e, avg_sq_sum_chi _ _ _ hinj]
    simp_rw [div_pow]
    rw [← Finset.sum_div, Finset.sum_product]
    apply div_le_div_of_nonneg_right _ (sq_nonneg s)
    rw [← hG]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
  have hvar : avg (fun x => (Y0 x - avg Y0) ^ 2) = avg (fun x => Y0 x ^ 2) - avg Y0 ^ 2 := by
    have e : (fun x => (Y0 x - avg Y0) ^ 2) =
        fun x => Y0 x ^ 2 + (-2 * avg Y0) * Y0 x + avg Y0 ^ 2 := by funext x; ring
    rw [e]
    have e2 : (fun x => Y0 x ^ 2 + (-2 * avg Y0) * Y0 x + avg Y0 ^ 2) =
        fun x => (Y0 x ^ 2 + (-2 * avg Y0) * Y0 x) + avg Y0 ^ 2 := rfl
    rw [e2, avg_add, avg_add, avg_mul_left, avg_const]
    ring
  rw [hvar]
  nlinarith [sq_nonneg (avg Y0)]

end Root

/-! ## Part H. The parameters of eq (params) -/

section Params

open XorFG.Potential Matrix

/-- `B = 2^21 d r³`. -/
def Bpar (d r : ℕ) : ℕ := 2 ^ 21 * d * r ^ 3
/-- `M = 2^31 r³`. -/
def Mpar (r : ℕ) : ℝ := 2 ^ 31 * (r : ℝ) ^ 3
/-- `L = 8M`. -/
def Lpar (r : ℕ) : ℝ := 8 * Mpar r
/-- `H = 1024 r²`. -/
def Hpar (r : ℕ) : ℕ := 1024 * r ^ 2
/-- `δ = 2^{-H}`. -/
def deltaPar (r : ℕ) : ℝ := (1 / 2 : ℝ) ^ Hpar r

variable {d r : ℕ}

lemma one_le_Bpar (hd : 1 ≤ d) (hr : 4 ≤ r) : 1 ≤ Bpar d r := by
  unfold Bpar
  have : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ 2 ^ 21 := Nat.one_le_two_pow
  calc 1 = 1 * 1 * 1 := by norm_num
    _ ≤ 2 ^ 21 * d * r ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul h2 hd) this

lemma one_le_Hpar (hr : 4 ≤ r) : 1 ≤ Hpar r := by
  unfold Hpar; have : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega); omega

lemma Hpar_le_Bpar (hd : 1 ≤ d) (hr : 4 ≤ r) : Hpar r ≤ Bpar d r := by
  unfold Hpar Bpar
  have h1 : r ^ 2 ≤ r ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 1024 * r ^ 3 ≤ 2 ^ 21 * r ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  have h3 : 2 ^ 21 * r ^ 3 ≤ 2 ^ 21 * d * r ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hd)
  calc 1024 * r ^ 2 ≤ 1024 * r ^ 3 := Nat.mul_le_mul_left _ h1
    _ ≤ _ := h2.trans h3

lemma one_le_Lpar (hr : 4 ≤ r) : 1 ≤ Lpar r := by
  unfold Lpar Mpar
  have : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  nlinarith

lemma eight_Hpar_le_Mpar (hr : 4 ≤ r) : 8 * (Hpar r : ℝ) ≤ Mpar r := by
  unfold Hpar Mpar
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  push_cast
  have : (0 : ℝ) ≤ (r : ℝ) ^ 2 := sq_nonneg _
  nlinarith

lemma one_le_sParam {k B : ℕ} (hB : 1 ≤ B) : 1 ≤ sParam k B := by
  unfold sParam
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have : 1 ≤ Real.sqrt (2 * (B : ℝ)) := by
    rw [Real.one_le_sqrt]; linarith
  have : 1 ≤ Real.sqrt (2 * (B : ℝ)) ^ (k - 2) := one_le_pow₀ this
  linarith

/-- The root condition `(2H-1)^{k-1} ≤ 2H s²` from `H ≤ B` (the paper's `2B > 2H`). -/
lemma root_param_cond {k H B : ℕ} (hk : 2 ≤ k) (hH : 1 ≤ H) (hHB : H ≤ B) :
    (2 * (H : ℝ) - 1) ^ (k - 1) ≤ 2 * H * sParam k B ^ 2 := by
  rw [sParam_sq]
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHB' : (H : ℝ) ≤ B := by exact_mod_cast hHB
  have h1 : (2 * (H : ℝ) - 1) ^ (k - 1) ≤ (2 * H) ^ (k - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : (2 * (H : ℝ)) ^ (k - 1) = 2 * H * (2 * H) ^ (k - 2) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
  have h3 : (2 * (H : ℝ)) ^ (k - 2) ≤ (2 * B) ^ (k - 2) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h4 : 0 ≤ (2 * (B : ℝ)) ^ (k - 2) := by positivity
  calc (2 * (H : ℝ) - 1) ^ (k - 1) ≤ 2 * H * (2 * H) ^ (k - 2) := h2 ▸ h1
    _ ≤ 2 * H * (2 * B) ^ (k - 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ 2 * H * (65536 * (2 * B) ^ (k - 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith

variable {n k : ℕ} {I J0 : Finset (Fin n)}

/-- eq (proj) at the parameters of eq (params). -/
theorem proj_bound_params (hk : 2 ≤ k) (hd : 1 ≤ d) (hr : 4 ≤ r) {S : Finset (Cube n)}
    (hS : S.Nonempty) (hJ : info S ≤ 4 * Bpar d r)
    (K : Submodule ℝ (EuclideanSpace ℝ (DIdx n k J0))) (hK : Module.finrank ℝ K ≤ Bpar d r) :
    avgOn S (fun x => ‖K.starProjection (Dvec k J0 (sParam k (Bpar d r)) x)‖ ^ 2) ≤ Bpar d r ∧
      ‖vavg S (Dvec k J0 (sParam k (Bpar d r)))‖ ^ 2 ≤ Bpar d r :=
  ⟨proj_bound hk (one_le_Bpar hd hr) hS hJ K hK, mean_D_bound hk (one_le_Bpar hd hr) hS hJ⟩

/-- eq (phi-bound) and eq (F-pot) at the parameters of eq (params). -/
theorem potential_bounds_params (hk : 2 ≤ k) (hIJ : Disjoint I J0) (hd : 1 ≤ d) (hr : 4 ≤ r)
    {SA SB : Finset (Cube n)} (hSA : SA.Nonempty) (hSB : SB.Nonempty)
    (hJ : info SA + info SB ≤ 4 * Bpar d r) :
    matPot (Lpar r) (C0mat k I J0 (sParam k (Bpar d r)) SA) ≤ 14 * Lpar r * Bpar d r ∧
    (let F : ℝ := (matPot (Lpar r) (C0mat k I J0 (sParam k (Bpar d r)) SA) +
        matPot (Lpar r) (C0mat k I J0 (sParam k (Bpar d r)) SB)) / Lpar r
      + 2 * ‖vavg SA (Avec I)‖ ^ 2 + 2 * ‖vavg SA (Dvec k J0 (sParam k (Bpar d r)))‖ ^ 2
      + 2 * ‖vavg SB (Avec I)‖ ^ 2 + 2 * ‖vavg SB (Dvec k J0 (sParam k (Bpar d r)))‖ ^ 2
    0 ≤ F ∧ F ≤ 64 * (Bpar d r : ℝ)) := by
  have hB := one_le_Bpar hd hr
  have hL := one_le_Lpar hr
  have hJA : info SA ≤ 4 * Bpar d r := by linarith [info_nonneg hSB]
  exact ⟨(phi_bound hk hIJ hB hL hSA hJA).2, F_bound hk hIJ hB hL hSA hSB hJ⟩

/-- **Root cleanliness at the parameters of eq (params)**: linear cleanliness with threshold `M`
(for every event of mass `≥ δ`) and the centered variance bound `≤ 16 L²`. -/
theorem root_clean_params (hk : 2 ≤ k) (hIJ : Disjoint I J0) (hd : 1 ≤ d) (hr : 4 ≤ r) :
    (∀ Ev : Finset (Cube n), Ev.Nonempty → deltaPar r ≤ Ev.card / 2 ^ n →
      ‖vavg Ev (Avec I) - vavg univ (Avec I)‖ ^ 2 +
        ‖vavg Ev (Dvec k J0 (sParam k (Bpar d r))) - vavg univ (Dvec k J0 (sParam k (Bpar d r)))‖ ^ 2
        ≤ Mpar r) ∧
    (∀ G : Matrix (Fin n) (DIdx n k J0) ℝ, ∑ i, ∑ j, G i j ^ 2 = 1 →
      let Y0 : Cube n → ℝ := fun x => frobInner G (vecMulVec
        (fun i => (Avec I x - vavg univ (Avec I)) i)
        (fun j => (Dvec k J0 (sParam k (Bpar d r)) x - vavg univ (Dvec k J0 (sParam k (Bpar d r)))) j))
      avg (fun x => (Y0 x - avg Y0) ^ 2) ≤ 16 * Lpar r ^ 2) := by
  have hB := one_le_Bpar hd hr
  have hH := one_le_Hpar hr
  have hs1 := one_le_sParam (k := k) hB
  have hs0 : 0 < sParam k (Bpar d r) := by linarith
  refine ⟨fun Ev hEv hmass => ?_, fun G hG => ?_⟩
  · have := root_linear_clean (I := I) (J0 := J0) hk hH hs0
      (root_param_cond hk hH (Hpar_le_Bpar hd hr)) hEv hmass
    exact this.trans (eight_Hpar_le_Mpar hr)
  · intro Y0
    have h := root_clean_var (I := I) hk hIJ hs0 G hG
    refine h.trans ?_
    have hL := one_le_Lpar hr
    have : 1 / sParam k (Bpar d r) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    nlinarith

end Params

end XorFG.Hypercube

#print axioms XorFG.Hypercube.bonami
#print axioms XorFG.Hypercube.bonami_norm
#print axioms XorFG.Hypercube.bonami_wN
#print axioms XorFG.Hypercube.mean_event_sq
#print axioms XorFG.Hypercube.exists_net
#print axioms XorFG.Hypercube.exists_net_submodule
#print axioms XorFG.Hypercube.proj_bound_of
#print axioms XorFG.Hypercube.proj_bound
#print axioms XorFG.Hypercube.mean_D_bound
#print axioms XorFG.Hypercube.slice_mean_bound
#print axioms XorFG.Hypercube.slice_entropy
#print axioms XorFG.Hypercube.slice_bound
#print axioms XorFG.Hypercube.matPot_crossCov_le
#print axioms XorFG.Hypercube.phi_bound
#print axioms XorFG.Hypercube.F_bound
#print axioms XorFG.Hypercube.root_linear_clean
#print axioms XorFG.Hypercube.root_clean_var
#print axioms XorFG.Hypercube.proj_bound_params
#print axioms XorFG.Hypercube.potential_bounds_params
#print axioms XorFG.Hypercube.root_clean_params
