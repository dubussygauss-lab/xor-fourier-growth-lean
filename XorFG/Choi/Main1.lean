import XorFG.Choi.Moment
import XorFG.Choi.Lemma5
import XorFG.Choi.Split

/-!
# Choi, Theorem 1, assembly part 1: real moments, Hölder, and the exponents `p_r` (eq. (24))

Blueprint section 4.7. Source: K. Choi, Zenodo 10.5281/zenodo.25145088, Section 6.

* `rmom P p f = (E |f|^p)^{1/p}` with a real exponent, and its calculus:
  `rmom_nonneg`, `rmom_rpow`, `rmom_le_of`, `rmom_mono`, `rmom_const_mul`, `rmom_const`,
  Minkowski `rmom_add_le`, monotonicity in the exponent `rmom_mono_exp`,
  `rmom_rpow_fun` (`‖f^s‖_a = ‖f‖_{as}^s`).
* Hölder: `main_holder_gen` (weighted, any number of factors), `rmom_holder_copies`
  (`E ∏_{b ∈ β} |f_b| ≤ ∏_b ‖f_b‖_{|β|}`), `rmom_holder_pair` (`1/p = 1/q₁ + 1/q₂`).
* `ppar_props`: eq. (24) and the facts `r p_r ≤ h`, `p_r ≥ 4kΛ`, `p_r` even, proved in general.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

/-! ## 1. Real-exponent moments -/

/-- `‖f‖_p = (E |f|^p)^{1/p}` with a real exponent. -/
def rmom {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (p : ℝ) (f : Ω → ℝ) : ℝ :=
  (E P (fun ω => |f ω| ^ p)) ^ p⁻¹

section RMom

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

lemma main_E_abs_rpow_nonneg (p : ℝ) (f : Ω → ℝ) : 0 ≤ E P (fun ω => |f ω| ^ p) :=
  E_nonneg P fun _ => Real.rpow_nonneg (abs_nonneg _) _

theorem rmom_nonneg (p : ℝ) (f : Ω → ℝ) : 0 ≤ rmom P p f :=
  Real.rpow_nonneg (main_E_abs_rpow_nonneg P p f) _

theorem rmom_rpow {p : ℝ} (hp : 0 < p) (f : Ω → ℝ) :
    rmom P p f ^ p = E P (fun ω => |f ω| ^ p) :=
  Real.rpow_inv_rpow (main_E_abs_rpow_nonneg P p f) hp.ne'

theorem rmom_le_of {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : E P (fun ω => |f ω| ^ p) ≤ c ^ p) : rmom P p f ≤ c := by
  unfold rmom
  calc (E P (fun ω => |f ω| ^ p)) ^ p⁻¹ ≤ (c ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow (main_E_abs_rpow_nonneg P p f) h (inv_nonneg.2 hp.le)
    _ = c := Real.rpow_rpow_inv hc hp.ne'

theorem rmom_mono {p : ℝ} (hp : 0 ≤ p) {f g : Ω → ℝ} (h : ∀ ω, |f ω| ≤ |g ω|) :
    rmom P p f ≤ rmom P p g :=
  Real.rpow_le_rpow (main_E_abs_rpow_nonneg P p f)
    (E_mono P fun ω => Real.rpow_le_rpow (abs_nonneg _) (h ω) hp) (inv_nonneg.2 hp)

theorem rmom_const_mul {p : ℝ} (hp : 0 < p) (c : ℝ) (f : Ω → ℝ) :
    rmom P p (fun ω => c * f ω) = |c| * rmom P p f := by
  unfold rmom
  have h1 : (fun ω => |c * f ω| ^ p) = fun ω => |c| ^ p * |f ω| ^ p := by
    funext ω; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [h1, E_mul_left, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
    (main_E_abs_rpow_nonneg P p f), Real.rpow_rpow_inv (abs_nonneg _) hp.ne']

theorem rmom_const {p : ℝ} (hp : 0 < p) (c : ℝ) : rmom P p (fun _ => c) = |c| := by
  unfold rmom
  rw [E_const, Real.rpow_rpow_inv (abs_nonneg _) hp.ne']

lemma main_E_abs_rpow_eq {p : ℝ} (hp : 0 < p) (f : Ω → ℝ) :
    E P (fun ω => |f ω| ^ p) = ∑ ω, |P.μ ω ^ p⁻¹ * f ω| ^ p := by
  rw [E_real]
  refine sum_congr rfl fun ω _ => ?_
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (P.nonneg ω) _),
    Real.mul_rpow (Real.rpow_nonneg (P.nonneg ω) _) (abs_nonneg _),
    Real.rpow_inv_rpow (P.nonneg ω) hp.ne']

/-- Minkowski's inequality. -/
theorem rmom_add_le {p : ℝ} (hp : 1 ≤ p) (f g : Ω → ℝ) :
    rmom P p (fun ω => f ω + g ω) ≤ rmom P p f + rmom P p g := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  unfold rmom
  rw [main_E_abs_rpow_eq P hp0, main_E_abs_rpow_eq P hp0, main_E_abs_rpow_eq P hp0]
  have := Real.Lp_add_le univ (fun ω => P.μ ω ^ p⁻¹ * f ω) (fun ω => P.μ ω ^ p⁻¹ * g ω) hp
  simp only [one_div] at this
  simpa only [mul_add] using this

/-- Monotonicity of `‖f‖_a` in the exponent (Jensen). -/
theorem rmom_mono_exp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (f : Ω → ℝ) :
    rmom P a f ≤ rmom P b f := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hba : 1 ≤ b / a := by rw [le_div_iff₀ ha, one_mul]; exact hab
  have hJ := jensen_E P (convexOn_rpow hba) (f := fun ω => |f ω| ^ a)
    (fun ω => Set.mem_Ici.2 (Real.rpow_nonneg (abs_nonneg _) _))
  have h2 : (fun ω => (|f ω| ^ a) ^ (b / a)) = fun ω => |f ω| ^ b := by
    funext ω
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ ha.ne']
  rw [h2] at hJ
  unfold rmom
  have hX := main_E_abs_rpow_nonneg P a f
  calc (E P (fun ω => |f ω| ^ a)) ^ a⁻¹
      = ((E P (fun ω => |f ω| ^ a)) ^ (b / a)) ^ b⁻¹ := by
        rw [← Real.rpow_mul hX]; congr 1; field_simp
    _ ≤ (E P (fun ω => |f ω| ^ b)) ^ b⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hX _) hJ (inv_nonneg.2 hb.le)

/-- `‖f^s‖_a = ‖f‖_{as}^s` for `f ≥ 0`. -/
theorem rmom_rpow_fun {a s : ℝ} (ha : 0 < a) (hs : 0 < s) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    rmom P a (fun ω => f ω ^ s) = rmom P (a * s) f ^ s := by
  unfold rmom
  have h1 : (fun ω => |f ω ^ s| ^ a) = fun ω => |f ω| ^ (a * s) := by
    funext ω
    rw [abs_of_nonneg (Real.rpow_nonneg (hf ω) _), abs_of_nonneg (hf ω), ← Real.rpow_mul (hf ω),
      mul_comm s a]
  rw [h1, ← Real.rpow_mul (main_E_abs_rpow_nonneg P _ f)]
  congr 1
  field_simp

lemma main_E_eq_zero_of_nonneg {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) (h0 : E P g = 0) (ω : Ω) :
    g ω = 0 := by
  rw [E_real] at h0
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => mul_nonneg (P.nonneg ω) (hg ω))).1 h0 ω
    (mem_univ ω)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (P.pos ω).ne'
  · exact h

/-- Weighted Hölder inequality (from weighted AM–GM). -/
theorem main_holder_gen {β : Type*} (s : Finset β) (θ : β → ℝ) (hθ : ∀ i ∈ s, 0 < θ i)
    (hθ1 : ∑ i ∈ s, θ i = 1) (F : β → Ω → ℝ) (hF : ∀ i ω, 0 ≤ F i ω) :
    E P (fun ω => ∏ i ∈ s, F i ω ^ θ i) ≤ ∏ i ∈ s, (E P (F i)) ^ θ i := by
  have hm0 : ∀ i, 0 ≤ E P (F i) := fun i => E_nonneg P (hF i)
  have hR : 0 ≤ ∏ i ∈ s, (E P (F i)) ^ θ i :=
    prod_nonneg fun i _ => Real.rpow_nonneg (hm0 i) _
  by_cases hz : ∃ i ∈ s, E P (F i) = 0
  · obtain ⟨i, hi, h0⟩ := hz
    have hF0 := main_E_eq_zero_of_nonneg P (hF i) h0
    have : (fun ω => ∏ i ∈ s, F i ω ^ θ i) = fun _ => 0 := by
      funext ω
      refine prod_eq_zero hi ?_
      rw [hF0 ω, Real.zero_rpow (hθ i hi).ne']
    rw [this, E_zero]
    exact hR
  · push Not at hz
    have hm : ∀ i ∈ s, 0 < E P (F i) := fun i hi => lt_of_le_of_ne (hm0 i) (hz i hi).symm
    have hRpos : 0 < ∏ i ∈ s, (E P (F i)) ^ θ i :=
      prod_pos fun i hi => Real.rpow_pos_of_pos (hm i hi) _
    have hpt : ∀ ω, ∏ i ∈ s, F i ω ^ θ i
        ≤ (∏ i ∈ s, (E P (F i)) ^ θ i) * ∑ i ∈ s, θ i * (F i ω / E P (F i)) := by
      intro ω
      have hg := Real.geom_mean_le_arith_mean_weighted s θ (fun i => F i ω / E P (F i))
        (fun i hi => (hθ i hi).le) hθ1 (fun i hi => div_nonneg (hF i ω) (hm i hi).le)
      have he : ∏ i ∈ s, (F i ω / E P (F i)) ^ θ i
          = (∏ i ∈ s, F i ω ^ θ i) / ∏ i ∈ s, (E P (F i)) ^ θ i := by
        rw [← prod_div_distrib]
        refine prod_congr rfl fun i hi => ?_
        rw [Real.div_rpow (hF i ω) (hm i hi).le]
      rw [he, div_le_iff₀ hRpos] at hg
      linarith [mul_comm (∏ i ∈ s, (E P (F i)) ^ θ i) (∑ i ∈ s, θ i * (F i ω / E P (F i)))]
    calc E P (fun ω => ∏ i ∈ s, F i ω ^ θ i)
        ≤ E P (fun ω => (∏ i ∈ s, (E P (F i)) ^ θ i) * ∑ i ∈ s, θ i * (F i ω / E P (F i))) :=
          E_mono P hpt
      _ = (∏ i ∈ s, (E P (F i)) ^ θ i) * ∑ i ∈ s, θ i * (E P (F i) / E P (F i)) := by
          rw [E_mul_left, E_sum]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [E_mul_left]
          congr 1
          simp only [div_eq_mul_inv]
          rw [show (fun ω => F i ω * (E P (F i))⁻¹) = fun ω => (E P (F i))⁻¹ * F i ω from
            funext fun ω => mul_comm _ _, E_mul_left, mul_comm]
      _ = ∏ i ∈ s, (E P (F i)) ^ θ i := by
          rw [sum_congr rfl fun i hi => by rw [div_self (hm i hi).ne', mul_one], hθ1, mul_one]

/-- Hölder over `|β|` copies with the common exponent `|β|`. -/
theorem rmom_holder_copies {β : Type*} [Fintype β] (hβ : Fintype.card β ≠ 0) (f : β → Ω → ℝ) :
    E P (fun ω => ∏ b, |f b ω|) ≤ ∏ b, rmom P (Fintype.card β) (f b) := by
  set m : ℝ := ((Fintype.card β : ℕ) : ℝ) with hmdef
  have hm : 0 < m := by rw [hmdef]; exact_mod_cast Nat.pos_of_ne_zero hβ
  have h := main_holder_gen P univ (fun _ => m⁻¹) (fun _ _ => inv_pos.2 hm)
    (by rw [sum_const, card_univ, nsmul_eq_mul, ← hmdef, mul_inv_cancel₀ hm.ne'])
    (fun b ω => |f b ω| ^ m) (fun b ω => Real.rpow_nonneg (abs_nonneg _) _)
  simp only [Real.rpow_rpow_inv (abs_nonneg _) hm.ne'] at h
  exact h

/-- Hölder with `1/p = 1/q₁ + 1/q₂`. -/
theorem rmom_holder_pair {p q1 q2 : ℝ} (hp : 0 < p) (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hpq : p⁻¹ = q1⁻¹ + q2⁻¹) (f g : Ω → ℝ) :
    rmom P p (fun ω => f ω * g ω) ≤ rmom P q1 f * rmom P q2 g := by
  have h := main_holder_gen P (univ : Finset (Fin 2)) ![p / q1, p / q2]
    (by intro i _; fin_cases i <;> simp <;> positivity)
    (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have : p / q1 + p / q2 = p * (q1⁻¹ + q2⁻¹) := by ring
      rw [this, ← hpq, mul_inv_cancel₀ hp.ne'])
    ![fun ω => |f ω| ^ q1, fun ω => |g ω| ^ q2]
    (by intro i ω; fin_cases i <;> simp <;> positivity)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  have hc : 0 ≤ rmom P q1 f * rmom P q2 g := mul_nonneg (rmom_nonneg P _ _) (rmom_nonneg P _ _)
  refine rmom_le_of P hp hc ?_
  have hl : (fun ω => |f ω * g ω| ^ p) =
      fun ω => (|f ω| ^ q1) ^ (p / q1) * (|g ω| ^ q2) ^ (p / q2) := by
    funext ω
    rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ hq1.ne', mul_div_cancel₀ _ hq2.ne', abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [hl, Real.mul_rpow (rmom_nonneg P _ _) (rmom_nonneg P _ _)]
  refine h.trans (le_of_eq ?_)
  unfold rmom
  rw [← Real.rpow_mul (main_E_abs_rpow_nonneg P _ _), ← Real.rpow_mul (main_E_abs_rpow_nonneg P _ _)]
  congr 2 <;> field_simp

/-- `E |f| ≤ ‖f‖_p` for `p ≥ 1`. -/
theorem main_E_abs_le_rmom {p : ℝ} (hp : 1 ≤ p) (f : Ω → ℝ) :
    E P (fun ω => |f ω|) ≤ rmom P p f := by
  have h := rmom_mono_exp P one_pos hp f
  unfold rmom at h ⊢
  simpa only [Real.rpow_one, inv_one] using h

/-! ## 1b. From an exponential tail to moments -/

lemma main_exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2)
  nlinarith

/-- A discrete layer cake: `Pr(X > m) ≤ e^{-m}` for all natural `m` gives `E e^{X/2} ≤ 3`. -/
theorem main_exp_half_le {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    (htail : ∀ m : ℕ, ∑ ω, P.μ ω * (if (m : ℝ) < X ω then 1 else 0) ≤ Real.exp (-m)) :
    E P (fun ω => Real.exp (X ω / 2)) ≤ 3 := by
  set N : ℕ := ∑ ω, ⌈X ω⌉₊
  set d : ℕ → ℝ := fun m => Real.exp (((m : ℝ) + 1) / 2) - Real.exp ((m : ℝ) / 2) with hd
  have hd0 : ∀ m, 0 ≤ d m := fun m => by
    simp only [hd]; rw [sub_nonneg]; exact Real.exp_le_exp.2 (by linarith)
  have hpt : ∀ ω, Real.exp (X ω / 2) ≤
      1 + ∑ m ∈ range N, (if (m : ℝ) < X ω then 1 else 0) * d m := by
    intro ω
    set K := ⌈X ω⌉₊
    have hKN : K ≤ N := single_le_sum (f := fun ω => ⌈X ω⌉₊) (fun _ _ => Nat.zero_le _) (mem_univ ω)
    have hs : ∑ m ∈ range N, (if (m : ℝ) < X ω then 1 else 0) * d m = ∑ m ∈ range K, d m := by
      have : ∀ m ∈ range N, (if (m : ℝ) < X ω then (1 : ℝ) else 0) * d m =
          if m < K then d m else 0 := by
        intro m _
        by_cases h : (m : ℝ) < X ω
        · rw [if_pos h, if_pos (Nat.lt_ceil.2 h), one_mul]
        · rw [if_neg h, if_neg (fun h' => h (Nat.lt_ceil.1 h')), zero_mul]
      rw [sum_congr rfl this, ← sum_filter]
      congr 1
      ext m
      simp only [mem_filter, mem_range]
      omega
    rw [hs]
    have htel := Finset.sum_range_sub (fun m : ℕ => Real.exp ((m : ℝ) / 2)) K
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, Real.exp_zero] at htel
    rw [show ∑ m ∈ range K, d m = Real.exp ((K : ℝ) / 2) - 1 from htel]
    have : X ω ≤ K := Nat.le_ceil _
    linarith [Real.exp_le_exp.2 (show X ω / 2 ≤ (K : ℝ) / 2 by linarith)]
  set r : ℝ := Real.exp (-(1 / 2))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]; exact Real.exp_lt_exp.2 (by norm_num)
  have hdm : ∀ m : ℕ, d m * Real.exp (-m) = (Real.exp (1 / 2) - 1) * r ^ m := by
    intro m
    simp only [hd]
    rw [← Real.exp_natCast_mul, sub_mul, ← Real.exp_add, ← Real.exp_add, sub_mul, one_mul,
      ← Real.exp_add]
    congr 1 <;> congr 1 <;> ring
  calc E P (fun ω => Real.exp (X ω / 2))
      ≤ E P (fun ω => 1 + ∑ m ∈ range N, (if (m : ℝ) < X ω then 1 else 0) * d m) := E_mono P hpt
    _ = 1 + ∑ m ∈ range N, d m * ∑ ω, P.μ ω * (if (m : ℝ) < X ω then 1 else 0) := by
        rw [E_real]
        simp only [mul_add, mul_one, sum_add_distrib, P.sum_one, mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun m _ => sum_congr rfl fun ω _ => by ring
    _ ≤ 1 + ∑ m ∈ range N, d m * Real.exp (-m) := by
        gcongr with m _
        · exact hd0 m
        · exact htail m
    _ = 1 + (Real.exp (1 / 2) - 1) * ∑ m ∈ range N, r ^ m := by
        rw [mul_sum]; simp only [hdm]
    _ ≤ 3 := by
        have hg := mul_neg_geom_sum r N
        have hrN : 0 ≤ r ^ N := pow_nonneg hr0.le N
        have he : Real.exp (1 / 2) - 1 = Real.exp (1 / 2) * (1 - r) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; norm_num
        rw [he, mul_assoc, hg]
        have := main_exp_half_lt_two
        have h5 := Real.exp_pos (1 / 2)
        nlinarith

/-- An exponential tail gives `‖X‖_q ≤ 6q`. -/
theorem rmom_le_of_tail {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    (htail : ∀ m : ℕ, ∑ ω, P.μ ω * (if (m : ℝ) < X ω then 1 else 0) ≤ Real.exp (-m))
    {q : ℝ} (hq : 1 ≤ q) : rmom P q X ≤ 6 * q := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  refine rmom_le_of P hq0 (by positivity) ?_
  have hpt : ∀ ω, |X ω| ^ q ≤ (2 * q) ^ q * Real.exp (X ω / 2) := by
    intro ω
    rw [abs_of_nonneg (hX ω)]
    rcases (hX ω).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hq0.ne']; positivity
    · have hy : 0 < X ω / (2 * q) := by positivity
      have hsplit : X ω ^ q = (2 * q) ^ q * (X ω / (2 * q)) ^ q := by
        rw [← Real.mul_rpow (by positivity) hy.le, mul_div_cancel₀ _ (by positivity)]
      rw [hsplit]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_def_of_pos hy]
      refine Real.exp_le_exp.2 ?_
      have hl := Real.log_le_sub_one_of_pos hy
      have : Real.log (X ω / (2 * q)) * q ≤ (X ω / (2 * q)) * q :=
        mul_le_mul_of_nonneg_right (by linarith) hq0.le
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hq0.ne'] at this
      linarith
  calc E P (fun ω => |X ω| ^ q) ≤ E P (fun ω => (2 * q) ^ q * Real.exp (X ω / 2)) := E_mono P hpt
    _ = (2 * q) ^ q * E P (fun ω => Real.exp (X ω / 2)) := E_mul_left _ _ _
    _ ≤ (2 * q) ^ q * 3 := mul_le_mul_of_nonneg_left (main_exp_half_le P hX htail) (by positivity)
    _ ≤ (2 * q) ^ q * 3 ^ q := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num) hq
        rwa [Real.rpow_one] at this
    _ = (6 * q) ^ q := by
        rw [← Real.mul_rpow (by positivity) (by norm_num)]; ring_nf

end RMom

/-! ## 2. The exponents `p_r`, eq. (24) -/

lemma main_Lam_ge {n : ℕ} (hn : 1 ≤ n) : (0.6931471803 : ℝ) < Lam n := by
  unfold Lam
  refine lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) ?_)
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma main_Lam_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Lam n := lt_trans (by norm_num) (main_Lam_ge hn)

lemma main_R_ge {n k : ℕ} : 8 * (k : ℝ) ^ 2 * Lam n ≤ Rpar n k := Nat.le_ceil _

/-- The facts of eq. (24): `r p_r ≤ h`, `p_r ≥ 4kΛ`, `p_r` even, and
`1/p_r − 1/p_{r−t} ≥ t/(8R)` (with `1/p_0 = 0`). Proved in general. -/
theorem ppar_props {n : ℕ} {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {r t : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    (ht : 1 ≤ t) (htr : t ≤ r) :
    r * ppar n k r ≤ hpar n k ∧ 4 * (k : ℝ) * Lam n ≤ ppar n k r ∧ Even (ppar n k r) ∧
      (t : ℝ) / (8 * Rpar n k) ≤
        1 / (ppar n k r : ℝ) - (if t = r then 0 else 1 / (ppar n k (r - t) : ℝ)) := by
  have hΛ := main_Lam_ge (le_trans hk hkn)
  have hR := main_R_ge (n := n) (k := k)
  set R := Rpar n k with hRdef
  set Λ := Lam n
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrk' : (r : ℝ) ≤ k := by exact_mod_cast hrk
  have hRk : 5.5 * (k : ℝ) ^ 2 ≤ R := by nlinarith
  -- general lower bound on `R / s` for `1 ≤ s ≤ k`
  have hq : ∀ s : ℕ, 1 ≤ s → s ≤ k →
      (R : ℝ) < s * (((R / s : ℕ) : ℝ) + 1) ∧ (s : ℝ) * ((R / s : ℕ) : ℝ) ≤ R := by
    intro s hs _
    have h1 := Nat.lt_mul_div_succ R (b := s) hs
    have h2 := Nat.mul_div_le R s
    constructor
    · exact_mod_cast h1
    · exact_mod_cast h2
  have hpr : 4 * (k : ℝ) * Λ ≤ ppar n k r := by
    obtain ⟨h1, -⟩ := hq r hr hrk
    unfold ppar
    push_cast
    set a : ℝ := ((R / r : ℕ) : ℝ)
    have ha0 : 0 ≤ a := Nat.cast_nonneg _
    -- `k (a + 1) ≥ r (a + 1) > R ≥ 8 k² Λ`
    have h3 : (k : ℝ) * (a + 1) > 8 * (k : ℝ) ^ 2 * Λ := by nlinarith
    have h4 : a + 1 > 8 * k * Λ := by
      by_contra hc
      push Not at hc
      nlinarith
    nlinarith
  refine ⟨?_, hpr, ?_, ?_⟩
  · unfold ppar hpar
    rw [← hRdef]
    have := Nat.mul_div_le R r
    calc r * (2 * (R / r)) = 2 * (r * (R / r)) := by ring
      _ ≤ 2 * R := Nat.mul_le_mul_left 2 this
  · unfold ppar; exact even_two_mul _
  · have hRpos : (0 : ℝ) < R := by nlinarith
    have hppos : (0 : ℝ) < ppar n k r := lt_of_lt_of_le (by positivity) hpr
    obtain ⟨-, hra⟩ := hq r hr hrk
    have hpe : (ppar n k r : ℝ) = 2 * ((R / r : ℕ) : ℝ) := by unfold ppar; push_cast; rfl
    set a : ℝ := ((R / r : ℕ) : ℝ) with ha
    have ha0 : 0 < a := by linarith
    split_ifs with htr'
    · subst htr'
      rw [sub_zero, hpe, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · have hts : 1 ≤ r - t := by omega
      have hsk : r - t ≤ k := by omega
      obtain ⟨hsb, -⟩ := hq (r - t) hts hsk
      have hps : (ppar n k (r - t) : ℝ) = 2 * ((R / (r - t) : ℕ) : ℝ) := by
        unfold ppar; push_cast; rfl
      set b : ℝ := ((R / (r - t) : ℕ) : ℝ) with hb
      set s : ℝ := ((r - t : ℕ) : ℝ) with hs
      have hs1 : (1 : ℝ) ≤ s := by rw [hs]; exact_mod_cast hts
      have hsk' : s ≤ k := by rw [hs]; exact_mod_cast hsk
      have hrs : (r : ℝ) = s + t := by rw [hs]; push_cast [Nat.cast_sub htr]; ring
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      -- `3 b > 4 s` from `s (b + 1) > R ≥ 5.5 k²`
      have h3b : 4 * s < 3 * b := by
        have : 3 * (R - s) ≥ 4 * s ^ 2 := by nlinarith
        nlinarith
      have hb0 : 0 < b := by linarith
      have hkey : b * (3 * t + 4 * s) ≥ 4 * R := by nlinarith
      rw [hpe, hps]
      have hgoal : t / (8 * R) ≤ 1 / (2 * a) - 1 / (2 * b) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        -- `r (4 R b − 4 R a − t a b) ≥ R (b (3 t + 4 s) − 4 R) ≥ 0`
        have hra' : r * a ≤ R := hra
        have hm : (r : ℝ) * a * (4 * R + t * b) ≤ R * (4 * R + t * b) :=
          mul_le_mul_of_nonneg_right hra' (by positivity)
        have hpos : 0 ≤ (r : ℝ) * (4 * R * b - 4 * R * a - t * a * b) := by
          rw [hrs] at hm ⊢; nlinarith
        have : 0 ≤ 4 * R * b - 4 * R * a - t * a * b := by
          by_contra hc; push Not at hc; nlinarith
        nlinarith
      exact hgoal

end XorFG.Choi

#print axioms XorFG.Choi.rmom_add_le
#print axioms XorFG.Choi.rmom_mono_exp
#print axioms XorFG.Choi.rmom_holder_copies
#print axioms XorFG.Choi.rmom_holder_pair
#print axioms XorFG.Choi.ppar_props
