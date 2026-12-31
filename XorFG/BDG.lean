import XorFG.Hyp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Doob's maximal inequality and the BDG pair of Lemma 5.1

Proofs of the named hypotheses `XorFG.Hyp.Doob`, `XorFG.Hyp.BDGvec`, `XorFG.Hyp.BDGscalar`
on finite probability spaces (Lemma 5.1 of Correia and the Doob inequality used in its proof).

Main results
* `doob : XorFG.Hyp.Doob`, via `doob_mom` (`‖X_*‖_{k+1} ≤ (k+1)/k ‖‖X_T‖‖_{k+1}`).
  Route: the pathwise identity `doob_path` (discrete form of the stopping argument),
  the submartingale property `E_mul_norm_le`, and Hölder `holder_pow`.
* `bdg_vec : XorFG.Hyp.BDGvec`, via `bdg_vec_mom`. Route: `vec_path`
  (`Q_T^j ≤ j ∑ h_t Q_t^{j-1}` split at `h_t ≤ Q_t / j`), conditional centering
  `E_mul_norm_sq_incr`, summation by parts `abel_le`, Hölder, and `vec_endgame` (`x > 8 j y`
  is contradictory).
* `bdg_scalar : XorFG.Hyp.BDGscalar`, via `bdg_scalar_mom`. Route: second-order Taylor bound
  `taylor_pow` / `scalar_path`, Doob at `z = 2j`, Hölder. The proof gives the sharper
  constant `6 j^2`, which is then relaxed to the stated `16 j^2`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace

namespace XorFG.BDG

open XorFG.Prob

/-! ## Elementary real inequalities -/

/-- Tangent-line (Young) inequality: `(k+1) a b^k ≤ a^(k+1) + k b^(k+1)` for `a, b ≥ 0`. -/
theorem young_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (k + 1) * a * b ^ k ≤ a ^ (k + 1) + k * b ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have key : a ^ (k + 1 + 1) + ((k + 1 : ℕ) : ℝ) * b ^ (k + 1 + 1)
        - ((k + 1 : ℕ) + 1) * a * b ^ (k + 1)
        = a * (a ^ (k + 1) + k * b ^ (k + 1) - (k + 1) * a * b ^ k)
          + (k + 1) * b ^ k * (a - b) ^ 2 := by
      push_cast; ring
    have h1 : 0 ≤ a * (a ^ (k + 1) + k * b ^ (k + 1) - (k + 1) * a * b ^ k) :=
      mul_nonneg ha (by linarith)
    have h2 : 0 ≤ (k + 1) * b ^ k * (a - b) ^ 2 := by positivity
    linarith

/-- `a^(k+1) - b^(k+1) ≤ (k+1) (a - b) a^k` for `0 ≤ b`, `0 ≤ a`. -/
theorem pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    a ^ (k + 1) - b ^ (k + 1) ≤ (k + 1) * (a - b) * a ^ k := by
  have := young_pow hb ha k
  have e : a ^ (k + 1) = a ^ k * a := pow_succ a k
  nlinarith

/-- `(1 + 1/n)^n ≤ 3`. -/
theorem one_add_inv_pow_le_three {n : ℕ} (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n ≤ 3 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / n) := by
    linarith [Real.add_one_le_exp (1 / (n : ℝ))]
  calc (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (1 / n) ^ n := pow_le_pow_left₀ (by positivity) h1 n
    _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
    _ ≤ 3 := by linarith [Real.exp_one_lt_three]

/-- If `k h ≤ b`, then `(b + h)^k ≤ 3 b^k`. -/
theorem add_pow_le_three {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) {k : ℕ} (hk : 1 ≤ k)
    (hkh : k * h ≤ b) : (b + h) ^ k ≤ 3 * b ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : b + h ≤ b * (1 + 1 / (k : ℝ)) := by
    rw [mul_add, mul_one, mul_one_div]
    have : h ≤ b / k := by rw [le_div_iff₀ hk']; linarith
    linarith
  calc (b + h) ^ k ≤ (b * (1 + 1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = b ^ k * (1 + 1 / (k : ℝ)) ^ k := mul_pow _ _ _
    _ ≤ b ^ k * 3 := mul_le_mul_of_nonneg_left (one_add_inv_pow_le_three hk) (by positivity)
    _ = 3 * b ^ k := mul_comm _ _

/-- `2 j ≤ 2^j` for `j ≥ 2`. -/
theorem two_mul_le_two_pow {j : ℕ} (hj : 2 ≤ j) : 2 * j ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; omega

/-! ## Moments of nonnegative functions and a Hölder inequality -/

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

theorem eq_zero_of_mom_eq_zero {j : ℕ} (hj : j ≠ 0) {f : Ω → ℝ} (h : mom P j f = 0) (ω : Ω) :
    f ω = 0 := by
  have h2 : E P (fun ω => |f ω| ^ j) = 0 := by rw [← mom_pow P hj, h, zero_pow hj]
  rw [E_real] at h2
  have := (Finset.sum_eq_zero_iff_of_nonneg
    (fun ω _ => mul_nonneg (P.nonneg ω) (by positivity))).1 h2 ω (mem_univ _)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (P.pos ω).ne'
  · exact abs_eq_zero.1 ((pow_eq_zero_iff hj).1 h)

theorem E_pow_eq_mom {j : ℕ} (hj : j ≠ 0) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    E P (fun ω => f ω ^ j) = mom P j f ^ j := by
  rw [mom_pow P hj]; congr 1; funext ω; rw [abs_of_nonneg (hf ω)]

/-- Hölder with exponents `(k+1, (k+1)/k)`: `E[f g^k] ≤ ‖f‖_{k+1} ‖g‖_{k+1}^k`. -/
theorem holder_pow {f g : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) (k : ℕ) :
    E P (fun ω => f ω * g ω ^ k) ≤ mom P (k + 1) f * mom P (k + 1) g ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using E_le_mom P le_rfl f
  set A := mom P (k + 1) g with hAdef
  set B := mom P (k + 1) f with hBdef
  have hA := mom_nonneg P (k + 1) g
  have hB := mom_nonneg P (k + 1) f
  rcases hB.eq_or_lt with hB0 | hBpos
  · have h0 : ∀ ω, f ω = 0 := eq_zero_of_mom_eq_zero P (by omega) hB0.symm
    have : E P (fun ω => f ω * g ω ^ k) = 0 := by simp [E, h0]
    rw [this]; positivity
  rcases hA.eq_or_lt with hA0 | hApos
  · have h0 : ∀ ω, g ω = 0 := eq_zero_of_mom_eq_zero P (by omega) hA0.symm
    have : E P (fun ω => f ω * g ω ^ k) = 0 := by simp [E, h0, zero_pow hk.ne']
    rw [this]; positivity
  have hpt : ∀ ω, ((k + 1) * (A * B ^ k)) * (f ω * g ω ^ k)
      ≤ A ^ (k + 1) * f ω ^ (k + 1) + (k * B ^ (k + 1)) * g ω ^ (k + 1) := by
    intro ω
    have h := young_pow (mul_nonneg (hf ω) hA) (mul_nonneg (hg ω) hB) k
    calc ((k + 1) * (A * B ^ k)) * (f ω * g ω ^ k)
        = (k + 1) * (f ω * A) * (g ω * B) ^ k := by ring
      _ ≤ (f ω * A) ^ (k + 1) + k * (g ω * B) ^ (k + 1) := h
      _ = _ := by ring
  have hE := E_mono P hpt
  rw [E_mul_left, E_add, E_mul_left, E_mul_left, E_pow_eq_mom P (by omega) hf,
    E_pow_eq_mom P (by omega) hg] at hE
  have hc : 0 < (k + 1 : ℝ) * (A * B ^ k) := by positivity
  refine le_of_mul_le_mul_left ?_ hc
  calc (k + 1 : ℝ) * (A * B ^ k) * E P (fun ω => f ω * g ω ^ k)
      ≤ A ^ (k + 1) * B ^ (k + 1) + k * B ^ (k + 1) * A ^ (k + 1) := hE
    _ = (k + 1 : ℝ) * (A * B ^ k) * (B * A ^ k) := by ring

/-! ## Deterministic path lemmas -/

/-- Pathwise form of the stopping argument behind Doob's inequality: for a nonnegative sequence
`y` with running maximum `m`, `k m_T^(k+1) ≤ (k+1) (y_T m_T^k - ∑_{t<T} m_t^k (y_{t+1} - y_t))`. -/
theorem doob_path (y m : ℕ → ℝ) (hy : ∀ t, 0 ≤ y t) (hm : ∀ t, 0 ≤ m t) (h0 : m 0 = y 0)
    (hs : ∀ t, m (t + 1) = max (m t) (y (t + 1))) (k T : ℕ) :
    (k : ℝ) * m T ^ (k + 1)
      ≤ (k + 1) * (y T * m T ^ k - ∑ t ∈ range T, m t ^ k * (y (t + 1) - y t)) := by
  induction T with
  | zero =>
    simp only [range_zero, sum_empty, sub_zero, h0]
    have h1 : 0 ≤ y 0 ^ (k + 1) := pow_nonneg (hy 0) _
    have e : y 0 ^ (k + 1) = y 0 * y 0 ^ k := pow_succ' _ _
    nlinarith
  | succ T ih =>
    rw [sum_range_succ]
    have step : (k : ℝ) * (m (T + 1) ^ (k + 1) - m T ^ (k + 1))
        ≤ (k + 1) * (y (T + 1) * (m (T + 1) ^ k - m T ^ k)) := by
      rcases le_total (y (T + 1)) (m T) with h | h
      · rw [hs T, max_eq_left h]; simp
      · rw [hs T, max_eq_right h]
        have := young_pow (hy (T + 1)) (hm T) k
        have e : y (T + 1) ^ (k + 1) = y (T + 1) * y (T + 1) ^ k := pow_succ' _ _
        nlinarith
    nlinarith [ih, step]

/-- `Q_T^(k+1) ≤ (k+1) ∑_{t<T} h_t Q_{t+1}^k` for partial sums `Q` of a nonnegative `h`. -/
theorem psum_pow_le (h : ℕ → ℝ) (hh : ∀ t, 0 ≤ h t) (k T : ℕ) :
    (∑ s ∈ range T, h s) ^ (k + 1)
      ≤ (k + 1) * ∑ t ∈ range T, h t * (∑ s ∈ range (t + 1), h s) ^ k := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hQ : 0 ≤ ∑ s ∈ range T, h s := sum_nonneg fun s _ => hh s
    have h1 := pow_sub_pow_le (add_nonneg hQ (hh T)) hQ k
    rw [sum_range_succ (fun t => h t * _), mul_add, sum_range_succ h]
    have e : ∑ s ∈ range T, h s + h T - ∑ s ∈ range T, h s = h T := by ring
    rw [e] at h1
    rw [← sum_range_succ h T] at h1 ⊢
    nlinarith

/-- The `h_t` with `Q_{t+1} ≤ C` sum to at most `C`. -/
theorem filter_psum_le (h : ℕ → ℝ) (hh : ∀ t, 0 ≤ h t) {C : ℝ} (hC : 0 ≤ C) (T : ℕ) :
    ∑ t ∈ range T, (if ∑ s ∈ range (t + 1), h s ≤ C then h t else 0) ≤ C := by
  have key : ∀ T, ∑ t ∈ range T, (if ∑ s ∈ range (t + 1), h s ≤ C then h t else 0)
      ≤ ∑ s ∈ range T, h s ∧
      ∑ t ∈ range T, (if ∑ s ∈ range (t + 1), h s ≤ C then h t else 0) ≤ C := by
    intro T
    induction T with
    | zero => simp [hC]
    | succ T ih =>
      rw [sum_range_succ]
      split_ifs with hc
      · rw [sum_range_succ] at hc
        exact ⟨by rw [sum_range_succ]; linarith [ih.1], by linarith [ih.1]⟩
      · refine ⟨?_, by linarith [ih.2]⟩
        rw [sum_range_succ]; linarith [ih.1, hh T]
  exact (key T).2

/-- Summation by parts: `∑_{t<T} b_t (a_{t+1} - a_t) ≤ b_T a_T` for `a ≥ 0` and `b ≥ 0`
nondecreasing. -/
theorem abel_le (a b : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hmono : ∀ t, b t ≤ b (t + 1)) (T : ℕ) :
    ∑ t ∈ range T, b t * (a (t + 1) - a t) ≤ b T * a T := by
  induction T with
  | zero => simp only [range_zero, sum_empty]; exact mul_nonneg (hb 0) (ha 0)
  | succ T ih =>
    rw [sum_range_succ]
    have := mul_le_mul_of_nonneg_right (hmono T) (ha (T + 1))
    nlinarith

/-- Pathwise bound behind the first BDG inequality. -/
theorem vec_path (h : ℕ → ℝ) (hh : ∀ t, 0 ≤ h t) {Nsq : ℝ} (hN0 : 0 ≤ Nsq) {T : ℕ}
    (hN : ∀ t < T, h t ≤ 4 * Nsq) {k : ℕ} (hk : 1 ≤ k) :
    (∑ s ∈ range T, h s) ^ (k + 1)
      ≤ (k + 1) * (3 * ∑ t ∈ range T, (∑ s ∈ range t, h s) ^ k * h t
        + (4 * (k + 1)) ^ (k + 1) * Nsq ^ (k + 1)) := by
  set C : ℝ := 4 * (k + 1) * Nsq with hCdef
  have hC : 0 ≤ C := by positivity
  have hterm : ∀ t ∈ range T, h t * (∑ s ∈ range (t + 1), h s) ^ k
      ≤ 3 * ((∑ s ∈ range t, h s) ^ k * h t)
        + C ^ k * (if ∑ s ∈ range (t + 1), h s ≤ C then h t else 0) := by
    intro t ht
    have ht' := mem_range.1 ht
    have hQ : 0 ≤ ∑ s ∈ range t, h s := sum_nonneg fun s _ => hh s
    have hQk : 0 ≤ (∑ s ∈ range t, h s) ^ k := pow_nonneg hQ k
    rw [sum_range_succ]
    by_cases hc : ((k : ℝ) + 1) * h t ≤ ∑ s ∈ range t, h s + h t
    · have h3 := add_pow_le_three hQ (hh t) hk (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 (hh t)
      have h5 : 0 ≤ C ^ k * (if ∑ s ∈ range t, h s + h t ≤ C then h t else 0) :=
        mul_nonneg (pow_nonneg hC k) (by split_ifs <;> linarith [hh t])
      nlinarith
    · push Not at hc
      have hlt : ∑ s ∈ range t, h s + h t ≤ C := by
        have := hN t ht'
        have : ((k : ℝ) + 1) * h t ≤ C := by
          rw [hCdef]; nlinarith
        linarith
      rw [ite_eq_left_iff.2 (fun h => absurd hlt h)]
      have h6 := pow_le_pow_left₀ (add_nonneg hQ (hh t)) hlt k
      have h7 := mul_le_mul_of_nonneg_left h6 (hh t)
      have h8 : 0 ≤ 3 * ((∑ s ∈ range t, h s) ^ k * h t) := by
        have := hh t; positivity
      nlinarith
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hf := filter_psum_le h hh hC T
  have hCk := mul_le_mul_of_nonneg_left hf (pow_nonneg hC k)
  have hpow := psum_pow_le h hh k T
  have eC : C ^ k * C = (4 * (k + 1)) ^ (k + 1) * Nsq ^ (k + 1) := by
    rw [← pow_succ, hCdef, mul_pow]
  have hk1 : (0 : ℝ) ≤ k + 1 := by positivity
  calc (∑ s ∈ range T, h s) ^ (k + 1)
      ≤ (k + 1) * ∑ t ∈ range T, h t * (∑ s ∈ range (t + 1), h s) ^ k := hpow
    _ ≤ (k + 1) * (3 * ∑ t ∈ range T, (∑ s ∈ range t, h s) ^ k * h t + C ^ k * C) := by
        apply mul_le_mul_of_nonneg_left _ hk1; linarith
    _ = _ := by rw [eC]

/-- Second-order Taylor bound for `x ↦ x^(m+2)` with remainder controlled by `M ≥ |a|, |a+d|`. -/
theorem taylor_pow {a d M : ℝ} (ha : |a| ≤ M) (had : |a + d| ≤ M) (m : ℕ) :
    2 * |(a + d) ^ (m + 2) - a ^ (m + 2) - (m + 2) * a ^ (m + 1) * d|
      ≤ (m + 2) * (m + 1) * M ^ m * d ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  induction m with
  | zero =>
    have e : (a + d) ^ (0 + 2) - a ^ (0 + 2) - ((0 : ℕ) + 2 : ℝ) * a ^ (0 + 1) * d = d ^ 2 := by
      push_cast; ring
    rw [e, abs_of_nonneg (sq_nonneg d)]
    push_cast; nlinarith [sq_nonneg d]
  | succ m ih =>
    set R := (a + d) ^ (m + 2) - a ^ (m + 2) - (m + 2) * a ^ (m + 1) * d with hR
    have key : (a + d) ^ (m + 1 + 2) - a ^ (m + 1 + 2) - ((m + 1 : ℕ) + 2 : ℝ) * a ^ (m + 1 + 1) * d
        = (a + d) * R + (m + 2) * a ^ (m + 1) * d ^ 2 := by
      rw [hR]; push_cast; ring
    rw [key]
    have hapow : |a| ^ (m + 1) ≤ M ^ (m + 1) := pow_le_pow_left₀ (abs_nonneg a) ha _
    have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
    have hR0 : 0 ≤ 2 * |R| := by positivity
    have t1 : |a + d| * (2 * |R|) ≤ M * ((m + 2) * (m + 1) * M ^ m * d ^ 2) :=
      mul_le_mul had ih hR0 hM
    have t2 : 2 * ((m + 2) * |a| ^ (m + 1) * d ^ 2) ≤ 2 * ((m + 2) * M ^ (m + 1) * d ^ 2) := by
      have : (0 : ℝ) ≤ (m + 2) * d ^ 2 := by positivity
      nlinarith
    have habs : |(a + d) * R + (m + 2) * a ^ (m + 1) * d ^ 2|
        ≤ |a + d| * |R| + (m + 2) * |a| ^ (m + 1) * d ^ 2 := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hd2,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ m + 2)]
    have e2 : M * ((m + 2) * (m + 1) * M ^ m * d ^ 2) + 2 * ((m + 2) * M ^ (m + 1) * d ^ 2)
        = ((m + 1 : ℕ) + 2 : ℝ) * ((m + 1 : ℕ) + 1) * M ^ (m + 1) * d ^ 2 := by
      push_cast; ring
    rw [← e2]
    nlinarith

/-- Algebraic endgame of the first BDG inequality. -/
theorem vec_endgame {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ} (hk : 1 ≤ k)
    (h : x ^ (k + 1) ≤ 3 * (k + 1) * (y * x ^ k) + (k + 1) * ((4 * (k + 1)) ^ (k + 1) * y ^ (k + 1))) :
    x ≤ 8 * (k + 1) * y := by
  by_contra hlt
  push Not at hlt
  have hxpos : 0 < x := lt_of_le_of_lt (by positivity) hlt
  have hX1 : 0 < x ^ (k + 1) := pow_pos hxpos _
  have t1 : 8 * (k + 1) * y * x ^ k ≤ x * x ^ k :=
    mul_le_mul_of_nonneg_right hlt.le (pow_nonneg hx k)
  have e1 : x * x ^ k = x ^ (k + 1) := (pow_succ' x k).symm
  set Z := (4 * ((k : ℝ) + 1)) ^ (k + 1) * y ^ (k + 1) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have h8 : (2 * (4 * ((k : ℝ) + 1) * y)) ^ (k + 1) ≤ x ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow, mul_pow] at h8
  have h2k : 2 * ((k : ℝ) + 1) ≤ 2 ^ (k + 1) := by
    exact_mod_cast two_mul_le_two_pow (j := k + 1) (by omega)
  have t2 := mul_le_mul_of_nonneg_right h2k hZ0
  nlinarith

/-! ## Martingale identities -/

section Mart

variable {F : Filt Ω}

theorem maxFun_zero {W : Type*} [NormedAddCommGroup W] (X : ℕ → Ω → W) (ω : Ω) :
    maxFun X 0 ω = ‖X 0 ω‖ :=
  le_antisymm (maxFun_le fun t ht => by rw [Nat.le_zero.1 ht]) (norm_le_maxFun X le_rfl ω)

theorem maxFun_succ {W : Type*} [NormedAddCommGroup W] (X : ℕ → Ω → W) (t : ℕ) (ω : Ω) :
    maxFun X (t + 1) ω = max (maxFun X t ω) ‖X (t + 1) ω‖ := by
  refine le_antisymm (maxFun_le fun s hs => ?_)
    (max_le (maxFun_le fun s hs => norm_le_maxFun X (hs.trans (Nat.le_succ t)) ω)
      (norm_le_maxFun X le_rfl ω))
  rcases Nat.lt_or_ge s (t + 1) with h | h
  · exact le_max_of_le_left (norm_le_maxFun X (Nat.lt_succ_iff.1 h) ω)
  · rw [le_antisymm hs h]; exact le_max_right _ _

theorem maxFun_meas {W : Type*} [NormedAddCommGroup W] {T : ℕ} {X : ℕ → Ω → W}
    (hX : ∀ t ≤ T, Meas (F.σ t) (X t)) {t : ℕ} (ht : t ≤ T) : Meas (F.σ t) (maxFun X t) := by
  induction t with
  | zero =>
    have : maxFun X 0 = fun ω => ‖X 0 ω‖ := funext (maxFun_zero X)
    rw [this]; exact (hX 0 ht).comp _
  | succ t ih =>
    have : maxFun X (t + 1) = fun ω => max (maxFun X t ω) ‖X (t + 1) ω‖ :=
      funext (maxFun_succ X t)
    rw [this]
    exact ((ih (by omega)).of_le (Nat.le_succ t)).comp₂ (hX (t + 1) ht)
      (fun a b => max a ‖b‖)

theorem sqFun_meas {W : Type*} [NormedAddCommGroup W] {T : ℕ} {X : ℕ → Ω → W}
    (hX : ∀ t ≤ T, Meas (F.σ t) (X t)) {t : ℕ} (ht : t ≤ T) : Meas (F.σ t) (sqFun X t) := by
  intro ω ω' h
  unfold sqFun
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.1 hs
  rw [((hX (s + 1) (by omega)).of_le hs') ω ω' h, ((hX s (by omega)).of_le hs'.le) ω ω' h]

/-- Scalar martingale increments are orthogonal to `F_t`-measurable functions. -/
theorem E_mul_incr {T : ℕ} {X : ℕ → Ω → ℝ} (hX : IsMartUpTo P F T X) {t : ℕ} (ht : t < T)
    {g : Ω → ℝ} (hg : Meas (F.σ t) g) : E P (fun ω => g ω * (X (t + 1) ω - X t ω)) = 0 := by
  rw [← E_mul_condE P hg (fun ω => X (t + 1) ω - X t ω), condE_sub, hX.2 t ht,
    condE_of_meas P (hX.1 t ht.le)]
  simp [E]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem E_inner_incr_zero {T : ℕ} {X : ℕ → Ω → W} (hX : IsMartUpTo P F T X) {t : ℕ}
    (ht : t < T) {G : Ω → W} (hG : Meas (F.σ t) G) :
    E P (fun ω => ⟪G ω, X (t + 1) ω - X t ω⟫) = 0 := by
  rw [← E_inner_condE P hG (fun ω => X (t + 1) ω - X t ω), condE_sub, hX.2 t ht,
    condE_of_meas P (hX.1 t ht.le)]
  simp [E]

/-- Conditional centering: `E[g ‖ΔX_t‖²] = E[g (‖X_{t+1}‖² - ‖X_t‖²)]` for `F_t`-measurable `g`. -/
theorem E_mul_norm_sq_incr {T : ℕ} {X : ℕ → Ω → W} (hX : IsMartUpTo P F T X) {t : ℕ}
    (ht : t < T) {g : Ω → ℝ} (hg : Meas (F.σ t) g) :
    E P (fun ω => g ω * ‖X (t + 1) ω - X t ω‖ ^ 2)
      = E P (fun ω => g ω * (‖X (t + 1) ω‖ ^ 2 - ‖X t ω‖ ^ 2)) := by
  have hpt : ∀ ω, g ω * ‖X (t + 1) ω - X t ω‖ ^ 2
      = g ω * (‖X (t + 1) ω‖ ^ 2 - ‖X t ω‖ ^ 2) - 2 * ⟪g ω • X t ω, X (t + 1) ω - X t ω⟫ := by
    intro ω
    have : ‖X (t + 1) ω‖ ^ 2 = ‖X t ω + (X (t + 1) ω - X t ω)‖ ^ 2 := by
      congr 2; abel
    rw [this, norm_add_sq_real, real_inner_smul_left]; ring
  have hG : Meas (F.σ t) (fun ω => g ω • X t ω) := hg.comp₂ (hX.1 t ht.le) (fun a b => a • b)
  rw [show (fun ω => g ω * ‖X (t + 1) ω - X t ω‖ ^ 2) = fun ω =>
      g ω * (‖X (t + 1) ω‖ ^ 2 - ‖X t ω‖ ^ 2) - 2 * ⟪g ω • X t ω, X (t + 1) ω - X t ω⟫
      from funext hpt, E_sub, E_mul_left, E_inner_incr_zero P hX ht hG]
  ring

/-- Submartingale property of `‖X_t‖` tested against `g ≥ 0` measurable at time `t`. -/
theorem E_mul_norm_le {T : ℕ} {X : ℕ → Ω → W} (hX : IsMartUpTo P F T X) {t : ℕ} (ht : t < T)
    {g : Ω → ℝ} (hg : Meas (F.σ t) g) (hg0 : ∀ ω, 0 ≤ g ω) :
    E P (fun ω => g ω * ‖X t ω‖) ≤ E P (fun ω => g ω * ‖X (t + 1) ω‖) := by
  rw [← E_mul_condE P hg (fun ω => ‖X (t + 1) ω‖)]
  refine E_mono P fun ω => mul_le_mul_of_nonneg_left ?_ (hg0 ω)
  have := norm_pow_condE_le P (F.σ t) (X (t + 1)) 1 ω
  simp only [pow_one] at this
  rwa [hX.2 t ht] at this

end Mart

/-! ## Doob's maximal inequality -/

section Doob

variable {F : Filt Ω} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- `k E[X_*^(k+1)] ≤ (k+1) E[‖X_T‖ X_*^k]`. -/
theorem doob_E {T : ℕ} {X : ℕ → Ω → W} (hX : IsMartUpTo P F T X) (k : ℕ) :
    (k : ℝ) * E P (fun ω => maxFun X T ω ^ (k + 1))
      ≤ (k + 1) * E P (fun ω => ‖X T ω‖ * maxFun X T ω ^ k) := by
  have hpath : ∀ ω, (k : ℝ) * maxFun X T ω ^ (k + 1) ≤ (k + 1) * (‖X T ω‖ * maxFun X T ω ^ k
      - ∑ t ∈ range T, maxFun X t ω ^ k * (‖X (t + 1) ω‖ - ‖X t ω‖)) :=
    fun ω => doob_path (fun t => ‖X t ω‖) (fun t => maxFun X t ω) (fun t => norm_nonneg _)
      (fun t => maxFun_nonneg X t ω) (maxFun_zero X ω) (fun t => maxFun_succ X t ω) k T
  have hE := E_mono P hpath
  rw [E_mul_left, E_mul_left, E_sub, E_sum] at hE
  have hsum : 0 ≤ ∑ t ∈ range T,
      E P (fun ω => maxFun X t ω ^ k * (‖X (t + 1) ω‖ - ‖X t ω‖)) := by
    refine sum_nonneg fun t ht => ?_
    have ht' := mem_range.1 ht
    have hg : Meas (F.σ t) (fun ω => maxFun X t ω ^ k) :=
      (maxFun_meas hX.1 ht'.le).comp (fun x => x ^ k)
    have := E_mul_norm_le P hX ht' hg (fun ω => pow_nonneg (maxFun_nonneg X t ω) k)
    simp only [mul_sub]
    rw [E_sub]; linarith
  have : (0 : ℝ) ≤ (k + 1) * ∑ t ∈ range T,
      E P (fun ω => maxFun X t ω ^ k * (‖X (t + 1) ω‖ - ‖X t ω‖)) :=
    mul_nonneg (by positivity) hsum
  linarith

/-- Doob's inequality `‖X_*‖_{k+1} ≤ (k+1)/k ‖ ‖X_T‖ ‖_{k+1}` for `k ≥ 1`. -/
theorem doob_mom {T : ℕ} {X : ℕ → Ω → W} (hX : IsMartUpTo P F T X) {k : ℕ} (hk : 1 ≤ k) :
    mom P (k + 1) (maxFun X T) ≤ (k + 1) / k * mom P (k + 1) (fun ω => ‖X T ω‖) := by
  have h1 := doob_E P hX k
  have h2 := holder_pow P (fun ω => norm_nonneg (X T ω)) (fun ω => maxFun_nonneg X T ω) k
  rw [E_pow_eq_mom P (by omega) (maxFun_nonneg X T)] at h1
  set A := mom P (k + 1) (maxFun X T)
  set B := mom P (k + 1) (fun ω => ‖X T ω‖)
  have hA : 0 ≤ A := mom_nonneg P (k + 1) (maxFun X T)
  have hB : 0 ≤ B := mom_nonneg P (k + 1) (fun ω => ‖X T ω‖)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 : (k : ℝ) * (A ^ k * A) ≤ (k + 1) * B * A ^ k := by
    rw [← pow_succ]
    calc (k : ℝ) * A ^ (k + 1) ≤ (k + 1) * E P (fun ω => ‖X T ω‖ * maxFun X T ω ^ k) := h1
      _ ≤ (k + 1) * (B * A ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  rcases hA.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ hk']
    have hAk : 0 < A ^ k := pow_pos hpos k
    refine le_of_mul_le_mul_right ?_ hAk
    calc A * k * A ^ k = (k : ℝ) * (A ^ k * A) := by ring
      _ ≤ _ := h3

end Doob

theorem doob : XorFG.Hyp.Doob := by
  intro Ω _ P F W _ _ X T z hz hX
  obtain ⟨k, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by omega⟩
  have := doob_mom P hX (k := k) (by omega)
  have e : ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - 1) = ((k : ℝ) + 1) / k := by
    push_cast; ring
  rw [e]; exact this

/-! ## First BDG inequality (vector martingales) -/

section Vec

variable {F : Filt Ω} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem bdg_vec_mom {T : ℕ} {X : ℕ → Ω → W} (hX : IsMartUpTo P F T X) {k : ℕ} (hk : 1 ≤ k) :
    mom P (k + 1) (sqFun X T) ≤ 8 * (k + 1) * mom P (k + 1) (fun ω => maxFun X T ω ^ 2) := by
  set x := mom P (k + 1) (sqFun X T) with hxdef
  set y := mom P (k + 1) (fun ω => maxFun X T ω ^ 2) with hydef
  have hx := mom_nonneg P (k + 1) (sqFun X T)
  have hy := mom_nonneg P (k + 1) (fun ω => maxFun X T ω ^ 2)
  have hpath : ∀ ω, sqFun X T ω ^ (k + 1) ≤ (k + 1) * (3 * ∑ t ∈ range T,
      sqFun X t ω ^ k * ‖X (t + 1) ω - X t ω‖ ^ 2
      + (4 * (k + 1)) ^ (k + 1) * (maxFun X T ω ^ 2) ^ (k + 1)) := by
    intro ω
    refine vec_path (fun t => ‖X (t + 1) ω - X t ω‖ ^ 2) (fun t => by positivity)
      (by positivity) (fun t ht => ?_) hk
    have h1 : ‖X (t + 1) ω - X t ω‖ ≤ 2 * maxFun X T ω := by
      have := norm_sub_le (X (t + 1) ω) (X t ω)
      have := norm_le_maxFun X (show t + 1 ≤ T by omega) ω
      have := norm_le_maxFun X (show t ≤ T by omega) ω
      linarith
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    show ‖X (t + 1) ω - X t ω‖ ^ 2 ≤ 4 * maxFun X T ω ^ 2
    nlinarith
  have hE := E_mono P hpath
  rw [E_pow_eq_mom P (by omega) (sqFun_nonneg X T), E_mul_left, E_add, E_mul_left, E_mul_left,
    E_sum, E_pow_eq_mom P (f := fun ω => maxFun X T ω ^ 2) (by omega) (fun ω => by positivity)]
    at hE
  have hsumE : ∑ t ∈ range T, E P (fun ω => sqFun X t ω ^ k * ‖X (t + 1) ω - X t ω‖ ^ 2)
      ≤ y * x ^ k := by
    calc ∑ t ∈ range T, E P (fun ω => sqFun X t ω ^ k * ‖X (t + 1) ω - X t ω‖ ^ 2)
        = ∑ t ∈ range T, E P (fun ω => sqFun X t ω ^ k * (‖X (t + 1) ω‖ ^ 2 - ‖X t ω‖ ^ 2)) := by
          refine sum_congr rfl fun t ht => ?_
          have ht' := mem_range.1 ht
          exact E_mul_norm_sq_incr P hX ht' ((sqFun_meas hX.1 ht'.le).comp (fun q => q ^ k))
      _ = E P (fun ω => ∑ t ∈ range T, sqFun X t ω ^ k * (‖X (t + 1) ω‖ ^ 2 - ‖X t ω‖ ^ 2)) :=
          (E_sum P _ _).symm
      _ ≤ E P (fun ω => maxFun X T ω ^ 2 * sqFun X T ω ^ k) := by
          refine E_mono P fun ω => ?_
          have hab := abel_le (fun t => ‖X t ω‖ ^ 2) (fun t => sqFun X t ω ^ k)
            (fun t => by positivity) (fun t => pow_nonneg (sqFun_nonneg X t ω) k)
            (fun t => pow_le_pow_left₀ (sqFun_nonneg X t ω)
              (by unfold sqFun; rw [sum_range_succ]; nlinarith [norm_nonneg (X (t + 1) ω - X t ω)])
              k) T
          refine hab.trans ?_
          have hN := norm_le_maxFun X (le_refl T) ω
          have : ‖X T ω‖ ^ 2 ≤ maxFun X T ω ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hN 2
          have hq := pow_nonneg (sqFun_nonneg X T ω) k
          show sqFun X T ω ^ k * ‖X T ω‖ ^ 2 ≤ maxFun X T ω ^ 2 * sqFun X T ω ^ k
          nlinarith
      _ ≤ y * x ^ k := holder_pow P (fun ω => by positivity) (sqFun_nonneg X T) k
  have hmain : x ^ (k + 1) ≤ 3 * (k + 1) * (y * x ^ k)
      + (k + 1) * ((4 * (k + 1)) ^ (k + 1) * y ^ (k + 1)) := by
    have hk1 : (0 : ℝ) ≤ 3 * (k + 1) := by positivity
    have := mul_le_mul_of_nonneg_left hsumE hk1
    nlinarith
  exact vec_endgame hx hy hk hmain

end Vec

theorem bdg_vec : XorFG.Hyp.BDGvec := by
  intro Ω _ P F W _ _ X T j hj hX _
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have := bdg_vec_mom P hX (k := k) (by omega)
  push_cast
  exact this

/-! ## Second BDG inequality (scalar martingales) -/

section Scalar

variable {F : Filt Ω}

/-- Pathwise second-order Taylor expansion of `X_T^(m+2)` along the increments, for `X_0 = 0`. -/
theorem scalar_path {T : ℕ} (X : ℕ → Ω → ℝ) (h0 : ∀ ω, X 0 ω = 0) (m : ℕ) (ω : Ω) :
    X T ω ^ (m + 2) ≤ (m + 2) * ∑ t ∈ range T, X t ω ^ (m + 1) * (X (t + 1) ω - X t ω)
      + ((m + 2) * (m + 1) / 2) * (maxFun X T ω ^ m * sqFun X T ω) := by
  have hterm : ∀ t ∈ range T, X (t + 1) ω ^ (m + 2) - X t ω ^ (m + 2)
      ≤ (m + 2) * (X t ω ^ (m + 1) * (X (t + 1) ω - X t ω))
        + ((m + 2) * (m + 1) / 2) * (maxFun X T ω ^ m * ‖X (t + 1) ω - X t ω‖ ^ 2) := by
    intro t ht
    have ht' := mem_range.1 ht
    have ha : |X t ω| ≤ maxFun X T ω := by
      have := norm_le_maxFun X (show t ≤ T by omega) ω
      rwa [Real.norm_eq_abs] at this
    have e : X t ω + (X (t + 1) ω - X t ω) = X (t + 1) ω := by ring
    have had : |X t ω + (X (t + 1) ω - X t ω)| ≤ maxFun X T ω := by
      rw [e]
      have := norm_le_maxFun X (show t + 1 ≤ T by omega) ω
      rwa [Real.norm_eq_abs] at this
    have hT := taylor_pow ha had m
    rw [e] at hT
    rw [Real.norm_eq_abs, sq_abs]
    have := le_abs_self (X (t + 1) ω ^ (m + 2) - X t ω ^ (m + 2)
      - (m + 2) * X t ω ^ (m + 1) * (X (t + 1) ω - X t ω))
    linarith
  calc X T ω ^ (m + 2) = ∑ t ∈ range T, (X (t + 1) ω ^ (m + 2) - X t ω ^ (m + 2)) := by
        rw [sum_range_sub (fun t => X t ω ^ (m + 2)), h0 ω]; simp
    _ ≤ ∑ t ∈ range T, ((m + 2) * (X t ω ^ (m + 1) * (X (t + 1) ω - X t ω))
        + ((m + 2) * (m + 1) / 2) * (maxFun X T ω ^ m * ‖X (t + 1) ω - X t ω‖ ^ 2)) :=
        sum_le_sum hterm
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]; rfl

theorem bdg_scalar_mom {T : ℕ} {X : ℕ → Ω → ℝ} (hX : IsMartUpTo P F T X) (h0 : ∀ ω, X 0 ω = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    mom P (k + 1) (fun ω => maxFun X T ω ^ 2) ≤ 16 * (k + 1) ^ 2 * mom P (k + 1) (sqFun X T) := by
  set x := mom P (k + 1) (sqFun X T) with hxdef
  set y := mom P (k + 1) (fun ω => maxFun X T ω ^ 2) with hydef
  have hx : 0 ≤ x := mom_nonneg P (k + 1) (sqFun X T)
  have hy : 0 ≤ y := mom_nonneg P (k + 1) (fun ω => maxFun X T ω ^ 2)
  -- Taylor expansion in expectation
  have hE := E_mono P (fun ω => scalar_path (T := T) X h0 (2 * k) ω)
  rw [E_add, E_mul_left, E_sum, E_mul_left] at hE
  have hz : ∑ t ∈ range T, E P (fun ω => X t ω ^ (2 * k + 1) * (X (t + 1) ω - X t ω)) = 0 :=
    sum_eq_zero fun t ht => E_mul_incr P hX (mem_range.1 ht)
      ((hX.1 t (mem_range.1 ht).le).comp (fun x => x ^ (2 * k + 1)))
  rw [hz, mul_zero, zero_add] at hE
  -- Hölder
  have hH : E P (fun ω => maxFun X T ω ^ (2 * k) * sqFun X T ω) ≤ x * y ^ k := by
    have := holder_pow P (f := sqFun X T) (g := fun ω => maxFun X T ω ^ 2) (sqFun_nonneg X T)
      (fun ω => by positivity) k
    calc E P (fun ω => maxFun X T ω ^ (2 * k) * sqFun X T ω)
        = E P (fun ω => sqFun X T ω * (maxFun X T ω ^ 2) ^ k) := by
          congr 1; funext ω; rw [← pow_mul]; ring
      _ ≤ x * y ^ k := this
  -- Doob at exponent 2k+2
  have hD := doob_mom P hX (k := 2 * k + 1) (by omega)
  set D : ℝ := ((2 * k + 1 : ℕ) + 1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) with hDdef
  set A := mom P (2 * k + 1 + 1) (maxFun X T) with hAdef
  set B := mom P (2 * k + 1 + 1) (fun ω => ‖X T ω‖) with hBdef
  have hA : 0 ≤ A := mom_nonneg _ _ _
  have hD0 : 0 ≤ D := by positivity
  have hyA : y ^ (k + 1) = A ^ (2 * k + 1 + 1) := by
    calc y ^ (k + 1) = E P (fun ω => (maxFun X T ω ^ 2) ^ (k + 1)) :=
          (E_pow_eq_mom P (f := fun ω => maxFun X T ω ^ 2) (by omega)
            (fun ω => by positivity)).symm
      _ = E P (fun ω => maxFun X T ω ^ (2 * k + 1 + 1)) := by
          congr 1; funext ω; rw [← pow_mul]; ring_nf
      _ = A ^ (2 * k + 1 + 1) := E_pow_eq_mom P (by omega) (maxFun_nonneg X T)
  have hBE : B ^ (2 * k + 1 + 1) = E P (fun ω => X T ω ^ (2 * k + 2)) := by
    rw [← E_pow_eq_mom P (by omega) (fun ω => norm_nonneg (X T ω))]
    congr 1; funext ω
    rw [Real.norm_eq_abs, Even.pow_abs ⟨k + 1, by omega⟩]
  have hAB : A ^ (2 * k + 1 + 1) ≤ D ^ (2 * k + 1 + 1) * B ^ (2 * k + 1 + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hA hD _
  -- constants
  set c : ℝ := ((2 * k : ℕ) + 2 : ℝ) * ((2 * k : ℕ) + 1) / 2 with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hDc : D * c = 2 * (k + 1) ^ 2 := by
    rw [hDdef, hcdef]; push_cast; field_simp; ring
  have hD3 : D ^ (2 * k + 1) ≤ 3 := by
    have eD : D = 1 + 1 / ((2 * k + 1 : ℕ) : ℝ) := by
      rw [hDdef, add_div, div_self (by positivity)]
    rw [eD]; exact one_add_inv_pow_le_three (by omega)
  have hK : D ^ (2 * k + 1 + 1) * c ≤ 16 * (k + 1) ^ 2 := by
    rw [pow_succ, mul_assoc, hDc]
    have : (0 : ℝ) ≤ 2 * (k + 1) ^ 2 := by positivity
    nlinarith
  have hK0 : 0 ≤ D ^ (2 * k + 1 + 1) * c := by positivity
  -- combine
  have hmain : y ^ k * y ≤ y ^ k * ((D ^ (2 * k + 1 + 1) * c) * x) := by
    rw [← pow_succ, hyA]
    calc A ^ (2 * k + 1 + 1) ≤ D ^ (2 * k + 1 + 1) * B ^ (2 * k + 1 + 1) := hAB
      _ = D ^ (2 * k + 1 + 1) * E P (fun ω => X T ω ^ (2 * k + 2)) := by rw [hBE]
      _ ≤ D ^ (2 * k + 1 + 1) * (c * (x * y ^ k)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine hE.trans ?_
          exact mul_le_mul_of_nonneg_left hH hc0
      _ = y ^ k * ((D ^ (2 * k + 1 + 1) * c) * x) := by ring
  rcases hy.eq_or_lt with hy0 | hypos
  · rw [← hy0]; positivity
  · have h1 : y ≤ (D ^ (2 * k + 1 + 1) * c) * x :=
      le_of_mul_le_mul_left hmain (pow_pos hypos k)
    calc y ≤ (D ^ (2 * k + 1 + 1) * c) * x := h1
      _ ≤ 16 * (k + 1) ^ 2 * x := mul_le_mul_of_nonneg_right hK hx

end Scalar

theorem bdg_scalar : XorFG.Hyp.BDGscalar := by
  intro Ω _ P F X T j hj hX h0
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have := bdg_scalar_mom P hX h0 (k := k) (by omega)
  push_cast
  exact this

end XorFG.BDG

#print axioms XorFG.BDG.doob
#print axioms XorFG.BDG.bdg_vec
#print axioms XorFG.BDG.bdg_scalar
