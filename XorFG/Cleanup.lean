import XorFG.Prob
import XorFG.Potential
import XorFG.Interval

/-!
# Section 4 of Correia, *Fourier growth of XOR fibers*: cleanliness and information budget

A node of the refinement tree is a finite probability space `P : FinProb Ω` (the conditional law
on a transcript atom; `XorFG.Interval.restrict` produces it from an atom of a larger space).
Events are decidable predicates `S : Ω → Prop`; children of a node are the atoms of a label map
`π : Ω → ℕ` on `Ω`.

Contents (paper labels in brackets).
* `LinClean`, `CleanPair` : Definition 4.1 (`def:clean`), eq. (clean-var).
* `clean_tail` : eq. (clean-tail) with the full case analysis on `ρ`.
* `child_second_moment`, `child_mean_shift`, `child_cov_bilinear`, `child_cov_opNorm` :
  the child-event bounds after eq. (tiny).
* `merge_rule` : the merging rule.
* `linear_cleanup_gain`, `centered_cleanup_gain` : Lemma 4.1 (`lem:stop`), first two claims and
  eq. (centered-gain).
* `info_budget` and its ingredients : eq. (stop-prob).
* `output_err` : eq. (output-err).
* `Params` section : the inequalities of eqs. (params), (tiny) used above, for every `r ≥ 4`.
* `cleanTail_of_linClean` : the bridge to `XorFG.Interval.CleanTail`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace

namespace XorFG.Cleanup
open XorFG.Prob

variable {Ω : Type} [Fintype Ω] (P : FinProb Ω)

/-! ## Part 1. Restricted sums and conditional means on events -/

section Events

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `∑_{ω ∈ S} μ(ω) f(ω)`. -/
def esum (S : Ω → Prop) [DecidablePred S] (f : Ω → V) : V :=
  ∑ ω ∈ univ.filter S, P.μ ω • f ω

/-- The conditional mean of `f` on the event `S`. -/
def cmean (S : Ω → Prop) [DecidablePred S] (f : Ω → V) : V := (Pr P S)⁻¹ • esum P S f

theorem esum_real (S : Ω → Prop) [DecidablePred S] (f : Ω → ℝ) :
    esum P S f = ∑ ω ∈ univ.filter S, P.μ ω * f ω := rfl

theorem esum_add_esum_not (S : Ω → Prop) [DecidablePred S] (f : Ω → V) :
    esum P S f + esum P (fun ω => ¬ S ω) f = E P f := by
  unfold esum E
  exact sum_filter_add_sum_filter_not _ _ _

theorem Pr_add_Pr_not (S : Ω → Prop) [DecidablePred S] :
    Pr P S + Pr P (fun ω => ¬ S ω) = 1 := by
  unfold Pr
  rw [sum_filter_add_sum_filter_not, P.sum_one]

theorem esum_const (S : Ω → Prop) [DecidablePred S] (v : V) :
    esum P S (fun _ => v) = Pr P S • v := by
  unfold esum Pr
  rw [sum_smul]

theorem esum_sub (S : Ω → Prop) [DecidablePred S] (f g : Ω → V) :
    esum P S (fun ω => f ω - g ω) = esum P S f - esum P S g := by
  unfold esum
  simp [smul_sub, sum_sub_distrib]

theorem esum_neg (S : Ω → Prop) [DecidablePred S] (f : Ω → V) :
    esum P S (fun ω => -f ω) = -esum P S f := by
  unfold esum
  simp [smul_neg, sum_neg_distrib]

theorem cmean_neg (S : Ω → Prop) [DecidablePred S] (f : Ω → V) :
    cmean P S (fun ω => -f ω) = -cmean P S f := by
  unfold cmean
  rw [esum_neg, smul_neg]

theorem esum_le_of_le (S : Ω → Prop) [DecidablePred S] {f g : Ω → ℝ}
    (h : ∀ ω, S ω → f ω ≤ g ω) : esum P S f ≤ esum P S g :=
  sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (h ω (mem_filter.1 hω).2) (P.nonneg ω)

theorem nonempty_of_Pr_pos {S : Ω → Prop} [DecidablePred S] (h : 0 < Pr P S) :
    (univ.filter S).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  unfold Pr at h
  rw [hne, sum_empty] at h
  exact lt_irrefl _ h

/-- Strict lower bound: if `f > c` on `S` and `P(S) > 0`, then `P(S) c < ∑_S μ f`. -/
theorem esum_gt (S : Ω → Prop) [DecidablePred S] (f : Ω → ℝ) {c : ℝ} (hS : 0 < Pr P S)
    (h : ∀ ω, S ω → c < f ω) : Pr P S * c < esum P S f := by
  have hc : esum P S (fun _ => c) = Pr P S * c := by rw [esum_const, smul_eq_mul]
  have hpos : 0 < esum P S (fun ω => f ω - c) := by
    refine sum_pos (fun ω hω => ?_) (nonempty_of_Pr_pos P hS)
    exact mul_pos (P.pos ω) (sub_pos.2 (h ω (mem_filter.1 hω).2))
  rw [esum_sub, hc] at hpos
  linarith

theorem esum_ge (S : Ω → Prop) [DecidablePred S] (f : Ω → ℝ) {c : ℝ}
    (h : ∀ ω, S ω → c ≤ f ω) : Pr P S * c ≤ esum P S f := by
  have hc : esum P S (fun _ => c) = Pr P S * c := by rw [esum_const, smul_eq_mul]
  rw [← hc]
  exact esum_le_of_le P S h

theorem esum_le_E (S : Ω → Prop) [DecidablePred S] {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    esum P S f ≤ E P f :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => mul_nonneg (P.nonneg ω) (hf ω)

/-- Weighted Cauchy–Schwarz on an event: `(∑_S μ f g)² ≤ (∑_S μ f²)(∑_S μ g²)`. -/
theorem esum_mul_sq_le (S : Ω → Prop) [DecidablePred S] (f g : Ω → ℝ) :
    esum P S (fun ω => f ω * g ω) ^ 2
      ≤ esum P S (fun ω => f ω ^ 2) * esum P S (fun ω => g ω ^ 2) := by
  unfold esum
  simp only [smul_eq_mul]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ω _ => mul_nonneg (P.nonneg ω) (sq_nonneg _))
    (fun ω _ => mul_nonneg (P.nonneg ω) (sq_nonneg _)) fun ω _ => le_of_eq ?_
  ring

/-- Jensen on an event: `(∑_S μ f)² ≤ P(S) ∑_S μ f²`. -/
theorem esum_sq_le (S : Ω → Prop) [DecidablePred S] (f : Ω → ℝ) :
    esum P S f ^ 2 ≤ Pr P S * esum P S (fun ω => f ω ^ 2) := by
  have h := esum_mul_sq_le P S (fun _ => 1) f
  simp only [one_mul, one_pow] at h
  have h1 : esum P S (fun _ => (1 : ℝ)) = Pr P S := by rw [esum_const, smul_eq_mul, mul_one]
  rwa [h1] at h

theorem cmean_sq_le (S : Ω → Prop) [DecidablePred S] (f : Ω → ℝ) (hS : 0 < Pr P S) :
    cmean P S f ^ 2 ≤ cmean P S (fun ω => f ω ^ 2) := by
  unfold cmean
  simp only [smul_eq_mul]
  rw [mul_pow, inv_pow]
  have h := esum_sq_le P S f
  rw [inv_mul_le_iff₀ (by positivity)]
  calc esum P S f ^ 2 ≤ Pr P S * esum P S (fun ω => f ω ^ 2) := h
    _ = Pr P S ^ 2 * ((Pr P S)⁻¹ * esum P S (fun ω => f ω ^ 2)) := by
        field_simp

theorem cmean_mul_sq_le (S : Ω → Prop) [DecidablePred S] (f g : Ω → ℝ) :
    cmean P S (fun ω => f ω * g ω) ^ 2
      ≤ cmean P S (fun ω => f ω ^ 2) * cmean P S (fun ω => g ω ^ 2) := by
  unfold cmean
  simp only [smul_eq_mul]
  have h := esum_mul_sq_le P S f g
  have h0 : 0 ≤ ((Pr P S)⁻¹) ^ 2 := sq_nonneg _
  calc ((Pr P S)⁻¹ * esum P S (fun ω => f ω * g ω)) ^ 2
      = ((Pr P S)⁻¹) ^ 2 * esum P S (fun ω => f ω * g ω) ^ 2 := by ring
    _ ≤ ((Pr P S)⁻¹) ^ 2 * (esum P S (fun ω => f ω ^ 2) * esum P S (fun ω => g ω ^ 2)) :=
        mul_le_mul_of_nonneg_left h h0
    _ = _ := by ring

end Events


/-! ## Part 2. The scalar tail estimate (case analysis on `ρ`) -/

section Tail

/-- One side of eq. (clean-tail): if every event of mass in `[δ, 1/2]` has conditional mean
of `Y` with square at most `M`, `E Y = 0` and `|Y| ≤ K`, then `P(Y > √M) < δ`.
The three cases are the paper's: `ρ ∈ [δ, 1/2]`, `ρ ∈ (1/2, 1-δ]` (complement), `ρ > 1-δ`
(contradiction with `E Y = 0`, using `δ K ≤ (1-δ) √M`). -/
theorem tail_upper (Y : Ω → ℝ) (hY0 : E P Y = 0) {K M δ : ℝ} (hK : ∀ ω, |Y ω| ≤ K)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hpar : δ * K ≤ (1 - δ) * √M)
    (hclean : ∀ (S : Ω → Prop) [DecidablePred S], δ ≤ Pr P S → Pr P S ≤ 1 / 2 →
      cmean P S Y ^ 2 ≤ M) :
    Pr P (fun ω => √M < Y ω) < δ := by
  by_contra hcon
  rw [not_lt] at hcon
  have hρpos : 0 < Pr P (fun ω => √M < Y ω) := lt_of_lt_of_le hδ hcon
  have hsq : 0 ≤ √M := Real.sqrt_nonneg M
  have hsqsq : √M ^ 2 = M := Real.sq_sqrt hM
  have hgt : Pr P (fun ω => √M < Y ω) * √M < esum P (fun ω => √M < Y ω) Y :=
    esum_gt P _ Y hρpos fun ω h => h
  have hcomp : esum P (fun ω => ¬ √M < Y ω) Y = -esum P (fun ω => √M < Y ω) Y := by
    have := esum_add_esum_not P (fun ω => √M < Y ω) Y
    rw [hY0] at this
    linarith
  have hρc : Pr P (fun ω => ¬ √M < Y ω) = 1 - Pr P (fun ω => √M < Y ω) := by
    have := Pr_add_Pr_not P (fun ω => √M < Y ω)
    linarith
  set ρ := Pr P (fun ω => √M < Y ω) with hρ
  set s := esum P (fun ω => √M < Y ω) Y with hs
  rcases le_or_gt ρ (1 / 2) with h1 | h1
  · -- case `ρ ∈ [δ, 1/2]`: the event itself violates linear cleanliness
    have hc := hclean (fun ω => √M < Y ω) hcon h1
    unfold cmean at hc
    rw [smul_eq_mul, ← hρ, ← hs] at hc
    have hlt : √M < ρ⁻¹ * s := by
      rw [inv_mul_eq_div, lt_div_iff₀ hρpos]
      linarith
    have := pow_lt_pow_left₀ hlt hsq (two_ne_zero)
    linarith
  rcases le_or_gt ρ (1 - δ) with h2 | h2
  · -- case `ρ ∈ (1/2, 1-δ]`: the complement violates linear cleanliness
    have hc := hclean (fun ω => ¬ √M < Y ω) (by rw [hρc]; linarith) (by rw [hρc]; linarith)
    unfold cmean at hc
    rw [hρc, hcomp, smul_eq_mul, mul_neg, neg_sq] at hc
    have h1ρ : 0 < 1 - ρ := by linarith
    have hlow : (1 - ρ) * √M ≤ ρ * √M := mul_le_mul_of_nonneg_right (by linarith) hsq
    have hlt : √M < (1 - ρ)⁻¹ * s := by
      rw [inv_mul_eq_div, lt_div_iff₀ h1ρ]
      linarith
    have := pow_lt_pow_left₀ hlt hsq (two_ne_zero)
    linarith
  · -- case `ρ > 1-δ`: incompatible with `E Y = 0`
    obtain ⟨ω0⟩ := P.nonempty
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK ω0)
    have hlow := esum_ge P (fun ω => ¬ √M < Y ω) Y (c := -K)
      fun ω _ => (neg_le_neg (hK ω)).trans (neg_abs_le _)
    rw [hρc, hcomp] at hlow
    have h3 : K * (1 - ρ) ≤ K * δ := mul_le_mul_of_nonneg_left (by linarith) hK0
    have h4 : (1 - δ) * √M ≤ ρ * √M := mul_le_mul_of_nonneg_right (by linarith) hsq
    nlinarith

/-- Two-sided form: `P(|Y| > √M) < 2δ`. -/
theorem tail_two_sided (Y : Ω → ℝ) (hY0 : E P Y = 0) {K M δ : ℝ} (hK : ∀ ω, |Y ω| ≤ K)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hpar : δ * K ≤ (1 - δ) * √M)
    (hclean : ∀ (S : Ω → Prop) [DecidablePred S], δ ≤ Pr P S → Pr P S ≤ 1 / 2 →
      cmean P S Y ^ 2 ≤ M) :
    Pr P (fun ω => √M < |Y ω|) < 2 * δ := by
  have h1 := tail_upper P Y hY0 hK hM hδ hpar hclean
  have h2 := tail_upper P (fun ω => -Y ω) (by rw [E_neg, hY0, neg_zero])
    (fun ω => by rw [abs_neg]; exact hK ω) hM hδ hpar
    (fun S _ hS1 hS2 => by rw [cmean_neg, neg_sq]; exact hclean S hS1 hS2)
  have hsub : Pr P (fun ω => √M < |Y ω|)
      ≤ Pr P (fun ω => √M < Y ω) + Pr P (fun ω => √M < -Y ω) := by
    rw [Pr_eq_E, Pr_eq_E, Pr_eq_E, ← E_add]
    refine E_mono P fun ω => ?_
    by_cases ha : √M < |Y ω|
    · rcases lt_abs.1 ha with hb | hb
      · simp only [ha, hb, ite_true]
        split_ifs <;> norm_num
      · simp only [ha, hb, ite_true]
        split_ifs <;> norm_num
    · simp only [ha, ite_false]
      split_ifs <;> norm_num
  linarith

/-- Moment part of eq. (clean-tail): `‖Y²‖_j ≤ 2M` from the tail bound. -/
theorem tail_moment (Y : Ω → ℝ) {K M δ : ℝ} (hK : ∀ ω, |Y ω| ≤ K) (hM : 0 ≤ M)
    (htail : Pr P (fun ω => √M < |Y ω|) ≤ 2 * δ) {j : ℕ} (hj : 1 ≤ j)
    (hpar : 2 * δ * K ^ (2 * j) ≤ M ^ j) :
    mom P j (fun ω => Y ω ^ 2) ≤ 2 * M := by
  have hj0 : j ≠ 0 := by omega
  rw [mom_le_iff P hj0 _ (by positivity)]
  have hpt : ∀ ω, |Y ω ^ 2| ^ j
      ≤ M ^ j + K ^ (2 * j) * (if √M < |Y ω| then (1 : ℝ) else 0) := by
    intro ω
    have hMj : 0 ≤ M ^ j := pow_nonneg hM j
    have e : |Y ω ^ 2| ^ j = |Y ω| ^ (2 * j) := by rw [abs_pow, ← pow_mul]
    split_ifs with h
    · rw [e, mul_one]
      have := pow_le_pow_left₀ (abs_nonneg _) (hK ω) (2 * j)
      linarith
    · rw [not_lt] at h
      rw [mul_zero, add_zero]
      have h2 : |Y ω ^ 2| ≤ M := by
        rw [abs_pow]
        have := pow_le_pow_left₀ (abs_nonneg _) h 2
        rwa [Real.sq_sqrt hM] at this
      exact pow_le_pow_left₀ (abs_nonneg _) h2 j
  have hE := E_mono P hpt
  have hcalc : E P (fun ω => M ^ j + K ^ (2 * j) * (if √M < |Y ω| then (1 : ℝ) else 0))
      = M ^ j + K ^ (2 * j) * Pr P (fun ω => √M < |Y ω|) := by
    rw [E_add P (fun _ => M ^ j), E_const, E_mul_left, ← Pr_eq_E]
  rw [hcalc] at hE
  have hK2 : 0 ≤ K ^ (2 * j) := by
    obtain ⟨ω0⟩ := P.nonempty
    exact pow_nonneg ((abs_nonneg _).trans (hK ω0)) _
  have h2j : 2 * M ^ j ≤ (2 * M) ^ j := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hj0) (pow_nonneg hM j)
  nlinarith

end Tail

/-! ## Part 3. Definition 4.1 and eq. (clean-tail) -/

section Clean

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Definition 4.1, linear cleanliness.** Every event `S` of probability `ρ ∈ [δ, 1/2]`
carries a conditional mean of the centred vector `X - E X` of squared norm at most `M`.
For the paper, `X = (A, D)` in the combined space (see `pairVec`). -/
def LinClean (X : Ω → V) (M δ : ℝ) : Prop :=
  ∀ (S : Ω → Prop) [DecidablePred S], δ ≤ Pr P S → Pr P S ≤ 1 / 2 →
    ‖cmean P S (fun ω => X ω - E P X)‖ ^ 2 ≤ M

/-- The projection `Y = ⟪θ, X - E X⟫`. -/
def proj (X : Ω → V) (θ : V) (ω : Ω) : ℝ := ⟪θ, X ω - E P X⟫

theorem E_inner (θ : V) (f : Ω → V) : E P (fun ω => ⟪θ, f ω⟫) = ⟪θ, E P f⟫ := by
  unfold E
  rw [inner_sum]
  simp [real_inner_smul_right]

theorem esum_inner (S : Ω → Prop) [DecidablePred S] (θ : V) (f : Ω → V) :
    esum P S (fun ω => ⟪θ, f ω⟫) = ⟪θ, esum P S f⟫ := by
  unfold esum
  rw [inner_sum]
  simp [real_inner_smul_right]

theorem cmean_inner (S : Ω → Prop) [DecidablePred S] (θ : V) (f : Ω → V) :
    cmean P S (fun ω => ⟪θ, f ω⟫) = ⟪θ, cmean P S f⟫ := by
  unfold cmean
  rw [esum_inner, real_inner_smul_right, smul_eq_mul]

theorem E_centered (X : Ω → V) : E P (fun ω => X ω - E P X) = 0 := by
  rw [E_sub P X (fun _ => E P X), E_const, sub_self]

theorem E_proj (X : Ω → V) (θ : V) : E P (proj P X θ) = 0 := by
  unfold proj
  rw [E_inner, E_centered, inner_zero_right]

theorem abs_proj_le (X : Ω → V) {θ : V} (hθ : ‖θ‖ ≤ 1) {K : ℝ}
    (hK : ∀ ω, ‖X ω - E P X‖ ≤ K) (ω : Ω) : |proj P X θ ω| ≤ K := by
  unfold proj
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖θ‖ * ‖X ω - E P X‖ ≤ 1 * ‖X ω - E P X‖ :=
        mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
    _ ≤ K := by rw [one_mul]; exact hK ω

/-- Linear cleanliness gives the scalar hypothesis of `tail_upper` in every unit direction. -/
theorem LinClean.proj_sq {X : Ω → V} {M δ : ℝ} (h : LinClean P X M δ) {θ : V} (hθ : ‖θ‖ ≤ 1)
    (S : Ω → Prop) [DecidablePred S] (h1 : δ ≤ Pr P S) (h2 : Pr P S ≤ 1 / 2) :
    cmean P S (proj P X θ) ^ 2 ≤ M := by
  unfold proj
  rw [cmean_inner]
  have hc := h S h1 h2
  have hab := abs_real_inner_le_norm θ (cmean P S (fun ω => X ω - E P X))
  have : |⟪θ, cmean P S (fun ω => X ω - E P X)⟫| ≤ ‖cmean P S (fun ω => X ω - E P X)‖ :=
    hab.trans (by
      calc ‖θ‖ * ‖cmean P S (fun ω => X ω - E P X)‖
          ≤ 1 * ‖cmean P S (fun ω => X ω - E P X)‖ :=
            mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
        _ = _ := one_mul _)
  have := sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
  linarith

/-- The third-case inequality `δ K ≤ (1 - δ) √M` from `2 δ K^{4p} ≤ 1`, `K, M ≥ 1`, `p ≥ 1`. -/
theorem third_case_of_tiny {K M δ : ℝ} {p : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hδ : 0 < δ)
    (hp : 1 ≤ p) (htiny : 2 * δ * K ^ (4 * p) ≤ 1) : δ * K ≤ (1 - δ) * √M := by
  have hKp : K ≤ K ^ (4 * p) := le_self_pow₀ hK (by omega)
  have h1 : 2 * δ * K ≤ 1 := le_trans (by nlinarith) htiny
  have hδh : δ ≤ 1 / 2 := by nlinarith
  have hs : 1 ≤ √M := Real.one_le_sqrt.2 hM
  nlinarith

/-- **Eq. (clean-tail).** At a linearly clean node, with `‖X - E X‖ ≤ K` (the paper's
`|Y| ≤ 4R`, `K = 4R`), `K, M ≥ 1`, `p ≥ 1` and the first inequality of eq. (tiny)
`2 δ K^{4p} ≤ 1`: for every unit `θ`, `P(|Y| > √M) < 2δ` and `‖Y²‖_j ≤ 2M` for `1 ≤ j ≤ 2p`,
where `Y = ⟪θ, X - E X⟫`. (The paper states `≤ 2δ` for unit `θ`; the proof gives the strict
bound and works for every `‖θ‖ ≤ 1`.) -/
theorem clean_tail {X : Ω → V} {M δ : ℝ} (hlin : LinClean P X M δ) {θ : V} (hθ : ‖θ‖ ≤ 1)
    {K : ℝ} {p : ℕ} (hK : ∀ ω, ‖X ω - E P X‖ ≤ K) (hM : 1 ≤ M) (hK1 : 1 ≤ K) (hδ : 0 < δ)
    (hp : 1 ≤ p) (htiny : 2 * δ * K ^ (4 * p) ≤ 1) :
    Pr P (fun ω => √M < |proj P X θ ω|) < 2 * δ ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 2 * p → mom P j (fun ω => proj P X θ ω ^ 2) ≤ 2 * M := by
  have hθ1 : ‖θ‖ ≤ 1 := hθ
  have htail := tail_two_sided P (proj P X θ) (E_proj P X θ) (abs_proj_le P X hθ1 hK)
    (by linarith) hδ (third_case_of_tiny hK1 hM hδ hp htiny) (hlin.proj_sq P hθ1)
  refine ⟨htail, fun j hj hjp => ?_⟩
  refine tail_moment P (proj P X θ) (abs_proj_le P X hθ1 hK) (by linarith) htail.le hj ?_
  have h1 : K ^ (2 * j) ≤ K ^ (4 * p) := pow_le_pow_right₀ hK1 (by omega)
  have h2 : 1 ≤ M ^ j := one_le_pow₀ hM
  nlinarith

end Clean

/-! ## Part 4. Child events of mass at least `√δ` -/

section Child

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem esum_affine (S : Ω → Prop) [DecidablePred S] (f g : Ω → ℝ) (d c : ℝ) :
    esum P S (fun ω => f ω + d * g ω + c) = esum P S f + d * esum P S g + Pr P S * c := by
  unfold esum Pr
  simp only [smul_eq_mul]
  calc ∑ ω ∈ univ.filter S, P.μ ω * (f ω + d * g ω + c)
      = ∑ ω ∈ univ.filter S, (P.μ ω * f ω + d * (P.μ ω * g ω) + P.μ ω * c) :=
        sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]

theorem cmean_sub_const (S : Ω → Prop) [DecidablePred S] (f : Ω → V) (v : V)
    (hS : Pr P S ≠ 0) : cmean P S (fun ω => f ω - v) = cmean P S f - v := by
  unfold cmean
  rw [esum_sub, esum_const, smul_sub, smul_smul, inv_mul_cancel₀ hS, one_smul]

theorem esum_sub_cmean (S : Ω → Prop) [DecidablePred S] (X : Ω → V) (hS : Pr P S ≠ 0) :
    esum P S (fun ω => X ω - cmean P S X) = 0 := by
  rw [esum_sub, esum_const]
  unfold cmean
  rw [smul_smul, mul_inv_cancel₀ hS, one_smul, sub_self]

/-- The tail bound in every direction of norm at most one, from linear cleanliness. -/
theorem LinClean.tail {X : Ω → V} {M δ : ℝ} (hlin : LinClean P X M δ) {K : ℝ} {p : ℕ}
    (hK : ∀ ω, ‖X ω - E P X‖ ≤ K) (hM : 1 ≤ M) (hK1 : 1 ≤ K) (hδ : 0 < δ) (hp : 1 ≤ p)
    (htiny : 2 * δ * K ^ (4 * p) ≤ 1) (θ : V) (hθ : ‖θ‖ ≤ 1) :
    Pr P (fun ω => √M < |proj P X θ ω|) ≤ 2 * δ :=
  (clean_tail P hlin hθ hK hM hK1 hδ hp htiny).1.le

/-- **Child-event bound.** On an event of conditional mass at least `√δ`, the second moment of
`Y = ⟪θ, X - E X⟫` about the parent mean is at most `M + 2√δ K² ≤ 2M`. -/
theorem child_second_moment {X : Ω → V} {M δ K : ℝ} {θ : V} (hθ : ‖θ‖ ≤ 1)
    (hK : ∀ ω, ‖X ω - E P X‖ ≤ K) (hM : 0 ≤ M) (hδ : 0 < δ)
    (htail : Pr P (fun ω => √M < |proj P X θ ω|) ≤ 2 * δ) (hchild : 2 * √δ * K ^ 2 ≤ M)
    (S : Ω → Prop) [DecidablePred S] (hS : √δ ≤ Pr P S) :
    cmean P S (fun ω => proj P X θ ω ^ 2) ≤ 2 * M := by
  have hsd : 0 < √δ := Real.sqrt_pos.2 hδ
  have hSpos : 0 < Pr P S := lt_of_lt_of_le hsd hS
  have hpt : ∀ ω, S ω → proj P X θ ω ^ 2
      ≤ 0 + K ^ 2 * (if √M < |proj P X θ ω| then (1 : ℝ) else 0) + M := by
    intro ω _
    split_ifs with h
    · have := pow_le_pow_left₀ (abs_nonneg _) (abs_proj_le P X hθ hK ω) 2
      rw [sq_abs] at this
      linarith
    · rw [not_lt] at h
      have := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, Real.sq_sqrt hM] at this
      linarith
  have h1 := esum_le_of_le P S hpt
  rw [esum_affine] at h1
  have h0 : esum P S (fun _ => (0 : ℝ)) = 0 := by rw [esum_const, smul_zero]
  rw [h0] at h1
  have h2 : esum P S (fun ω => if √M < |proj P X θ ω| then (1 : ℝ) else 0)
      ≤ Pr P (fun ω => √M < |proj P X θ ω|) := by
    rw [Pr_eq_E]
    exact esum_le_E P S fun ω => by split_ifs <;> norm_num
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  have h3 : esum P S (fun ω => proj P X θ ω ^ 2) ≤ 2 * M * Pr P S := by
    have e1 : M * √δ ≤ M * Pr P S := mul_le_mul_of_nonneg_left hS hM
    have e2 : 2 * √δ * K ^ 2 * √δ ≤ M * √δ := mul_le_mul_of_nonneg_right hchild hsd.le
    have e3 : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
    have e4 : K ^ 2 * esum P S (fun ω => if √M < |proj P X θ ω| then (1 : ℝ) else 0)
        ≤ K ^ 2 * (2 * δ) := mul_le_mul_of_nonneg_left (h2.trans htail) hK2
    nlinarith
  unfold cmean
  rw [smul_eq_mul, inv_mul_le_iff₀ hSpos]
  linarith

/-- **Mean shift.** On an event of mass at least `√δ`, `‖E[X | S] - E X‖² ≤ 2M`. For the paper's
`X = (A, D)` this is `‖m‖² + ‖w‖² ≤ 2M` (see `pair_norm_sq`). -/
theorem child_mean_shift {X : Ω → V} {M δ K : ℝ} (hK : ∀ ω, ‖X ω - E P X‖ ≤ K) (hM : 0 ≤ M)
    (hδ : 0 < δ) (htail : ∀ θ : V, ‖θ‖ ≤ 1 → Pr P (fun ω => √M < |proj P X θ ω|) ≤ 2 * δ)
    (hchild : 2 * √δ * K ^ 2 ≤ M) (S : Ω → Prop) [DecidablePred S] (hS : √δ ≤ Pr P S) :
    ‖cmean P S X - E P X‖ ^ 2 ≤ 2 * M := by
  have hSpos : 0 < Pr P S := lt_of_lt_of_le (Real.sqrt_pos.2 hδ) hS
  rw [← cmean_sub_const P S X (E P X) hSpos.ne']
  by_cases hv : cmean P S (fun ω => X ω - E P X) = 0
  · rw [hv, norm_zero]
    norm_num
    linarith
  have hθ : ‖(‖cmean P S (fun ω => X ω - E P X)‖⁻¹ : ℝ) • cmean P S (fun ω => X ω - E P X)‖ = 1 :=
    norm_smul_inv_norm hv
  have hproj : cmean P S (proj P X
      ((‖cmean P S (fun ω => X ω - E P X)‖⁻¹ : ℝ) • cmean P S (fun ω => X ω - E P X)))
      = ‖cmean P S (fun ω => X ω - E P X)‖ := by
    unfold proj
    rw [cmean_inner, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have : ‖cmean P S (fun ω => X ω - E P X)‖ ≠ 0 := norm_ne_zero_iff.2 hv
    field_simp
  have h1 := cmean_sq_le P S (proj P X
      ((‖cmean P S (fun ω => X ω - E P X)‖⁻¹ : ℝ) • cmean P S (fun ω => X ω - E P X))) hSpos
  rw [hproj] at h1
  exact h1.trans (child_second_moment P hθ.le hK hM hδ (htail _ hθ.le) hchild S hS)

/-- Variance about the conditional mean is at most the second moment about any point. -/
theorem esum_var_le (S : Ω → Prop) [DecidablePred S] (X : Ω → V) (u z : V)
    (hS : Pr P S ≠ 0) :
    esum P S (fun ω => ⟪u, X ω - cmean P S X⟫ ^ 2) ≤ esum P S (fun ω => ⟪u, X ω - z⟫ ^ 2) := by
  have h0 : esum P S (fun ω => ⟪u, X ω - cmean P S X⟫) = 0 := by
    rw [esum_inner, esum_sub_cmean P S X hS, inner_zero_right]
  have hpt : (fun ω => ⟪u, X ω - z⟫ ^ 2) = fun ω => ⟪u, X ω - cmean P S X⟫ ^ 2
      + (2 * ⟪u, cmean P S X - z⟫) * ⟪u, X ω - cmean P S X⟫ + ⟪u, cmean P S X - z⟫ ^ 2 := by
    funext ω
    have : X ω - z = (X ω - cmean P S X) + (cmean P S X - z) := by abel
    rw [this, inner_add_right]
    ring
  rw [hpt, esum_affine, h0, mul_zero, add_zero]
  have := Pr_nonneg P S
  nlinarith [sq_nonneg ⟪u, cmean P S X - z⟫]

/-- Second moment about the child mean is at most `2M` in every direction of norm `≤ 1`. -/
theorem child_var_le {X : Ω → V} {M δ K : ℝ} {u : V} (hu : ‖u‖ ≤ 1)
    (hK : ∀ ω, ‖X ω - E P X‖ ≤ K) (hM : 0 ≤ M) (hδ : 0 < δ)
    (htail : Pr P (fun ω => √M < |proj P X u ω|) ≤ 2 * δ) (hchild : 2 * √δ * K ^ 2 ≤ M)
    (S : Ω → Prop) [DecidablePred S] (hS : √δ ≤ Pr P S) :
    cmean P S (fun ω => ⟪u, X ω - cmean P S X⟫ ^ 2) ≤ 2 * M := by
  have hSpos : 0 < Pr P S := lt_of_lt_of_le (Real.sqrt_pos.2 hδ) hS
  refine le_trans ?_ (child_second_moment P hu hK hM hδ htail hchild S hS)
  unfold cmean proj
  simp only [smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (esum_var_le P S X u (E P X) hSpos.ne')
    (inv_nonneg.2 hSpos.le)

/-- **Cross-covariance on a child event, bilinear form.** For directions `u, w` of norm
`≤ 1`, `|E[⟪u, X - c⟫⟪w, X - c⟫ | S]| ≤ 2M`, where `c = E[X | S]` and `P(S) ≥ √δ`. -/
theorem child_cov_bilinear {X : Ω → V} {M δ K : ℝ} (hK : ∀ ω, ‖X ω - E P X‖ ≤ K)
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (htail : ∀ θ : V, ‖θ‖ ≤ 1 → Pr P (fun ω => √M < |proj P X θ ω|) ≤ 2 * δ)
    (hchild : 2 * √δ * K ^ 2 ≤ M) (S : Ω → Prop) [DecidablePred S] (hS : √δ ≤ Pr P S)
    {u w : V} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |cmean P S (fun ω => ⟪u, X ω - cmean P S X⟫ * ⟪w, X ω - cmean P S X⟫)| ≤ 2 * M := by
  have h1 := child_var_le P hu hK hM hδ (htail u hu) hchild S hS
  have h2 := child_var_le P hw hK hM hδ (htail w hw) hchild S hS
  have hcs := cmean_mul_sq_le P S (fun ω => ⟪u, X ω - cmean P S X⟫)
    (fun ω => ⟪w, X ω - cmean P S X⟫)
  have hSpos : 0 < Pr P S := lt_of_lt_of_le (Real.sqrt_pos.2 hδ) hS
  have hn1 : 0 ≤ cmean P S (fun ω => ⟪u, X ω - cmean P S X⟫ ^ 2) := by
    unfold cmean esum
    exact smul_nonneg (inv_nonneg.2 hSpos.le)
      (sum_nonneg fun ω _ => smul_nonneg (P.nonneg ω) (sq_nonneg _))
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  calc _ ≤ _ := hcs
    _ ≤ (2 * M) * (2 * M) := mul_le_mul h1 h2 (by
          unfold cmean esum
          exact smul_nonneg (inv_nonneg.2 hSpos.le)
            (sum_nonneg fun ω _ => smul_nonneg (P.nonneg ω) (sq_nonneg _))) (by linarith)
    _ = (2 * M) ^ 2 := by ring

end Child

/-! ## Part 5. The pair `(A, D)`: coordinates in an orthonormal basis, covariance matrices -/

section Pair

open Matrix
open scoped Matrix.Norms.L2Operator

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (b : OrthonormalBasis (ι ⊕ κ) ℝ V)

/-- The `A`-block of a vector of the combined space. -/
def coordA (v : V) : ι → ℝ := fun i => ⟪b (Sum.inl i), v⟫

/-- The `D`-block of a vector of the combined space. -/
def coordD (v : V) : κ → ℝ := fun j => ⟪b (Sum.inr j), v⟫

/-- The squared norm of the combined vector is `‖A-block‖² + ‖D-block‖²`. -/
theorem pair_norm_sq (v : V) :
    ‖(WithLp.toLp 2 (coordA b v) : EuclideanSpace ℝ ι)‖ ^ 2
      + ‖(WithLp.toLp 2 (coordD b v) : EuclideanSpace ℝ κ)‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← b.sum_sq_norm_inner_right v, Fintype.sum_sum_type]
  simp [coordA, coordD, Real.norm_eq_abs, sq_abs]

theorem coordA_sub (v w : V) : coordA b (v - w) = coordA b v - coordA b w := by
  funext i; simp [coordA, inner_sub_right]

theorem coordD_sub (v w : V) : coordD b (v - w) = coordD b v - coordD b w := by
  funext j; simp [coordD, inner_sub_right]

/-- Embedding of the `A`-block. -/
def embA (α : ι → ℝ) : V := ∑ i, α i • b (Sum.inl i)

/-- Embedding of the `D`-block. -/
def embD (β : κ → ℝ) : V := ∑ j, β j • b (Sum.inr j)

theorem inner_embA (α : ι → ℝ) (v : V) : ⟪embA b α, v⟫ = α ⬝ᵥ coordA b v := by
  unfold embA coordA dotProduct
  rw [sum_inner]
  simp [real_inner_smul_left]

theorem inner_embD (β : κ → ℝ) (v : V) : ⟪embD b β, v⟫ = β ⬝ᵥ coordD b v := by
  unfold embD coordD dotProduct
  rw [sum_inner]
  simp [real_inner_smul_left]

theorem coordA_embA (α : ι → ℝ) : coordA b (embA b α) = α := by
  funext i
  unfold coordA embA
  rw [inner_sum]
  simp [real_inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]

theorem coordD_embD (β : κ → ℝ) : coordD b (embD b β) = β := by
  funext j
  unfold coordD embD
  rw [inner_sum]
  simp [real_inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]

theorem norm_toLp_sq (α : ι → ℝ) :
    ‖(WithLp.toLp 2 α : EuclideanSpace ℝ ι)‖ ^ 2 = α ⬝ᵥ α := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

theorem norm_embA (α : ι → ℝ) : ‖embA b α‖ = ‖(WithLp.toLp 2 α : EuclideanSpace ℝ ι)‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_toLp_sq,
    ← real_inner_self_eq_norm_sq, inner_embA, coordA_embA]

theorem norm_embD (β : κ → ℝ) : ‖embD b β‖ = ‖(WithLp.toLp 2 β : EuclideanSpace ℝ κ)‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_toLp_sq,
    ← real_inner_self_eq_norm_sq, inner_embD, coordD_embD]

/-- Operator norm from the bilinear form: if `αᵀ C β ≤ c ‖α‖ ‖β‖` for all `α, β`, then
`‖C‖_op ≤ c` (Mathlib's `L2Operator` norm, as in `Potential.opBall`). -/
theorem l2_opNorm_le_of_dot (C : Matrix ι κ ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (α : ι → ℝ) (β : κ → ℝ), α ⬝ᵥ (C *ᵥ β)
      ≤ c * ‖(WithLp.toLp 2 α : EuclideanSpace ℝ ι)‖ * ‖(WithLp.toLp 2 β : EuclideanSpace ℝ κ)‖) :
    ‖C‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have hx : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := κ)).trans
      LinearMap.toContinuousLinearMap C) x = WithLp.toLp 2 (C *ᵥ x.ofLp) := rfl
  rw [hx]
  have h1 := h (C *ᵥ x.ofLp) x.ofLp
  rw [WithLp.toLp_ofLp] at h1
  have h2 := norm_toLp_sq (C *ᵥ x.ofLp)
  set n := ‖(WithLp.toLp 2 (C *ᵥ x.ofLp) : EuclideanSpace ℝ ι)‖
  have hn : 0 ≤ n := norm_nonneg _
  rcases hn.lt_or_eq with hpos | hzero
  · have : n * n ≤ (c * ‖x‖) * n := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  · rw [← hzero]
    positivity

theorem cmean_sum (S : Ω → Prop) [DecidablePred S] {α : Type*} (s : Finset α)
    (F : α → Ω → ℝ) : cmean P S (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, cmean P S (F i) := by
  unfold cmean esum
  simp_rw [smul_sum]
  rw [sum_comm]

theorem cmean_mul_left (S : Ω → Prop) [DecidablePred S] (c : ℝ) (f : Ω → ℝ) :
    cmean P S (fun ω => c * f ω) = c * cmean P S f := by
  unfold cmean esum
  simp only [smul_eq_mul]
  rw [mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The cross-covariance of the `A`- and `D`-blocks of `X` on the event `S`
(about the conditional mean on `S`). With `S = True` it is the node's `C₀`. -/
def covOn (S : Ω → Prop) [DecidablePred S] (X : Ω → V) : Matrix ι κ ℝ :=
  Matrix.of fun i j => cmean P S (fun ω =>
    coordA b (X ω - cmean P S X) i * coordD b (X ω - cmean P S X) j)

theorem dot_covOn (S : Ω → Prop) [DecidablePred S] (X : Ω → V) (α : ι → ℝ) (β : κ → ℝ) :
    α ⬝ᵥ (covOn P b S X *ᵥ β) = cmean P S (fun ω =>
      ⟪embA b α, X ω - cmean P S X⟫ * ⟪embD b β, X ω - cmean P S X⟫) := by
  simp_rw [inner_embA, inner_embD]
  unfold dotProduct
  simp_rw [sum_mul_sum]
  rw [cmean_sum]
  simp_rw [cmean_sum]
  unfold mulVec dotProduct covOn
  simp only [Matrix.of_apply]
  rw [sum_congr rfl fun i _ => mul_sum _ _ _]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show (fun ω => α i * coordA b (X ω - cmean P S X) i * (β j * coordD b (X ω - cmean P S X) j))
      = fun ω => (α i * β j) * (coordA b (X ω - cmean P S X) i * coordD b (X ω - cmean P S X) j)
      from funext fun ω => by ring, cmean_mul_left]
  ring

/-- Bilinear bound with arbitrary directions: `|E[⟪u, X-c⟫⟪w, X-c⟫ | S]| ≤ 2M ‖u‖ ‖w‖`. -/
theorem child_cov_bilinear' {X : Ω → V} {M δ K : ℝ} (hK : ∀ ω, ‖X ω - E P X‖ ≤ K)
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (htail : ∀ θ : V, ‖θ‖ ≤ 1 → Pr P (fun ω => √M < |proj P X θ ω|) ≤ 2 * δ)
    (hchild : 2 * √δ * K ^ 2 ≤ M) (S : Ω → Prop) [DecidablePred S] (hS : √δ ≤ Pr P S)
    (u w : V) :
    |cmean P S (fun ω => ⟪u, X ω - cmean P S X⟫ * ⟪w, X ω - cmean P S X⟫)|
      ≤ 2 * M * ‖u‖ * ‖w‖ := by
  by_cases hu : u = 0
  · subst hu
    simp only [inner_zero_left, zero_mul, norm_zero, mul_zero]
    rw [show (fun _ : Ω => (0 : ℝ)) = fun _ => (0 : ℝ) * 0 by simp, cmean_mul_left]
    simp
  by_cases hw : w = 0
  · subst hw
    simp only [inner_zero_left, mul_zero, norm_zero]
    rw [show (fun _ : Ω => (0 : ℝ)) = fun _ => (0 : ℝ) * 0 by simp, cmean_mul_left]
    simp
  have hu1 : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := norm_smul_inv_norm hu
  have hw1 : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := norm_smul_inv_norm hw
  have hb := child_cov_bilinear P hK hM hδ htail hchild S hS hu1.le hw1.le
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hfun : (fun ω => ⟪u, X ω - cmean P S X⟫ * ⟪w, X ω - cmean P S X⟫)
      = fun ω => (‖u‖ * ‖w‖) * (⟪(‖u‖⁻¹ : ℝ) • u, X ω - cmean P S X⟫
          * ⟪(‖w‖⁻¹ : ℝ) • w, X ω - cmean P S X⟫) := by
    funext ω
    rw [real_inner_smul_left, real_inner_smul_left]
    field_simp
  rw [hfun, cmean_mul_left, abs_mul, abs_of_nonneg (by positivity)]
  calc ‖u‖ * ‖w‖ * |cmean P S (fun ω => ⟪(‖u‖⁻¹ : ℝ) • u, X ω - cmean P S X⟫
          * ⟪(‖w‖⁻¹ : ℝ) • w, X ω - cmean P S X⟫)|
      ≤ ‖u‖ * ‖w‖ * (2 * M) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2 * M * ‖u‖ * ‖w‖ := by ring

/-- **Operator norm of the child cross-covariance.** On every child event of mass `≥ √δ` at a
linearly clean node, `‖C₀'‖_op ≤ 2M`. -/
theorem child_cov_opNorm {X : Ω → V} {M δ K : ℝ} (hK : ∀ ω, ‖X ω - E P X‖ ≤ K)
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (htail : ∀ θ : V, ‖θ‖ ≤ 1 → Pr P (fun ω => √M < |proj P X θ ω|) ≤ 2 * δ)
    (hchild : 2 * √δ * K ^ 2 ≤ M) (S : Ω → Prop) [DecidablePred S] (hS : √δ ≤ Pr P S) :
    ‖covOn P b S X‖ ≤ 2 * M := by
  refine l2_opNorm_le_of_dot _ (by linarith) fun α β => ?_
  rw [dot_covOn]
  refine (le_abs_self _).trans ?_
  have := child_cov_bilinear' P hK hM hδ htail hchild S hS (embA b α) (embD b β)
  rwa [norm_embA, norm_embD] at this

/-- **Mean shift in block form**: `‖m‖² + ‖w‖² ≤ 2M` on every child event of mass `≥ √δ`, where
`m, w` are the `A`- and `D`-blocks of `E[X | S] - E X`. -/
theorem child_shift_blocks {X : Ω → V} {M δ K : ℝ} (hK : ∀ ω, ‖X ω - E P X‖ ≤ K)
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (htail : ∀ θ : V, ‖θ‖ ≤ 1 → Pr P (fun ω => √M < |proj P X θ ω|) ≤ 2 * δ)
    (hchild : 2 * √δ * K ^ 2 ≤ M) (S : Ω → Prop) [DecidablePred S] (hS : √δ ≤ Pr P S) :
    ‖(WithLp.toLp 2 (coordA b (cmean P S X - E P X)) : EuclideanSpace ℝ ι)‖ ^ 2
      + ‖(WithLp.toLp 2 (coordD b (cmean P S X - E P X)) : EuclideanSpace ℝ κ)‖ ^ 2 ≤ 2 * M := by
  rw [pair_norm_sq]
  exact child_mean_shift P hK hM hδ htail hchild S hS

theorem Pr_true : Pr P (fun _ => True) = 1 := by
  unfold Pr
  rw [filter_true, P.sum_one]

theorem cmean_true {W : Type*} [AddCommGroup W] [Module ℝ W] (f : Ω → W) :
    cmean P (fun _ => True) f = E P f := by
  unfold cmean esum
  rw [Pr_true, inv_one, one_smul, filter_true]
  rfl

/-- The parent covariance `C₀` (event `True`, mass `1 ≥ √δ`) also has `‖C₀‖_op ≤ 2M`. -/
theorem parent_cov_opNorm {X : Ω → V} {M δ K : ℝ} (hK : ∀ ω, ‖X ω - E P X‖ ≤ K)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (htail : ∀ θ : V, ‖θ‖ ≤ 1 → Pr P (fun ω => √M < |proj P X θ ω|) ≤ 2 * δ)
    (hchild : 2 * √δ * K ^ 2 ≤ M) :
    ‖covOn P b (fun _ => True) X‖ ≤ 2 * M :=
  child_cov_opNorm P b hK hM hδ htail hchild _ (by
    rw [Pr_true]; exact Real.sqrt_le_one.mpr hδ1)

end Pair

/-! ## Part 6. The merging rule -/

section Merge

variable {β : Type} [Fintype β] [DecidableEq β]

theorem sum_bin_mass (bin : Ω → β) : ∑ k, Pr P (fun ω => bin ω = k) = 1 := by
  simp_rw [Pr_eq_E]
  rw [← E_sum P univ (fun k ω => if bin ω = k then (1 : ℝ) else 0)]
  have : (fun ω => ∑ k, if bin ω = k then (1 : ℝ) else 0) = fun _ => 1 := by
    funext ω
    rw [sum_ite_eq]
    simp
  rw [this, E_const]

/-- The merged report: a bin of mass `< s` is reported as `kstar`. -/
def mergeBin (bin : Ω → β) (s : ℝ) (kstar : β) (ω : Ω) : β :=
  if Pr P (fun ω' => bin ω' = bin ω) < s then kstar else bin ω

theorem exists_max_bin (bin : Ω → β) [Nonempty β] :
    ∃ kstar, ∀ k, Pr P (fun ω => bin ω = k) ≤ Pr P (fun ω => bin ω = kstar) := by
  obtain ⟨k, -, hk⟩ := exists_max_image univ (fun k => Pr P (fun ω => bin ω = k)) univ_nonempty
  exact ⟨k, fun k' => hk k' (mem_univ _)⟩

/-- The most probable bin has mass at least `1 / #bins`. -/
theorem max_bin_mass_ge (bin : Ω → β) (kstar : β)
    (hmax : ∀ k, Pr P (fun ω => bin ω = k) ≤ Pr P (fun ω => bin ω = kstar)) :
    1 ≤ (Fintype.card β : ℝ) * Pr P (fun ω => bin ω = kstar) := by
  rw [← sum_bin_mass P bin]
  calc ∑ k, Pr P (fun ω => bin ω = k) ≤ ∑ _k : β, Pr P (fun ω => bin ω = kstar) :=
        sum_le_sum fun k _ => hmax k
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Merging rule.** With at most `N` bins (`#β ≤ N`) and `N s < 1` (the paper: `N = R^8`,
`s = √δ`), merging every bin of mass `< s` into a most probable bin `kstar` leaves every reported
bin with mass `≥ s`, and the misreport probability is at most `N s`. -/
theorem merge_rule (bin : Ω → β) {s N : ℝ} (hs0 : 0 ≤ s) (hN : (Fintype.card β : ℝ) ≤ N)
    (hNs : N * s < 1) (kstar : β)
    (hmax : ∀ k, Pr P (fun ω => bin ω = k) ≤ Pr P (fun ω => bin ω = kstar)) :
    (∀ ω, s ≤ Pr P (fun ω' => mergeBin P bin s kstar ω' = mergeBin P bin s kstar ω)) ∧
      Pr P (fun ω => mergeBin P bin s kstar ω ≠ bin ω) ≤ N * s := by
  have hcs : (Fintype.card β : ℝ) * s < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hN hs0) hNs
  have hk : s < Pr P (fun ω => bin ω = kstar) := by
    have h1 := max_bin_mass_ge P bin kstar hmax
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_le_mul_of_nonneg_left hcon (Nat.cast_nonneg (Fintype.card β))
    linarith
  have hstar : Pr P (fun ω => bin ω = kstar)
      ≤ Pr P (fun ω' => mergeBin P bin s kstar ω' = kstar) := by
    refine Pr_mono P fun ω' h => ?_
    unfold mergeBin
    split_ifs
    · rfl
    · exact h
  refine ⟨fun ω => ?_, ?_⟩
  · by_cases h : Pr P (fun ω' => bin ω' = bin ω) < s
    · have e : mergeBin P bin s kstar ω = kstar := by simp [mergeBin, h]
      rw [e]
      exact hk.le.trans hstar
    · have e : mergeBin P bin s kstar ω = bin ω := by simp [mergeBin, h]
      rw [e]
      rw [not_lt] at h
      refine h.trans (Pr_mono P fun ω' h' => ?_)
      have hb : ¬ Pr P (fun ω'' => bin ω'' = bin ω') < s := by
        rw [h']
        exact not_lt.2 h
      simp only [mergeBin, hb, ite_false]
      exact h'
  · have h1 : Pr P (fun ω => mergeBin P bin s kstar ω ≠ bin ω)
        ≤ Pr P (fun ω => Pr P (fun ω' => bin ω' = bin ω) < s) := by
      refine Pr_mono P fun ω h => ?_
      by_contra hc
      exact h (by simp [mergeBin, hc])
    have h2 : Pr P (fun ω => Pr P (fun ω' => bin ω' = bin ω) < s)
        = ∑ k, (if Pr P (fun ω => bin ω = k) < s then (1 : ℝ) else 0)
            * Pr P (fun ω => bin ω = k) := by
      rw [Pr_eq_E]
      have hpt : (fun ω => if Pr P (fun ω' => bin ω' = bin ω) < s then (1 : ℝ) else 0)
          = fun ω => ∑ k, (if Pr P (fun ω => bin ω = k) < s then (1 : ℝ) else 0)
              * (if bin ω = k then (1 : ℝ) else 0) := by
        funext ω
        simp only [mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq]
        simp
      rw [hpt, E_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [E_mul_left, ← Pr_eq_E]
    have h3 : ∑ k, (if Pr P (fun ω => bin ω = k) < s then (1 : ℝ) else 0)
        * Pr P (fun ω => bin ω = k) ≤ ∑ _k : β, s := by
      refine sum_le_sum fun k _ => ?_
      split_ifs with hk'
      · rw [one_mul]; exact hk'.le
      · rw [zero_mul]; exact hs0
    rw [sum_const, card_univ, nsmul_eq_mul] at h3
    have h4 : (Fintype.card β : ℝ) * s ≤ N * s := mul_le_mul_of_nonneg_right hN hs0
    linarith

end Merge

/-! ## Part 7. Cleanup energy gains (Lemma 4.1, first two claims) -/

section Gain

open Matrix XorFG.Potential
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Parent mean vector. -/
def meanV {α : Type} (A : Ω → α → ℝ) : α → ℝ := fun i => E P (fun ω => A ω i)

/-- Child mean vector (`π` labels the children). -/
def condV {α : Type} (π : Ω → ℕ) (A : Ω → α → ℝ) (ω : Ω) : α → ℝ :=
  fun i => condE P π (fun ω' => A ω' i) ω

/-- Parent cross-covariance `C₀ = E[(A - a)(D - b)ᵀ]`. -/
def covE (A : Ω → ι → ℝ) (D : Ω → κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => E P (fun ω => (A ω i - meanV P A i) * (D ω j - meanV P D j))

/-- Child cross-covariance `C₀' = E[(A - a')(D - b')ᵀ | child]`. -/
def covC (π : Ω → ℕ) (A : Ω → ι → ℝ) (D : Ω → κ → ℝ) (ω : Ω) : Matrix ι κ ℝ :=
  Matrix.of fun i j =>
    condE P π (fun ω' => (A ω' i - condV P π A ω' i) * (D ω' j - condV P π D ω' j)) ω

/-- One player's part of `F` (eq. (F-pot)): `Φ(C)/L + 2‖a‖² + 2‖b‖²`. -/
def Fpair (L : ℝ) (C : Matrix ι κ ℝ) (a : ι → ℝ) (d : κ → ℝ) : ℝ :=
  pairPot (opBall ι κ L) L (toFrob C) (WithLp.toLp 2 a : EuclideanSpace ℝ ι)
    (WithLp.toLp 2 d : EuclideanSpace ℝ κ)

/-- `ΔF` on the child of `ω` (only the refining player's pair moves). -/
def dF (L : ℝ) (π : Ω → ℕ) (A : Ω → ι → ℝ) (D : Ω → κ → ℝ) (ω : Ω) : ℝ :=
  Fpair L (covC P π A D ω) (condV P π A ω) (condV P π D ω)
    - Fpair L (covE P A D) (meanV P A) (meanV P D)

theorem wprod {α : Type} (s : Finset α) (w f g : α → ℝ) (hw : ∑ x ∈ s, w x = 1) (c d : ℝ) :
    ∑ x ∈ s, w x * ((f x - c) * (g x - d))
      = ∑ x ∈ s, w x * (f x * g x) - d * ∑ x ∈ s, w x * f x - c * ∑ x ∈ s, w x * g x
        + c * d := by
  have : ∀ x ∈ s, w x * ((f x - c) * (g x - d))
      = w x * (f x * g x) - d * (w x * f x) - c * (w x * g x) + c * d * w x :=
    fun x _ => by ring
  rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, ← mul_sum, hw, mul_one]

theorem condE_real (π : Ω → ℕ) (f : Ω → ℝ) (ω : Ω) :
    condE P π f ω = ∑ ω' ∈ atom π ω, ((mass P π ω)⁻¹ * P.μ ω') * f ω' := by
  rw [condE_eq_wsum]
  rfl

theorem condE_prod_const (π : Ω → ℕ) (f g : Ω → ℝ) (c d : ℝ) (ω : Ω) :
    condE P π (fun ω' => (f ω' - c) * (g ω' - d)) ω
      = condE P π (fun ω' => f ω' * g ω') ω - d * condE P π f ω - c * condE P π g ω
        + c * d := by
  simp only [condE_real]
  exact wprod _ _ _ _ (wsum_weights_sum P π ω) c d

theorem condE_cov (π : Ω → ℕ) (f g : Ω → ℝ) (ω : Ω) :
    condE P π (fun ω' => (f ω' - condE P π f ω') * (g ω' - condE P π g ω')) ω
      = condE P π (fun ω' => f ω' * g ω') ω - condE P π f ω * condE P π g ω := by
  have : condE P π (fun ω' => (f ω' - condE P π f ω') * (g ω' - condE P π g ω')) ω
      = condE P π (fun ω' => (f ω' - condE P π f ω) * (g ω' - condE P π g ω)) ω := by
    rw [condE_real P π (fun ω' => (f ω' - condE P π f ω') * (g ω' - condE P π g ω')) ω,
      condE_real P π (fun ω' => (f ω' - condE P π f ω) * (g ω' - condE P π g ω)) ω]
    refine sum_congr rfl fun ω' hω' => ?_
    rw [condE_meas P π f ω' ω (mem_atom.1 hω'), condE_meas P π g ω' ω (mem_atom.1 hω')]
  rw [this, condE_prod_const]
  ring

theorem E_prod_const (f g : Ω → ℝ) (c d : ℝ) :
    E P (fun ω => (f ω - c) * (g ω - d))
      = E P (fun ω => f ω * g ω) - d * E P f - c * E P g + c * d := by
  simp only [E_real]
  exact wprod _ _ _ _ P.sum_one c d

theorem covC_add (π : Ω → ℕ) (A : Ω → ι → ℝ) (D : Ω → κ → ℝ) (ω : Ω) :
    covC P π A D ω + vecMulVec (condV P π A ω) (condV P π D ω)
      = Matrix.of fun i j => condE P π (fun ω' => A ω' i * D ω' j) ω := by
  ext i j
  simp only [covC, condV, Matrix.add_apply, Matrix.of_apply, vecMulVec_apply]
  rw [condE_cov]
  ring

theorem covE_add (A : Ω → ι → ℝ) (D : Ω → κ → ℝ) :
    covE P A D + vecMulVec (meanV P A) (meanV P D)
      = Matrix.of fun i j => E P (fun ω => A ω i * D ω j) := by
  ext i j
  simp only [covE, meanV, Matrix.add_apply, Matrix.of_apply, vecMulVec_apply]
  rw [E_prod_const]
  ring

theorem sum_mu_condE_sub (π : Ω → ℕ) (f : Ω → ℝ) :
    ∑ ω, P.μ ω * (condE P π f ω - E P f) = 0 := by
  have h := E_condE P π f
  rw [E_real] at h
  simp only [mul_sub, sum_sub_distrib, h, ← sum_mul, P.sum_one, one_mul, E_real, sub_self]

/-- **Eq. (F-drift)** for the refining player, from `Potential.matrix_pair_drift`:
`E[ΔF] ≥ E[‖m‖² + ‖w‖² + 𝒟/L]` for any maximizer `G₀` of `Φ(C₀)`. -/
theorem drift_ineq (π : Ω → ℕ) (A : Ω → ι → ℝ) (D : Ω → κ → ℝ) {L : ℝ} (hL : 0 < L)
    (G₀ : Matrix ι κ ℝ)
    (hG₀ : IsPotMaximizer (opBall ι κ L) (toFrob (covE P A D)) (toFrob G₀)) :
    E P (fun ω => ‖(WithLp.toLp 2 (condV P π A ω - meanV P A) : EuclideanSpace ℝ ι)‖ ^ 2
        + ‖(WithLp.toLp 2 (condV P π D ω - meanV P D) : EuclideanSpace ℝ κ)‖ ^ 2
        + bregman (opBall ι κ L) (toFrob (covE P A D)) (toFrob (covC P π A D ω)) (toFrob G₀) / L)
      ≤ E P (dF P L π A D) := by
  have hU : ∑ ω, P.μ ω • ((covC P π A D ω + vecMulVec (condV P π A ω) (condV P π D ω))
      - (covE P A D + vecMulVec (meanV P A) (meanV P D))) = 0 := by
    simp_rw [covC_add, covE_add]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
      smul_eq_mul, Matrix.zero_apply]
    exact sum_mu_condE_sub P π _
  have hm : ∑ ω, P.μ ω • (condV P π A ω - meanV P A) = 0 := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply,
      condV, meanV]
    exact sum_mu_condE_sub P π _
  have hw : ∑ ω, P.μ ω • (condV P π D ω - meanV P D) = 0 := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply,
      condV, meanV]
    exact sum_mu_condE_sub P π _
  have key := matrix_pair_drift univ P.μ (fun ω _ => P.nonneg ω) hL (covE P A D) G₀ hG₀
    (meanV P A) (meanV P D) (covC P π A D) (condV P π A) (condV P π D) hU hm hw
  simpa only [E_real, dF, Fpair] using key

/-- A maximizer of `Φ(C₀)` exists (as a matrix). -/
theorem exists_matMaximizer {L : ℝ} (hL : 0 ≤ L) (C : Matrix ι κ ℝ) :
    ∃ G₀ : Matrix ι κ ℝ, IsPotMaximizer (opBall ι κ L) (toFrob C) (toFrob G₀) := by
  obtain ⟨G, hG⟩ := exists_isPotMaximizer (isCompact_opBall (p := ι) (q := κ) L)
    ⟨0, zero_mem_opBall hL⟩ (toFrob C)
  obtain ⟨G₀, -, rfl⟩ := hG.1
  exact ⟨G₀, hG⟩

/-- `E[ΔF] ≥ E[‖m‖² + ‖w‖²]` (Bregman remainder dropped), no cleanliness assumption. -/
theorem drift_ge_shift (π : Ω → ℕ) (A : Ω → ι → ℝ) (D : Ω → κ → ℝ) {L : ℝ} (hL : 0 < L) :
    E P (fun ω => ‖(WithLp.toLp 2 (condV P π A ω - meanV P A) : EuclideanSpace ℝ ι)‖ ^ 2
        + ‖(WithLp.toLp 2 (condV P π D ω - meanV P D) : EuclideanSpace ℝ κ)‖ ^ 2)
      ≤ E P (dF P L π A D) := by
  obtain ⟨G₀, hG₀⟩ := exists_matMaximizer hL.le (covE P A D)
  refine le_trans (E_mono P fun ω => ?_) (drift_ineq P π A D hL G₀ hG₀)
  have := bregman_nonneg hG₀ (toFrob (covC P π A D ω))
  have : 0 ≤ bregman (opBall ι κ L) (toFrob (covE P A D)) (toFrob (covC P π A D ω))
      (toFrob G₀) / L := div_nonneg this hL.le
  linarith

/-- The binary split by an event `S`. -/
def splitLabel (S : Ω → Prop) [DecidablePred S] (ω : Ω) : ℕ := if S ω then 0 else 1

theorem condE_split (S : Ω → Prop) [DecidablePred S] {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : Ω → W) {ω : Ω} (hω : S ω) : condE P (splitLabel S) f ω = cmean P S f := by
  have hat : atom (splitLabel S) ω = univ.filter S := by
    ext ω'
    simp only [mem_atom, mem_filter, mem_univ, true_and, splitLabel, hω, ite_true]
    split_ifs with h <;> simp [h]
  unfold condE mass cmean esum Pr
  rw [hat]

/-- **Linear cleanup gain**: `E[ΔF] ≥ ρ (‖m_S‖² + ‖w_S‖²)` for the binary split by `S`, where
`ρ = P(S)` and `(m_S, w_S)` is the mean shift on `S`. -/
theorem linear_cleanup_gain_blocks (S : Ω → Prop) [DecidablePred S] (A : Ω → ι → ℝ)
    (D : Ω → κ → ℝ) {L : ℝ} (hL : 0 < L) :
    Pr P S * (‖(WithLp.toLp 2 (cmean P S A - meanV P A) : EuclideanSpace ℝ ι)‖ ^ 2
        + ‖(WithLp.toLp 2 (cmean P S D - meanV P D) : EuclideanSpace ℝ κ)‖ ^ 2)
      ≤ E P (dF P L (splitLabel S) A D) := by
  refine le_trans ?_ (drift_ge_shift P (splitLabel S) A D hL)
  rw [E_real]
  have hcv : ∀ {α : Type} (B : Ω → α → ℝ) (ω : Ω), S ω →
      condV P (splitLabel S) B ω = cmean P S B := by
    intro α B ω hω
    funext i
    simp only [condV]
    rw [condE_split P S _ hω]
    unfold cmean esum
    simp [Finset.sum_apply]
  calc Pr P S * (‖(WithLp.toLp 2 (cmean P S A - meanV P A) : EuclideanSpace ℝ ι)‖ ^ 2
        + ‖(WithLp.toLp 2 (cmean P S D - meanV P D) : EuclideanSpace ℝ κ)‖ ^ 2)
      = ∑ ω ∈ univ.filter S, P.μ ω *
          (‖(WithLp.toLp 2 (condV P (splitLabel S) A ω - meanV P A) : EuclideanSpace ℝ ι)‖ ^ 2
          + ‖(WithLp.toLp 2 (condV P (splitLabel S) D ω - meanV P D) : EuclideanSpace ℝ κ)‖ ^ 2)
        := by
          unfold Pr
          rw [sum_mul]
          refine sum_congr rfl fun ω hω => ?_
          rw [hcv A ω (mem_filter.1 hω).2, hcv D ω (mem_filter.1 hω).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun ω _ _ => mul_nonneg (P.nonneg ω) (by positivity)

/-- The centred cleanup statistic `Y₀ = ⟪G, (A - a)(D - b)ᵀ⟫`. -/
def Ycov (G : Matrix ι κ ℝ) (A : Ω → ι → ℝ) (D : Ω → κ → ℝ) (ω : Ω) : ℝ :=
  frobInner G (vecMulVec (A ω - meanV P A) (D ω - meanV P D))

theorem E_Ycov (G : Matrix ι κ ℝ) (A : Ω → ι → ℝ) (D : Ω → κ → ℝ) :
    E P (Ycov P G A D) = frobInner G (covE P A D) := by
  unfold Ycov frobInner
  rw [E_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [E_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [E_mul_left]
  simp [covE, vecMulVec_apply, meanV]

/-- `E[Y₀ | child] = ⟪G, C₀' + m wᵀ⟫`. -/
theorem condE_Ycov (π : Ω → ℕ) (G : Matrix ι κ ℝ) (A : Ω → ι → ℝ) (D : Ω → κ → ℝ) (ω : Ω) :
    condE P π (Ycov P G A D) ω = frobInner G (covC P π A D ω
      + vecMulVec (condV P π A ω - meanV P A) (condV P π D ω - meanV P D)) := by
  unfold Ycov frobInner
  rw [condE_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [condE_sum]
  refine sum_congr rfl fun j _ => ?_
  have hs := condE_smul P π (G i j)
    (fun ω => vecMulVec (A ω - meanV P A) (D ω - meanV P D) i j)
  simp only [smul_eq_mul] at hs
  rw [hs]
  simp only [vecMulVec_apply, Pi.sub_apply, Matrix.add_apply, covC, Matrix.of_apply, condV]
  rw [condE_prod_const, condE_cov]
  ring

theorem frobInner_sq_le (G Z : Matrix ι κ ℝ) :
    frobInner G Z ^ 2 ≤ (∑ i, ∑ j, G i j ^ 2) * (∑ i, ∑ j, Z i j ^ 2) := by
  rw [← inner_toFrob, ← norm_toFrob_sq, ← norm_toFrob_sq, sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  exact real_inner_mul_inner_self_le _ _

theorem norm_toLp_sq_sum {α : Type} [Fintype α] (v : α → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ α)‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

/-- Pythagoras for conditional expectation: for `π`-measurable `h`,
`E[(Y - h)²] = E[(Y - E[Y|π])²] + E[(E[Y|π] - h)²]`. -/
theorem E_sq_split (π : Ω → ℕ) (Y h : Ω → ℝ) (hh : Meas π h) :
    E P (fun ω => (Y ω - h ω) ^ 2)
      = E P (fun ω => (Y ω - condE P π Y ω) ^ 2) + E P (fun ω => (condE P π Y ω - h ω) ^ 2) := by
  have hg : Meas π (fun ω => condE P π Y ω - h ω) := fun ω ω' hw => by
    show condE P π Y ω - h ω = condE P π Y ω' - h ω'
    rw [condE_meas P π Y ω ω' hw, hh ω ω' hw]
  have hcross : E P (fun ω => (condE P π Y ω - h ω) * (Y ω - condE P π Y ω)) = 0 := by
    have h1 := E_mul_condE P hg Y
    have e : (fun ω => (condE P π Y ω - h ω) * (Y ω - condE P π Y ω))
        = fun ω => (condE P π Y ω - h ω) * Y ω - (condE P π Y ω - h ω) * condE P π Y ω :=
      funext fun ω => by ring
    rw [e, E_sub, h1, sub_self]
  have hpt : (fun ω => (Y ω - h ω) ^ 2) = fun ω => (Y ω - condE P π Y ω) ^ 2
      + (condE P π Y ω - h ω) ^ 2 + 2 * ((condE P π Y ω - h ω) * (Y ω - condE P π Y ω)) :=
    funext fun ω => by ring
  rw [hpt, E_add, E_add, E_mul_left, hcross]
  ring

/-- **Centred cleanup gain, eq. (centered-gain).** Hypotheses: the centred cleanliness test
fails (`Var Y₀ > 16 L²` for a unit Frobenius `G`), the bin-integer predictor `n` is
child-measurable with mean squared residual `≤ 2`, both `C₀` and every child `C₀'` lie in the
unclipped ball `‖·‖_op ≤ L`, every child mean shift has `‖m‖² + ‖w‖² ≤ 2M`, `L = 8M`, `M ≥ 1`.
Conclusion: `E‖ΔC₀‖² ≥ L²` and `E[ΔF] ≥ L`. -/
theorem centered_cleanup_gain (π : Ω → ℕ) (A : Ω → ι → ℝ) (D : Ω → κ → ℝ)
    (G : Matrix ι κ ℝ) (hG : ∑ i, ∑ j, G i j ^ 2 = 1) {L M : ℝ} (hM : 1 ≤ M) (hLM : L = 8 * M)
    (hvar : 16 * L ^ 2 < E P (fun ω => (Ycov P G A D ω - E P (Ycov P G A D)) ^ 2))
    (n : Ω → ℝ) (hn : Meas π n) (hres : E P (fun ω => (Ycov P G A D ω - n ω) ^ 2) ≤ 2)
    (hC0 : ‖covE P A D‖ ≤ L) (hC0' : ∀ ω, ‖covC P π A D ω‖ ≤ L)
    (hshift : ∀ ω, ‖(WithLp.toLp 2 (condV P π A ω - meanV P A) : EuclideanSpace ℝ ι)‖ ^ 2
      + ‖(WithLp.toLp 2 (condV P π D ω - meanV P D) : EuclideanSpace ℝ κ)‖ ^ 2 ≤ 2 * M) :
    L ^ 2 ≤ E P (fun ω => ‖toFrob (covC P π A D ω) - toFrob (covE P A D)‖ ^ 2) ∧
      L ≤ E P (dF P L π A D) := by
  set Y := Ycov P G A D with hYdef
  have hL : 0 < L := by rw [hLM]; linarith
  -- law of total variance with the bin-integer predictor
  have hsplit1 := E_sq_split P π Y (fun _ => E P Y) (meas_const _ _)
  have hsplit2 := E_sq_split P π Y n hn
  have hnn : 0 ≤ E P (fun ω => (condE P π Y ω - n ω) ^ 2) := E_nonneg P fun ω => sq_nonneg _
  -- pointwise bound on the between-bin term
  have hpt : ∀ ω, (condE P π Y ω - E P Y) ^ 2
      ≤ 2 * ‖toFrob (covC P π A D ω) - toFrob (covE P A D)‖ ^ 2 + 2 * M ^ 2 := by
    intro ω
    rw [hYdef, condE_Ycov, E_Ycov, ← toFrob_sub, norm_toFrob_sq]
    set m := condV P π A ω - meanV P A
    set w := condV P π D ω - meanV P D
    have hdiff : frobInner G (covC P π A D ω + vecMulVec m w) - frobInner G (covE P A D)
        = frobInner G ((covC P π A D ω - covE P A D) + vecMulVec m w) := by
      simp only [frobInner, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [Matrix.add_apply, Matrix.sub_apply]
      ring
    rw [hdiff]
    refine (frobInner_sq_le G _).trans ?_
    rw [hG, one_mul]
    have hsh := hshift ω
    rw [norm_toLp_sq_sum, norm_toLp_sq_sum] at hsh
    have hmw : ∑ i, ∑ j, (vecMulVec m w i j) ^ 2 = (∑ i, m i ^ 2) * (∑ j, w j ^ 2) := by
      rw [sum_mul_sum]
      simp [vecMulVec_apply, mul_pow]
    have hsum : ∑ i, ∑ j, ((covC P π A D ω - covE P A D) + vecMulVec m w) i j ^ 2
        ≤ 2 * ∑ i, ∑ j, (covC P π A D ω - covE P A D) i j ^ 2
          + 2 * ∑ i, ∑ j, (vecMulVec m w i j) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [Matrix.add_apply]
      nlinarith [sq_nonneg ((covC P π A D ω - covE P A D) i j - vecMulVec m w i j)]
    have hm0 : 0 ≤ ∑ i, m i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have hw0 : 0 ≤ ∑ j, w j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    have hprod : (∑ i, m i ^ 2) * (∑ j, w j ^ 2) ≤ M ^ 2 := by
      nlinarith [sq_nonneg ((∑ i, m i ^ 2) - (∑ j, w j ^ 2))]
    rw [hmw] at hsum
    linarith
  have hbetween := E_mono P hpt
  rw [E_add P (fun ω => 2 * ‖toFrob (covC P π A D ω) - toFrob (covE P A D)‖ ^ 2)
    (fun _ => 2 * M ^ 2), E_mul_left, E_const] at hbetween
  have hdc : L ^ 2 ≤ E P (fun ω => ‖toFrob (covC P π A D ω) - toFrob (covE P A D)‖ ^ 2) := by
    have h16 : 16 * L ^ 2 - 2 * M ^ 2 - 2 ≥ 2 * L ^ 2 := by rw [hLM]; nlinarith
    linarith
  refine ⟨hdc, ?_⟩
  -- the Bregman remainder equals ‖ΔC₀‖² inside the ball; then (F-drift)
  have hG₀ : IsPotMaximizer (opBall ι κ L) (toFrob (covE P A D)) (toFrob (covE P A D)) :=
    isPotMaximizer_self (toFrob_mem_opBall hC0)
  have hdrift := drift_ineq P π A D hL (covE P A D) hG₀
  have hbr : ∀ ω, bregman (opBall ι κ L) (toFrob (covE P A D)) (toFrob (covC P π A D ω))
      (toFrob (covE P A D)) = ‖toFrob (covC P π A D ω) - toFrob (covE P A D)‖ ^ 2 :=
    fun ω => bregman_eq_of_mem hG₀ (toFrob_mem_opBall hC0) (toFrob_mem_opBall (hC0' ω))
  simp_rw [hbr] at hdrift
  have hlow : E P (fun ω => ‖toFrob (covC P π A D ω) - toFrob (covE P A D)‖ ^ 2) / L
      ≤ E P (fun ω => ‖(WithLp.toLp 2 (condV P π A ω - meanV P A) : EuclideanSpace ℝ ι)‖ ^ 2
        + ‖(WithLp.toLp 2 (condV P π D ω - meanV P D) : EuclideanSpace ℝ κ)‖ ^ 2
        + ‖toFrob (covC P π A D ω) - toFrob (covE P A D)‖ ^ 2 / L) := by
    rw [div_eq_inv_mul, ← E_mul_left]
    refine E_mono P fun ω => ?_
    have : 0 ≤ ‖(WithLp.toLp 2 (condV P π A ω - meanV P A) : EuclideanSpace ℝ ι)‖ ^ 2
        + ‖(WithLp.toLp 2 (condV P π D ω - meanV P D) : EuclideanSpace ℝ κ)‖ ^ 2 := by positivity
    rw [div_eq_inv_mul]
    linarith
  have hfin : L ≤ E P (fun ω => ‖toFrob (covC P π A D ω) - toFrob (covE P A D)‖ ^ 2) / L := by
    rw [le_div_iff₀ hL]
    nlinarith
  linarith

/-- The residual of the bin-integer predictor: `E[(Y₀ - n)²] ≤ 1 + c² P(misreport)`, if
`|Y₀ - n| ≤ 1` off the misreport event and `|Y₀ - n| ≤ c` everywhere. -/
theorem residual_bound (Y n : Ω → ℝ) (Bad : Ω → Prop) [DecidablePred Bad] {c ε : ℝ}
    (h1 : ∀ ω, ¬ Bad ω → |Y ω - n ω| ≤ 1) (h2 : ∀ ω, |Y ω - n ω| ≤ c)
    (hbad : Pr P Bad ≤ ε) : E P (fun ω => (Y ω - n ω) ^ 2) ≤ 1 + c ^ 2 * ε := by
  have hpt : ∀ ω, (Y ω - n ω) ^ 2 ≤ 1 + c ^ 2 * (if Bad ω then (1 : ℝ) else 0) := by
    intro ω
    split_ifs with h
    · have := pow_le_pow_left₀ (abs_nonneg _) (h2 ω) 2
      rw [sq_abs] at this
      linarith
    · have := pow_le_pow_left₀ (abs_nonneg _) (h1 ω h) 2
      rw [sq_abs] at this
      linarith
  have hE := E_mono P hpt
  rw [E_add P (fun _ => (1 : ℝ)), E_const, E_mul_left, ← Pr_eq_E] at hE
  have := mul_le_mul_of_nonneg_left hbad (sq_nonneg c)
  linarith

/-- The two pointwise residual facts of the paper: `|Y - ⌊Y⌋| ≤ 1`, and `|Y - n| ≤ 8R²` when
`|Y| ≤ 4R²` and `|n| ≤ 4R²`. -/
theorem floor_residual (y : ℝ) : |y - ⌊y⌋| ≤ 1 := by
  rw [abs_le]
  constructor
  · linarith [Int.floor_le y]
  · linarith [Int.lt_floor_add_one y]

theorem misreport_residual {y n R : ℝ} (hy : |y| ≤ 4 * R ^ 2) (hn : |n| ≤ 4 * R ^ 2) :
    |y - n| ≤ 8 * R ^ 2 := by
  have := abs_sub y n
  linarith

end Gain

/-! ## Part 8. Cleanliness of the pair, and the cleanup gains at a node of the paper's form -/

section PairGain

open Matrix XorFG.Potential
open scoped Matrix.Norms.L2Operator

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (b : OrthonormalBasis (ι ⊕ κ) ℝ V)

/-- **Definition 4.1, cleanliness.** Linearly clean, and eq. (clean-var):
`Var ⟪G, (A - a)(D - b)ᵀ⟫ ≤ 16 L²` for every unit Frobenius `G`, where `A, D` are the two
blocks of `X` in the orthonormal basis `b` of the combined space. -/
def Clean (X : Ω → V) (M L δ : ℝ) : Prop :=
  LinClean P X M δ ∧ ∀ G : Matrix ι κ ℝ, ∑ i, ∑ j, G i j ^ 2 = 1 →
    E P (fun ω => (Ycov P G (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)) ω
      - E P (Ycov P G (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)))) ^ 2) ≤ 16 * L ^ 2

theorem cmean_apply {α : Type} (S : Ω → Prop) [DecidablePred S] (f : Ω → α → ℝ) (i : α) :
    cmean P S f i = cmean P S (fun ω => f ω i) := by
  unfold cmean esum
  simp [Finset.sum_apply]

theorem cmean_congr {W : Type*} [AddCommGroup W] [Module ℝ W] (S : Ω → Prop) [DecidablePred S]
    {f g : Ω → W} (h : ∀ ω, S ω → f ω = g ω) : cmean P S f = cmean P S g := by
  unfold cmean esum
  congr 1
  exact sum_congr rfl fun ω hω => by rw [h ω (mem_filter.1 hω).2]

theorem condE_eq_cmean {W : Type*} [AddCommGroup W] [Module ℝ W] (π : Ω → ℕ) (f : Ω → W)
    (ω : Ω) : condE P π f ω = cmean P (fun ω' => π ω' = π ω) f := rfl

theorem mass_eq_Pr (π : Ω → ℕ) (ω : Ω) : mass P π ω = Pr P (fun ω' => π ω' = π ω) := rfl

theorem meanV_coordA (X : Ω → V) : meanV P (fun ω => coordA b (X ω)) = coordA b (E P X) := by
  funext i
  exact E_inner P _ X

theorem meanV_coordD (X : Ω → V) : meanV P (fun ω => coordD b (X ω)) = coordD b (E P X) := by
  funext j
  exact E_inner P _ X

theorem cmean_coordA (S : Ω → Prop) [DecidablePred S] (X : Ω → V) :
    cmean P S (fun ω => coordA b (X ω)) = coordA b (cmean P S X) := by
  funext i
  rw [cmean_apply]
  exact cmean_inner P S _ X

theorem cmean_coordD (S : Ω → Prop) [DecidablePred S] (X : Ω → V) :
    cmean P S (fun ω => coordD b (X ω)) = coordD b (cmean P S X) := by
  funext j
  rw [cmean_apply]
  exact cmean_inner P S _ X

theorem condV_coordA (π : Ω → ℕ) (X : Ω → V) {ω ω' : Ω} (h : π ω' = π ω) :
    condV P π (fun ω => coordA b (X ω)) ω' = coordA b (cmean P (fun ω'' => π ω'' = π ω) X) := by
  funext i
  unfold condV
  rw [condE_meas P π _ ω' ω h, condE_eq_cmean]
  exact cmean_inner P _ _ X

theorem condV_coordD (π : Ω → ℕ) (X : Ω → V) {ω ω' : Ω} (h : π ω' = π ω) :
    condV P π (fun ω => coordD b (X ω)) ω' = coordD b (cmean P (fun ω'' => π ω'' = π ω) X) := by
  funext j
  unfold condV
  rw [condE_meas P π _ ω' ω h, condE_eq_cmean]
  exact cmean_inner P _ _ X

theorem covE_coord (X : Ω → V) :
    covE P (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)) = covOn P b (fun _ => True) X := by
  ext i j
  simp only [covE, covOn, Matrix.of_apply, cmean_true, meanV_coordA, meanV_coordD, coordA_sub,
    coordD_sub, Pi.sub_apply]

theorem covC_coord (π : Ω → ℕ) (X : Ω → V) (ω : Ω) :
    covC P π (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)) ω
      = covOn P b (fun ω' => π ω' = π ω) X := by
  ext i j
  simp only [covC, covOn, Matrix.of_apply]
  rw [condE_eq_cmean]
  refine cmean_congr P _ fun ω' hω' => ?_
  rw [condV_coordA P b π X hω', condV_coordD P b π X hω', coordA_sub, coordD_sub]
  rfl

/-- **Linear cleanup gain** (Lemma 4.1, first claim): splitting on a witnessing event `S`
(`‖E[X - E X | S]‖² > M`, `ρ = P(S) > 0`) gives `E[ΔF] > M ρ`. -/
theorem linear_cleanup_gain (X : Ω → V) (S : Ω → Prop) [DecidablePred S] {L M : ℝ}
    (hL : 0 < L) (hfail : M < ‖cmean P S (fun ω => X ω - E P X)‖ ^ 2) (hS : 0 < Pr P S) :
    M * Pr P S
      < E P (dF P L (splitLabel S) (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω))) := by
  have h := linear_cleanup_gain_blocks P S (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)) hL
  rw [cmean_coordA, cmean_coordD, meanV_coordA, meanV_coordD, ← coordA_sub, ← coordD_sub,
    pair_norm_sq, ← cmean_sub_const P S X (E P X) hS.ne'] at h
  have : M * Pr P S < Pr P S * ‖cmean P S (fun ω => X ω - E P X)‖ ^ 2 := by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left hfail hS
  linarith

/-- **Centred cleanup gain at a linearly clean node** (eq. (centered-gain)): if the node is
linearly clean, every child has mass `≥ √δ`, the centred test fails for a unit `G`, and the
bin-integer predictor has residual `≤ 2`, then `E‖ΔC₀‖² ≥ L²` and `E[ΔF] ≥ L`. The ball
conditions `‖C₀‖_op, ‖C₀'‖_op ≤ 2M ≤ L` and `‖m‖² + ‖w‖² ≤ 2M` are derived, not assumed. -/
theorem centered_cleanup_gain_clean (π : Ω → ℕ) (X : Ω → V) (G : Matrix ι κ ℝ)
    (hG : ∑ i, ∑ j, G i j ^ 2 = 1) {L M δ K : ℝ} {p : ℕ} (hlin : LinClean P X M δ)
    (hK : ∀ ω, ‖X ω - E P X‖ ≤ K) (hM : 1 ≤ M) (hK1 : 1 ≤ K) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : 1 ≤ p) (htiny : 2 * δ * K ^ (4 * p) ≤ 1) (hchild : 2 * √δ * K ^ 2 ≤ M)
    (hLM : L = 8 * M) (hmass : ∀ ω, √δ ≤ mass P π ω)
    (hvar : 16 * L ^ 2 < E P (fun ω =>
      (Ycov P G (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)) ω
        - E P (Ycov P G (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)))) ^ 2))
    (n : Ω → ℝ) (hn : Meas π n)
    (hres : E P (fun ω => (Ycov P G (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)) ω
      - n ω) ^ 2) ≤ 2) :
    L ^ 2 ≤ E P (fun ω => ‖toFrob (covC P π (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)) ω)
        - toFrob (covE P (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)))‖ ^ 2) ∧
      L ≤ E P (dF P L π (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω))) := by
  have htail := hlin.tail P hK hM hK1 hδ hp htiny
  have h2ML : 2 * M ≤ L := by rw [hLM]; linarith
  refine centered_cleanup_gain P π _ _ G hG hM hLM hvar n hn hres ?_ ?_ ?_
  · rw [covE_coord]
    exact (parent_cov_opNorm P b hK (by linarith) hδ hδ1 htail hchild).trans h2ML
  · intro ω
    rw [covC_coord]
    exact (child_cov_opNorm P b hK (by linarith) hδ htail hchild _ (hmass ω)).trans h2ML
  · intro ω
    rw [condV_coordA P b π X rfl, condV_coordD P b π X rfl, meanV_coordA, meanV_coordD,
      ← coordA_sub, ← coordD_sub]
    exact child_shift_blocks P b hK (by linarith) hδ htail hchild _ (hmass ω)

end PairGain

/-! ## Part 9. The information budget (Lemma 4.1, eq. (stop-prob)) -/

section Budget

/-- `x^q - y^q ≤ q x^{q-1} (x - y)` for `0 ≤ y ≤ x`. -/
theorem pow_sub_pow_le_mul {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (q : ℕ) :
    x ^ q - y ^ q ≤ q * x ^ (q - 1) * (x - y) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hx : 0 ≤ x := hy.trans hxy
  rw [← geom_sum₂_mul]
  have hterm : ∀ i ∈ range q, x ^ i * y ^ (q - 1 - i) ≤ x ^ (q - 1) := by
    intro i hi
    have hi' : i ≤ q - 1 := by rw [mem_range] at hi; omega
    calc x ^ i * y ^ (q - 1 - i) ≤ x ^ i * x ^ (q - 1 - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy _) (pow_nonneg hx _)
      _ = x ^ (q - 1) := by rw [← pow_add, Nat.add_sub_cancel' hi']
  have hsum : ∑ i ∈ range q, x ^ i * y ^ (q - 1 - i) ≤ q * x ^ (q - 1) := by
    calc ∑ i ∈ range q, x ^ i * y ^ (q - 1 - i) ≤ ∑ _i ∈ range q, x ^ (q - 1) := sum_le_sum hterm
      _ = q * x ^ (q - 1) := by rw [sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hsum (by linarith)

/-- `(1 + H/B)^{q-1} ≤ e < 3` when `(q - 1) H ≤ B`. -/
theorem one_add_pow_le_three {H B : ℝ} (hH : 0 ≤ H) (hB : 0 < B) {q : ℕ}
    (hqHB : ((q : ℝ) - 1) * H ≤ B) : (1 + H / B) ^ (q - 1) ≤ 3 := by
  have hx : 0 ≤ H / B := div_nonneg hH hB.le
  have h1 : (1 + H / B) ^ (q - 1) ≤ Real.exp (H / B) ^ (q - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (H / B)]) _
  rw [← Real.exp_natCast_mul] at h1
  have h2 : ((q - 1 : ℕ) : ℝ) * (H / B) ≤ 1 := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    rw [Nat.cast_sub hq, Nat.cast_one, ← mul_div_assoc, div_le_one hB]
    exact hqHB
  have h3 : Real.exp (((q - 1 : ℕ) : ℝ) * (H / B)) ≤ Real.exp 1 := Real.exp_le_exp.2 h2
  have h4 := Real.exp_one_lt_d9
  linarith

/-- **Mean-value step**: `(W + j)^q - W^q ≤ 3 q W^{q-1} j` for `W ≥ B > 0`, `0 ≤ j ≤ H`,
`(1 + H/B)^{q-1} ≤ 3`. -/
theorem mean_value_step {W j H B : ℝ} {q : ℕ} (hB : 0 < B) (hW : B ≤ W) (hj0 : 0 ≤ j)
    (hjH : j ≤ H) (h3 : (1 + H / B) ^ (q - 1) ≤ 3) :
    (W + j) ^ q - W ^ q ≤ 3 * q * W ^ (q - 1) * j := by
  have hW0 : 0 < W := lt_of_lt_of_le hB hW
  have h1 := pow_sub_pow_le_mul hW0.le (by linarith : W ≤ W + j) q
  rw [add_sub_cancel_left] at h1
  have h2 : (W + j) ^ (q - 1) ≤ 3 * W ^ (q - 1) := by
    have e : W + j = W * (1 + j / W) := by field_simp
    rw [e, mul_pow]
    have hjW : j / W ≤ H / B := div_le_div₀ (by linarith) hjH hB hW
    have : (1 + j / W) ^ (q - 1) ≤ 3 :=
      (pow_le_pow_left₀ (by positivity) (by linarith) _).trans h3
    rw [mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left this (pow_nonneg hW0.le _)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc (W + j) ^ q - W ^ q ≤ q * (W + j) ^ (q - 1) * j := h1
    _ ≤ q * (3 * W ^ (q - 1)) * j := by
        apply mul_le_mul_of_nonneg_right _ hj0
        exact mul_le_mul_of_nonneg_left h2 hq0
    _ = 3 * q * W ^ (q - 1) * j := by ring

/-- **Entropy bound** of a linear cleanup: for `ρ ∈ [δ, 1/2]` with `-ln δ ≤ H`,
`-ρ ln ρ - (1-ρ) ln (1-ρ) ≤ ρ (H + 1)`. -/
theorem entropy_bound {ρ δ H : ℝ} (hδ : 0 < δ) (hρ0 : δ ≤ ρ) (hρ1 : ρ ≤ 1 / 2)
    (hH : -Real.log δ ≤ H) :
    -ρ * Real.log ρ - (1 - ρ) * Real.log (1 - ρ) ≤ ρ * (H + 1) := by
  have hρ : 0 < ρ := lt_of_lt_of_le hδ hρ0
  have h1 : -Real.log ρ ≤ H := by
    have := Real.log_le_log hδ hρ0
    linarith
  have h2 : -(1 - ρ) * Real.log (1 - ρ) ≤ ρ := by
    have h1ρ : 0 < 1 - ρ := by linarith
    have := Real.one_sub_inv_le_log_of_pos h1ρ
    have e : (1 - ρ) * (1 - (1 - ρ)⁻¹) = -ρ := by field_simp; ring
    nlinarith
  nlinarith

/-- `-ln 2^{-H} = H ln 2 ≤ H`. -/
theorem neg_log_two_pow_inv_le (H : ℕ) : -Real.log (((2 : ℝ) ^ H)⁻¹) ≤ H := by
  rw [Real.log_inv, neg_neg, Real.log_pow]
  have := Real.log_two_lt_d9
  have h0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

/-- Cleanup steps obey the budget drift, scalar form: from `E[Δ W^q] ≤ 3 q W^{q-1} E[j]`,
`E[j] ≤ I`, `G₀ ≤ E[ΔF]` and `3 q I ≤ 2^{-10} G₀` follows
`E[Δ W^q] ≤ 2^{-10} W^{q-1} E[ΔF]`. Linear cleanup: `I = ρ(H+1)`, `G₀ = M ρ`, using
`3q(H+1) ≤ 2^{-10} M`; centred cleanup: `I = H`, `G₀ = L`, using `3qH ≤ 2^{-10} L`. -/
theorem cleanup_budget_drift {dWq W Ej I G₀ dF : ℝ} {q : ℕ} (hW : 0 ≤ W)
    (hmv : dWq ≤ 3 * q * W ^ (q - 1) * Ej) (hEj : Ej ≤ I) (hgain : G₀ ≤ dF)
    (hpar : 3 * q * I ≤ 2⁻¹ ^ 10 * G₀) : dWq ≤ 2⁻¹ ^ 10 * W ^ (q - 1) * dF := by
  have hWq : 0 ≤ W ^ (q - 1) := pow_nonneg hW _
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : 3 * q * W ^ (q - 1) * Ej ≤ 3 * q * W ^ (q - 1) * I :=
    mul_le_mul_of_nonneg_left hEj (by positivity)
  have h2 : 3 * q * W ^ (q - 1) * I ≤ 2⁻¹ ^ 10 * W ^ (q - 1) * G₀ := by
    have := mul_le_mul_of_nonneg_left hpar hWq
    linarith
  have h3 : 2⁻¹ ^ 10 * W ^ (q - 1) * G₀ ≤ 2⁻¹ ^ 10 * W ^ (q - 1) * dF :=
    mul_le_mul_of_nonneg_left hgain (by positivity)
  linarith

/-- Node-level mean value: with `W` fixed at the node and `0 ≤ j ≤ H` on the children,
`E[(W + j)^q - W^q] ≤ 3 q W^{q-1} E[j]`. -/
theorem node_mean_value (j : Ω → ℝ) {W H B : ℝ} {q : ℕ} (hB : 0 < B) (hW : B ≤ W)
    (hj : ∀ ω, 0 ≤ j ω ∧ j ω ≤ H) (h3 : (1 + H / B) ^ (q - 1) ≤ 3) :
    E P (fun ω => (W + j ω) ^ q - W ^ q) ≤ 3 * q * W ^ (q - 1) * E P j := by
  rw [← E_mul_left]
  exact E_mono P fun ω => mean_value_step hB hW (hj ω).1 (hj ω).2 h3

/-- Pathwise summation by parts: `∑_{t<T} a_t (f_{t+1} - f_t) ≤ a_T f_T` for `a` nondecreasing
with `a_0 ≥ 0` and `f ≥ 0`. -/
theorem abel_le (a f : ℕ → ℝ) (ha0 : 0 ≤ a 0) (ha : ∀ t, a t ≤ a (t + 1)) (hf : ∀ t, 0 ≤ f t)
    (T : ℕ) : ∑ t ∈ range T, a t * (f (t + 1) - f t) ≤ a T * f T := by
  induction T with
  | zero => simpa using mul_nonneg ha0 (hf 0)
  | succ T ih =>
    rw [sum_range_succ]
    have := mul_le_mul_of_nonneg_right (ha T) (hf (T + 1))
    nlinarith

/-- Every node has `J ≤ 3B + H ≤ 4B` when refinement stops at `J ≥ 3B` and increments are
at most `H ≤ B`. -/
theorem info_le_four (J : ℕ → Ω → ℝ) {B H : ℝ} (hHB : H ≤ B) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hJ0 : ∀ ω, J 0 ω = 0) (hinc : ∀ t ω, J (t + 1) ω - J t ω ≤ H)
    (hstop : ∀ t ω, 3 * B ≤ J t ω → J (t + 1) ω = J t ω) : ∀ t ω, J t ω ≤ 4 * B := by
  have key : ∀ t ω, J t ω ≤ 3 * B + H := by
    intro t ω
    induction t with
    | zero => rw [hJ0]; linarith
    | succ t ih =>
      by_cases h : 3 * B ≤ J t ω
      · rw [hstop t ω h]; exact ih
      · have := hinc t ω; linarith
  intro t ω
  linarith [key t ω]

variable (F : Filt Ω)

/-- **Information budget, eq. (stop-prob).** `W = B + J` with `J_0 = 0` and increments in
`[0, H]`; a potential `F ≥ 0` with `F_T ≤ 64B` (hypothesis `hpot_F_le_64B`, the bound
`F ≤ 64B` of Lemma 3.2 `lem:potential`, proved elsewhere); each step `t < T` is either scheduled
(`sched t`, `F_t`-measurable; at most `2d` along every path; `E[ΔF | F_t] ≥ 0`) or a cleanup step
with `E[Δ W^q | F_t] ≤ 2^{-10} W_t^{q-1} E[ΔF | F_t]`. With `(1 + H/B)^{q-1} ≤ 3` and
`6dqH + 64B/1024 ≤ B`: `‖W_T‖_q ≤ 2B` and `P(J_T ≥ 3B) ≤ 2^{-q}`. -/
theorem info_budget (T q d : ℕ) (hq : 2 ≤ q) {B H : ℝ} (hB : 0 < B) (hH : 0 ≤ H)
    (J Fp : ℕ → Ω → ℝ) (hJa : Adapted F J) (hJ0 : ∀ ω, J 0 ω = 0)
    (hJinc : ∀ t ω, 0 ≤ J (t + 1) ω - J t ω ∧ J (t + 1) ω - J t ω ≤ H)
    (hF0 : ∀ t ω, 0 ≤ Fp t ω) (hpot_F_le_64B : ∀ ω, Fp T ω ≤ 64 * B)
    (sched : ℕ → Ω → Prop) [∀ t, DecidablePred (sched t)]
    (hsm : ∀ t, Meas (F.σ t) (fun ω => sched t ω))
    (hcount : ∀ ω, ((range T).filter (fun t => sched t ω)).card ≤ 2 * d)
    (hschedF : ∀ t < T, ∀ ω, sched t ω →
      0 ≤ condE P (F.σ t) (fun ω => Fp (t + 1) ω - Fp t ω) ω)
    (hclean : ∀ t < T, ∀ ω, ¬ sched t ω →
      condE P (F.σ t) (fun ω => (B + J (t + 1) ω) ^ q - (B + J t ω) ^ q) ω
        ≤ 2⁻¹ ^ 10 * (B + J t ω) ^ (q - 1) * condE P (F.σ t) (fun ω => Fp (t + 1) ω - Fp t ω) ω)
    (hexp : (1 + H / B) ^ (q - 1) ≤ 3) (hpar : 6 * d * q * H + 64 * B / 1024 ≤ B) :
    mom P q (fun ω => B + J T ω) ≤ 2 * B ∧ Pr P (fun ω => 3 * B ≤ J T ω) ≤ 2⁻¹ ^ q := by
  set W : ℕ → Ω → ℝ := fun t ω => B + J t ω with hWdef
  have hJnn : ∀ t ω, 0 ≤ J t ω := by
    intro t ω
    induction t with
    | zero => rw [hJ0]
    | succ t ih => linarith [(hJinc t ω).1]
  have hWB : ∀ t ω, B ≤ W t ω := fun t ω => by simp only [hWdef]; linarith [hJnn t ω]
  have hW0 : ∀ t ω, 0 ≤ W t ω := fun t ω => hB.le.trans (hWB t ω)
  have hWmono : ∀ t ω, W t ω ≤ W (t + 1) ω := fun t ω => by
    simp only [hWdef]; linarith [(hJinc t ω).1]
  have hWmono' : ∀ ω {s t : ℕ}, s ≤ t → W s ω ≤ W t ω := by
    intro ω s t hst
    induction t, hst using Nat.le_induction with
    | base => exact le_rfl
    | succ t _ ih => exact ih.trans (hWmono t ω)
  have hWa : Adapted F W := fun t ω ω' h => by
    show B + J t ω = B + J t ω'
    rw [hJa t ω ω' h]
  -- pathwise bound for a scheduled step
  have hsched_pt : ∀ t < T, ∀ ω, sched t ω →
      W (t + 1) ω ^ q - W t ω ^ q ≤ 3 * q * H * W T ω ^ (q - 1) := by
    intro t ht ω _
    have h1 : W (t + 1) ω = W t ω + (J (t + 1) ω - J t ω) := by simp only [hWdef]; ring
    rw [h1]
    refine (mean_value_step hB (hWB t ω) (hJinc t ω).1 (hJinc t ω).2 hexp).trans ?_
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hp1 : W t ω ^ (q - 1) ≤ W T ω ^ (q - 1) :=
      pow_le_pow_left₀ (hW0 t ω) (hWmono' ω ht.le) _
    have hj := (hJinc t ω).2
    have hj0 := (hJinc t ω).1
    calc 3 * q * W t ω ^ (q - 1) * (J (t + 1) ω - J t ω)
        ≤ 3 * q * W t ω ^ (q - 1) * H :=
          mul_le_mul_of_nonneg_left hj (by have := pow_nonneg (hW0 t ω) (q - 1); positivity)
      _ ≤ 3 * q * W T ω ^ (q - 1) * H :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp1 (by positivity)) hH
      _ = 3 * q * H * W T ω ^ (q - 1) := by ring
  -- indicator of a scheduled step
  set s : ℕ → Ω → ℝ := fun t ω => if sched t ω then 1 else 0 with hsdef
  have hsmeas : ∀ t, Meas (F.σ t) (s t) := fun t ω ω' h => by
    show (if sched t ω then (1 : ℝ) else 0) = if sched t ω' then 1 else 0
    have : sched t ω = sched t ω' := hsm t ω ω' h
    simp only [this]
  set dW : ℕ → Ω → ℝ := fun t ω => W (t + 1) ω ^ q - W t ω ^ q with hdW
  set dF : ℕ → Ω → ℝ := fun t ω => Fp (t + 1) ω - Fp t ω with hdF
  -- one step: E[ΔW^q] ≤ E[s ΔW^q] + 2^{-10} E[W_t^{q-1} ΔF]
  have hstep : ∀ t < T, E P (dW t) ≤ E P (fun ω => s t ω * dW t ω)
      + 2⁻¹ ^ 10 * E P (fun ω => W t ω ^ (q - 1) * dF t ω) := by
    intro t ht
    have hg1 : Meas (F.σ t) (fun ω => 1 - s t ω) := fun ω ω' h => by
      show 1 - s t ω = 1 - s t ω'
      rw [hsmeas t ω ω' h]
    have hg2 : Meas (F.σ t) (fun ω => (1 - s t ω) * W t ω ^ (q - 1)) := fun ω ω' h => by
      show (1 - s t ω) * W t ω ^ (q - 1) = (1 - s t ω') * W t ω' ^ (q - 1)
      rw [hsmeas t ω ω' h, hWa t ω ω' h]
    have hg3 : Meas (F.σ t) (fun ω => s t ω * W t ω ^ (q - 1)) := fun ω ω' h => by
      show s t ω * W t ω ^ (q - 1) = s t ω' * W t ω' ^ (q - 1)
      rw [hsmeas t ω ω' h, hWa t ω ω' h]
    -- cleanup part
    have hcl : E P (fun ω => (1 - s t ω) * dW t ω)
        ≤ 2⁻¹ ^ 10 * E P (fun ω => (1 - s t ω) * W t ω ^ (q - 1) * dF t ω) := by
      rw [← E_mul_condE P hg1]
      have := E_mul_condE P hg2 (dF t)
      rw [← this, ← E_mul_left]
      refine E_mono P fun ω => ?_
      by_cases hs : sched t ω
      · simp [hsdef, hs]
      · have := hclean t ht ω hs
        simp only [hsdef, hs, ite_false, sub_zero, one_mul]
        simp only [hdW, hdF, hWdef]
        linarith
    -- scheduled part of the F-drift is nonnegative
    have hsF : 0 ≤ E P (fun ω => s t ω * W t ω ^ (q - 1) * dF t ω) := by
      rw [← E_mul_condE P hg3]
      refine E_nonneg P fun ω => ?_
      by_cases hs : sched t ω
      · simp only [hsdef, hs, ite_true, one_mul]
        exact mul_nonneg (pow_nonneg (hW0 t ω) _) (hschedF t ht ω hs)
      · simp [hsdef, hs]
    have hsplitW : E P (dW t)
        = E P (fun ω => s t ω * dW t ω) + E P (fun ω => (1 - s t ω) * dW t ω) := by
      rw [← E_add]
      congr 1
      funext ω
      ring
    have hsplitF : E P (fun ω => W t ω ^ (q - 1) * dF t ω)
        = E P (fun ω => s t ω * W t ω ^ (q - 1) * dF t ω)
          + E P (fun ω => (1 - s t ω) * W t ω ^ (q - 1) * dF t ω) := by
      rw [← E_add]
      congr 1
      funext ω
      ring
    have h2 : (0 : ℝ) ≤ 2⁻¹ ^ 10 := by positivity
    nlinarith
  -- telescoping
  have htel : E P (fun ω => W T ω ^ q) = B ^ q + ∑ t ∈ range T, E P (dW t) := by
    rw [← E_sum]
    have : (fun ω => W T ω ^ q) = fun ω => B ^ q + ∑ t ∈ range T, dW t ω := by
      funext ω
      simp only [hdW]
      rw [sum_range_sub (fun t => W t ω ^ q)]
      simp only [hWdef, hJ0]
      ring
    rw [this, E_add P (fun _ => B ^ q), E_const]
  -- scheduled steps in total
  have hschedsum : ∑ t ∈ range T, E P (fun ω => s t ω * dW t ω)
      ≤ (2 * d) * (3 * q * H) * E P (fun ω => W T ω ^ (q - 1)) := by
    rw [← E_sum, ← E_mul_left]
    refine E_mono P fun ω => ?_
    have h1 : ∑ t ∈ range T, s t ω * dW t ω
        ≤ ∑ t ∈ range T, s t ω * (3 * q * H * W T ω ^ (q - 1)) := by
      refine sum_le_sum fun t ht => ?_
      by_cases hs : sched t ω
      · simp only [hsdef, hs, ite_true, one_mul]
        exact hsched_pt t (mem_range.1 ht) ω hs
      · simp [hsdef, hs]
    have h2 : ∑ t ∈ range T, s t ω = (((range T).filter (fun t => sched t ω)).card : ℝ) := by
      simp only [hsdef]
      rw [sum_boole]
    have hc : (((range T).filter (fun t => sched t ω)).card : ℝ) ≤ 2 * d := by
      exact_mod_cast hcount ω
    rw [← sum_mul, h2] at h1
    have hnn : 0 ≤ 3 * q * H * W T ω ^ (q - 1) := by
      have := pow_nonneg (hW0 T ω) (q - 1); positivity
    have := mul_le_mul_of_nonneg_right hc hnn
    linarith
  -- drift part in total (summation by parts)
  have hdriftsum : ∑ t ∈ range T, E P (fun ω => W t ω ^ (q - 1) * dF t ω)
      ≤ 64 * B * E P (fun ω => W T ω ^ (q - 1)) := by
    rw [← E_sum, ← E_mul_left]
    refine E_mono P fun ω => ?_
    have := abel_le (fun t => W t ω ^ (q - 1)) (fun t => Fp t ω)
      (pow_nonneg (hW0 0 ω) _) (fun t => pow_le_pow_left₀ (hW0 t ω) (hWmono t ω) _)
      (fun t => hF0 t ω) T
    simp only [hdF]
    have h64 := mul_le_mul_of_nonneg_left (hpot_F_le_64B ω) (pow_nonneg (hW0 T ω) (q - 1))
    linarith
  -- assemble
  have hBq : B ^ q ≤ B * E P (fun ω => W T ω ^ (q - 1)) := by
    rw [← E_mul_left]
    refine const_le_E P fun ω => ?_
    have e : B ^ q = B * B ^ (q - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le (hWB T ω) _) hB.le
  have hsum_step : ∑ t ∈ range T, E P (dW t) ≤ ∑ t ∈ range T, E P (fun ω => s t ω * dW t ω)
      + 2⁻¹ ^ 10 * ∑ t ∈ range T, E P (fun ω => W t ω ^ (q - 1) * dF t ω) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun t ht => hstep t (mem_range.1 ht)
  have hEq1 : 0 ≤ E P (fun ω => W T ω ^ (q - 1)) := E_nonneg P fun ω => pow_nonneg (hW0 T ω) _
  have hmain : E P (fun ω => W T ω ^ q) ≤ 2 * B * E P (fun ω => W T ω ^ (q - 1)) := by
    have e1 := mul_le_mul_of_nonneg_left hdriftsum (by positivity : (0 : ℝ) ≤ 2⁻¹ ^ 10)
    have e2 : (2 * d : ℝ) * (3 * q * H) * E P (fun ω => W T ω ^ (q - 1))
        + 2⁻¹ ^ 10 * (64 * B * E P (fun ω => W T ω ^ (q - 1)))
        ≤ B * E P (fun ω => W T ω ^ (q - 1)) := by
      have : (2 * d : ℝ) * (3 * q * H) + 2⁻¹ ^ 10 * (64 * B) ≤ B := by
        have h' : (2⁻¹ : ℝ) ^ 10 * (64 * B) = 64 * B / 1024 := by ring
        rw [h']; linarith
      nlinarith
    linarith
  -- moment bound by Hölder (monotonicity of moments)
  have hq0 : q ≠ 0 := by omega
  have hq1 : q - 1 ≠ 0 := by omega
  have habs : ∀ k : ℕ, E P (fun ω => |W T ω| ^ k) = E P (fun ω => W T ω ^ k) := fun k => by
    congr 1; funext ω; rw [abs_of_nonneg (hW0 T ω)]
  set m := mom P q (W T) with hm
  have hmq : m ^ q = E P (fun ω => W T ω ^ q) := by rw [hm, mom_pow P hq0, habs]
  have hmq1 : E P (fun ω => W T ω ^ (q - 1)) ≤ m ^ (q - 1) := by
    rw [← habs, ← mom_pow P hq1]
    exact pow_le_pow_left₀ (mom_nonneg P _ _) (mom_mono P (by omega) (by omega) _) _
  have hm0 : 0 ≤ m := mom_nonneg P _ _
  have hmB : m ≤ 2 * B := by
    have h1 : m ^ q ≤ 2 * B * m ^ (q - 1) := by
      rw [hmq]
      exact hmain.trans (mul_le_mul_of_nonneg_left hmq1 (by linarith))
    have e : m ^ q = m ^ (q - 1) * m := by rw [← pow_succ]; congr 1; omega
    rw [e] at h1
    rcases (pow_nonneg hm0 (q - 1)).lt_or_eq with hpos | hzero
    · have := le_of_mul_le_mul_left (by linarith : m ^ (q - 1) * m ≤ m ^ (q - 1) * (2 * B)) hpos
      exact this
    · have : m = 0 := pow_eq_zero_iff hq1 |>.1 hzero.symm
      rw [this]; linarith
  refine ⟨hmB, ?_⟩
  -- Markov
  have hmk := markov_mom P hq0 (W T) (by linarith : (0 : ℝ) < 4 * B)
  have hevent : Pr P (fun ω => 3 * B ≤ J T ω) ≤ Pr P (fun ω => 4 * B ≤ |W T ω|) := by
    refine Pr_mono P fun ω h => ?_
    rw [abs_of_nonneg (hW0 T ω)]
    simp only [hWdef]
    linarith
  have hratio : m ^ q / (4 * B) ^ q ≤ 2⁻¹ ^ q := by
    rw [div_le_iff₀ (by positivity)]
    calc m ^ q ≤ (2 * B) ^ q := pow_le_pow_left₀ hm0 hmB q
      _ = 2⁻¹ ^ q * (4 * B) ^ q := by
          rw [← mul_pow]; congr 1; ring
  exact hevent.trans (hmk.trans hratio)

end Budget

/-! ## Part 10. Cleanup steps satisfy the budget drift (node level) -/

section NodeBudget

open Matrix XorFG.Potential

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (b : OrthonormalBasis (ι ⊕ κ) ℝ V)

theorem mass_le_one (π : Ω → ℕ) (ω : Ω) : mass P π ω ≤ 1 := by
  rw [mass_eq_Pr]
  exact Pr_le_one P _

theorem mass_split (S : Ω → Prop) [DecidablePred S] (ω : Ω) :
    mass P (splitLabel S) ω = if S ω then Pr P S else Pr P (fun ω => ¬ S ω) := by
  rw [mass_eq_Pr]
  by_cases h : S ω
  · simp only [h, ite_true]
    unfold Pr
    congr 1
    ext ω'
    simp only [mem_filter, mem_univ, true_and, splitLabel, h, ite_true]
    by_cases h' : S ω' <;> simp [h']
  · simp only [h, ite_false]
    unfold Pr
    congr 1
    ext ω'
    simp only [mem_filter, mem_univ, true_and, splitLabel, h, ite_false]
    by_cases h' : S ω' <;> simp [h']

theorem esum_congr (S : Ω → Prop) [DecidablePred S] {f g : Ω → ℝ}
    (h : ∀ ω, S ω → f ω = g ω) : esum P S f = esum P S g :=
  sum_congr rfl fun ω hω => by rw [h ω (mem_filter.1 hω).2]

/-- The expected information of a binary split is its entropy. -/
theorem E_info_split (S : Ω → Prop) [DecidablePred S] :
    E P (fun ω => -Real.log (mass P (splitLabel S) ω))
      = -Pr P S * Real.log (Pr P S) - (1 - Pr P S) * Real.log (1 - Pr P S) := by
  rw [← esum_add_esum_not P S]
  have hc : Pr P (fun ω => ¬ S ω) = 1 - Pr P S := by linarith [Pr_add_Pr_not P S]
  rw [esum_congr P S (g := fun _ => -Real.log (Pr P S)) fun ω h => by simp [mass_split, h],
    esum_congr P (fun ω => ¬ S ω) (g := fun _ => -Real.log (1 - Pr P S))
      fun ω h => by simp [mass_split, h, hc],
    esum_const, esum_const, hc, smul_eq_mul, smul_eq_mul]
  ring

/-- Information increments: if every child has mass `≥ δ'` and `-ln δ' ≤ H`, then
`0 ≤ -ln mass ≤ H`. -/
theorem info_incr_bounds (π : Ω → ℕ) {δ' H : ℝ} (hδ' : 0 < δ') (hmass : ∀ ω, δ' ≤ mass P π ω)
    (hH : -Real.log δ' ≤ H) (ω : Ω) :
    0 ≤ -Real.log (mass P π ω) ∧ -Real.log (mass P π ω) ≤ H := by
  have hm := mass_pos P π ω
  refine ⟨by linarith [Real.log_nonpos hm.le (mass_le_one P π ω)], ?_⟩
  have := Real.log_le_log hδ' (hmass ω)
  linarith

/-- **Linear cleanup obeys the budget drift**:
`E[Δ(W^q)] ≤ 2^{-10} W^{q-1} E[ΔF]` for the binary split on a witnessing event of mass
`ρ ∈ [δ, 1/2]`, using the entropy bound, the mean-value step and `E[ΔF] ≥ M ρ`, under
`3q(H+1) ≤ 2^{-10} M`. -/
theorem linear_cleanup_budget (X : Ω → V) (S : Ω → Prop) [DecidablePred S]
    {W B H M L δ : ℝ} {q : ℕ} (hB : 0 < B) (hW : B ≤ W) (h3 : (1 + H / B) ^ (q - 1) ≤ 3)
    (hδ : 0 < δ) (hρ0 : δ ≤ Pr P S) (hρ1 : Pr P S ≤ 1 / 2) (hH : -Real.log δ ≤ H)
    (hfail : M < ‖cmean P S (fun ω => X ω - E P X)‖ ^ 2) (hL : 0 < L)
    (hpar : 3 * q * (H + 1) ≤ 2⁻¹ ^ 10 * M) :
    E P (fun ω => (W + -Real.log (mass P (splitLabel S) ω)) ^ q - W ^ q)
      ≤ 2⁻¹ ^ 10 * W ^ (q - 1)
        * E P (dF P L (splitLabel S) (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω))) := by
  have hρ : 0 < Pr P S := lt_of_lt_of_le hδ hρ0
  have hmass : ∀ ω, δ ≤ mass P (splitLabel S) ω := by
    intro ω
    rw [mass_split]
    split_ifs
    · exact hρ0
    · have := Pr_add_Pr_not P S; linarith
  have hj := info_incr_bounds P (splitLabel S) hδ hmass hH
  have hmv := node_mean_value P _ hB hW hj h3
  have hgain := linear_cleanup_gain P b X S hL hfail hρ
  refine cleanup_budget_drift (I := Pr P S * (H + 1)) (lt_of_lt_of_le hB hW).le hmv ?_
    hgain.le ?_
  · rw [E_info_split]
    exact entropy_bound hδ hρ0 hρ1 hH
  · have := mul_le_mul_of_nonneg_right hpar hρ.le
    nlinarith

/-- **Centred cleanup obeys the budget drift**: if every child has mass `≥ δ'` with
`-ln δ' ≤ H` (the paper: `δ' = √δ ≥ δ`), the gain is `E[ΔF] ≥ L`
(`centered_cleanup_gain_clean`) and `3qH ≤ 2^{-10} L`, then
`E[Δ(W^q)] ≤ 2^{-10} W^{q-1} E[ΔF]`. -/
theorem centered_cleanup_budget (π : Ω → ℕ) (dFv : Ω → ℝ) {W B H L δ' : ℝ} {q : ℕ}
    (hB : 0 < B) (hW : B ≤ W) (h3 : (1 + H / B) ^ (q - 1) ≤ 3) (hδ' : 0 < δ')
    (hmass : ∀ ω, δ' ≤ mass P π ω) (hH : -Real.log δ' ≤ H) (hgain : L ≤ E P dFv)
    (hpar : 3 * q * H ≤ 2⁻¹ ^ 10 * L) :
    E P (fun ω => (W + -Real.log (mass P π ω)) ^ q - W ^ q)
      ≤ 2⁻¹ ^ 10 * W ^ (q - 1) * E P dFv := by
  have hj := info_incr_bounds P π hδ' hmass hH
  have hmv := node_mean_value P _ hB hW hj h3
  exact cleanup_budget_drift (lt_of_lt_of_le hB hW).le hmv
    (E_le_const P fun ω => (hj ω).2) hgain hpar

end NodeBudget

/-! ## Part 11. Eq. (output-err) -/

section Output

/-- **Eq. (output-err), first inequality.** `C` is the protocol output, `C'` the refined output
(measurable for the final partition `π`), both in `[-1, 1]`; `|K| ≤ R⁴`; `C ≠ C'` only on
`stop ∪ misreport`. Then `|E[C K]| ≤ E|Z_f| + 2 R⁴ (P(stop) + P(misreport))` with
`Z_f = E[K | π]`. -/
theorem output_err (π : Ω → ℕ) (C C' K : Ω → ℝ) (hC : ∀ ω, |C ω| ≤ 1) (hC' : ∀ ω, |C' ω| ≤ 1)
    (hC'm : Meas π C') {R4 : ℝ} (hK : ∀ ω, |K ω| ≤ R4) (stop mis : Ω → Prop)
    [DecidablePred stop] [DecidablePred mis] (hdiff : ∀ ω, C ω ≠ C' ω → stop ω ∨ mis ω)
    {ps pm : ℝ} (hps : Pr P stop ≤ ps) (hpm : Pr P mis ≤ pm) :
    |E P (fun ω => C ω * K ω)|
      ≤ E P (fun ω => |condE P π K ω|) + 2 * R4 * (ps + pm) := by
  obtain ⟨ω0⟩ := P.nonempty
  have hR : 0 ≤ R4 := (abs_nonneg _).trans (hK ω0)
  have hsplit : E P (fun ω => C ω * K ω)
      = E P (fun ω => C' ω * condE P π K ω) + E P (fun ω => (C ω - C' ω) * K ω) := by
    rw [E_mul_condE P hC'm, ← E_add]
    congr 1; funext ω; ring
  have h1 : |E P (fun ω => C' ω * condE P π K ω)| ≤ E P (fun ω => |condE P π K ω|) := by
    refine (abs_E_le P _).trans (E_mono P fun ω => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hC' ω)
  have hpt : ∀ ω, |(C ω - C' ω) * K ω|
      ≤ 2 * R4 * (if stop ω then (1 : ℝ) else 0) + 2 * R4 * (if mis ω then (1 : ℝ) else 0) := by
    intro ω
    by_cases he : C ω = C' ω
    · rw [he, sub_self, zero_mul, abs_zero]
      split_ifs <;> positivity
    · have hb : |(C ω - C' ω) * K ω| ≤ 2 * R4 := by
        rw [abs_mul]
        have := abs_sub (C ω) (C' ω)
        have h2 : |C ω - C' ω| ≤ 2 := by linarith [hC ω, hC' ω]
        exact mul_le_mul h2 (hK ω) (abs_nonneg _) (by norm_num)
      rcases hdiff ω he with hs | hm
      · simp only [hs, ite_true, mul_one]
        split_ifs <;> linarith
      · simp only [hm, ite_true, mul_one]
        split_ifs <;> linarith
  have h2 : |E P (fun ω => (C ω - C' ω) * K ω)| ≤ 2 * R4 * (ps + pm) := by
    refine (abs_E_le P _).trans ((E_mono P hpt).trans ?_)
    rw [E_add, E_mul_left, E_mul_left, ← Pr_eq_E, ← Pr_eq_E]
    have := mul_le_mul_of_nonneg_left hps (by positivity : (0 : ℝ) ≤ 2 * R4)
    have := mul_le_mul_of_nonneg_left hpm (by positivity : (0 : ℝ) ≤ 2 * R4)
    linarith
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Eq. (output-err), second inequality**, given the numerical bound
`2 R⁴ (2^{-q} + 2 d ε) ≤ 1` (`output_param` below): `|E[C K]| ≤ E|Z_f| + 1`. -/
theorem output_err_one (π : Ω → ℕ) (C C' K : Ω → ℝ) (hC : ∀ ω, |C ω| ≤ 1)
    (hC' : ∀ ω, |C' ω| ≤ 1) (hC'm : Meas π C') {R4 : ℝ} (hK : ∀ ω, |K ω| ≤ R4)
    (stop mis : Ω → Prop) [DecidablePred stop] [DecidablePred mis]
    (hdiff : ∀ ω, C ω ≠ C' ω → stop ω ∨ mis ω) {ps pm : ℝ} (hps : Pr P stop ≤ ps)
    (hpm : Pr P mis ≤ pm) (hnum : 2 * R4 * (ps + pm) ≤ 1) :
    |E P (fun ω => C ω * K ω)| ≤ E P (fun ω => |condE P π K ω|) + 1 :=
  (output_err P π C C' K hC hC' hC'm hK stop mis hdiff hps hpm).trans (by linarith)

end Output

/-! ## Part 12. The parameter inequalities of eqs. (params), (tiny), for every `r ≥ 4` -/

section Params

/-- `R = 2^r`. -/
def Rp (r : ℕ) : ℝ := 2 ^ r
/-- `p = 2r`. -/
def pP (r : ℕ) : ℕ := 2 * r
/-- `q = 32r`. -/
def qP (r : ℕ) : ℕ := 32 * r
/-- `H = 1024 r²`. -/
def HP (r : ℕ) : ℕ := 1024 * r ^ 2
/-- `δ = 2^{-H}`. -/
def δP (r : ℕ) : ℝ := ((2 : ℝ) ^ HP r)⁻¹
/-- `√δ = 2^{-H/2}`. -/
def sδP (r : ℕ) : ℝ := ((2 : ℝ) ^ (512 * r ^ 2))⁻¹
/-- `M = 2^{31} r³`. -/
def MP (r : ℕ) : ℝ := 2 ^ 31 * (r : ℝ) ^ 3
/-- `L = 8M`. -/
def LP (r : ℕ) : ℝ := 8 * MP r
/-- `B = 2^{21} d r³`. -/
def BP (d r : ℕ) : ℝ := 2 ^ 21 * (d : ℝ) * (r : ℝ) ^ 3

theorem two_pow_mul_inv_le_one {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a * ((2 : ℝ) ^ b)⁻¹ ≤ 1 := by
  rw [mul_inv_le_iff₀ (by positivity), one_mul]
  exact pow_le_pow_right₀ (by norm_num) h

theorem four_mul_Rp (r : ℕ) : 4 * Rp r = 2 ^ (r + 2) := by
  unfold Rp; rw [pow_add]; ring

theorem MP_eq (r : ℕ) : MP r = 2 ^ 16 * (qP r : ℝ) * (HP r : ℝ) := by
  unfold MP qP HP; push_cast; ring

theorem BP_eq (d r : ℕ) : BP d r = 64 * (d : ℝ) * (qP r : ℝ) * (HP r : ℝ) := by
  unfold BP qP HP; push_cast; ring

theorem LP_div_BP (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) : LP r / BP d r = 8192 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold LP MP BP
  field_simp
  ring

theorem sqrt_δP (r : ℕ) : √(δP r) = sδP r := by
  have h : δP r = sδP r ^ 2 := by
    unfold δP sδP HP
    rw [inv_pow, ← pow_mul]
    congr 2
    ring
  rw [h, Real.sqrt_sq (by unfold sδP; positivity)]

theorem δP_pos (r : ℕ) : 0 < δP r := by unfold δP; positivity

theorem δP_le_one (r : ℕ) : δP r ≤ 1 := by
  unfold δP; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem sδP_pos (r : ℕ) : 0 < sδP r := by unfold sδP; positivity

theorem δP_le_sδP (r : ℕ) : δP r ≤ sδP r := by
  unfold δP sδP HP
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith))

theorem MP_ge_one (r : ℕ) (hr : 1 ≤ r) : 1 ≤ MP r := by
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold MP
  have : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ this
  nlinarith

theorem K_ge_one (r : ℕ) : 1 ≤ 4 * Rp r := by
  rw [four_mul_Rp]; exact one_le_pow₀ (by norm_num)

theorem Rp_ge_sixteen (r : ℕ) (hr : 4 ≤ r) : 16 ≤ Rp r := by
  unfold Rp
  calc (16 : ℝ) = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr

/-- eq. (tiny), first: `2 δ (4R)^{4p} ≤ 1`. -/
theorem tiny_one (r : ℕ) (hr : 1 ≤ r) : 2 * δP r * (4 * Rp r) ^ (4 * pP r) ≤ 1 := by
  have e : 2 * δP r * (4 * Rp r) ^ (4 * pP r)
      = (2 : ℝ) ^ ((r + 2) * (4 * (2 * r)) + 1) * ((2 : ℝ) ^ HP r)⁻¹ := by
    unfold δP pP
    rw [four_mul_Rp, ← pow_mul, pow_succ]
    ring
  rw [e]
  exact two_pow_mul_inv_le_one (by unfold HP; nlinarith)

/-- eq. (tiny), second: `2^{12} R^{20} √δ ≤ 1`. -/
theorem tiny_two (r : ℕ) (hr : 1 ≤ r) : 2 ^ 12 * Rp r ^ 20 * sδP r ≤ 1 := by
  have e : 2 ^ 12 * Rp r ^ 20 * sδP r = (2 : ℝ) ^ (12 + r * 20) * ((2 : ℝ) ^ (512 * r ^ 2))⁻¹ := by
    unfold Rp sδP; rw [← pow_mul, pow_add]
  rw [e]
  exact two_pow_mul_inv_le_one (by nlinarith)

/-- eq. (tiny), third: `2^8 R^6 2^{-q} ≤ 1`. -/
theorem tiny_three (r : ℕ) (hr : 1 ≤ r) : 2 ^ 8 * Rp r ^ 6 * ((2 : ℝ) ^ qP r)⁻¹ ≤ 1 := by
  have e : 2 ^ 8 * Rp r ^ 6 * ((2 : ℝ) ^ qP r)⁻¹ = (2 : ℝ) ^ (8 + r * 6) * ((2 : ℝ) ^ qP r)⁻¹ := by
    unfold Rp; rw [← pow_mul, pow_add]
  rw [e]
  exact two_pow_mul_inv_le_one (by unfold qP; omega)

/-- Child-event parameter: `2 √δ (4R)² ≤ M`. -/
theorem child_param (r : ℕ) (hr : 1 ≤ r) : 2 * sδP r * (4 * Rp r) ^ 2 ≤ MP r := by
  have e : 2 * sδP r * (4 * Rp r) ^ 2 = (2 : ℝ) ^ ((r + 2) * 2 + 1) * ((2 : ℝ) ^ (512 * r ^ 2))⁻¹ := by
    unfold sδP; rw [four_mul_Rp, ← pow_mul, pow_succ]; ring
  rw [e]
  exact (two_pow_mul_inv_le_one (by nlinarith)).trans (MP_ge_one r hr)

/-- Residual of the bin predictor: `1 + (8R²)² ε ≤ 2` with `ε = R^8 √δ`. -/
theorem residual_param (r : ℕ) (hr : 1 ≤ r) : 1 + (8 * Rp r ^ 2) ^ 2 * (Rp r ^ 8 * sδP r) ≤ 2 := by
  have e : (8 * Rp r ^ 2) ^ 2 * (Rp r ^ 8 * sδP r)
      = (2 : ℝ) ^ (6 + r * 12) * ((2 : ℝ) ^ (512 * r ^ 2))⁻¹ := by
    unfold Rp sδP
    rw [pow_add, show (2 : ℝ) ^ 6 = 64 by norm_num, pow_mul (2 : ℝ) r 12]
    ring
  rw [e]
  linarith [two_pow_mul_inv_le_one (a := 6 + r * 12) (b := 512 * r ^ 2) (by nlinarith)]

/-- Merging: `R^8 √δ < 1` (so the most probable bin, of mass `≥ R^{-8}`, has mass `> √δ`). -/
theorem merge_param (r : ℕ) (hr : 1 ≤ r) : Rp r ^ 8 * sδP r < 1 := by
  unfold Rp sδP
  rw [← pow_mul, mul_inv_lt_iff₀ (by positivity), one_mul]
  exact pow_lt_pow_right₀ (by norm_num) (by nlinarith)

/-- Bin counts: `2(2R^5 + 2) ≤ R^8` and `8R² + 2 ≤ R^8`. -/
theorem bins_param (r : ℕ) (hr : 4 ≤ r) :
    2 * (2 * Rp r ^ 5 + 2) ≤ Rp r ^ 8 ∧ 8 * Rp r ^ 2 + 2 ≤ Rp r ^ 8 := by
  have hR := Rp_ge_sixteen r hr
  have h5 : (1 : ℝ) ≤ Rp r ^ 5 := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ Rp r ^ 2 := one_le_pow₀ (by linarith)
  have h3 : (16 : ℝ) ^ 3 ≤ Rp r ^ 3 := pow_le_pow_left₀ (by norm_num) hR 3
  have h6 : (16 : ℝ) ^ 6 ≤ Rp r ^ 6 := pow_le_pow_left₀ (by norm_num) hR 6
  constructor
  · have : Rp r ^ 8 = Rp r ^ 3 * Rp r ^ 5 := by ring
    rw [this]; nlinarith
  · have : Rp r ^ 8 = Rp r ^ 6 * Rp r ^ 2 := by ring
    rw [this]; nlinarith

theorem natCast_ge (r : ℕ) (hr : 1 ≤ r) : (1 : ℝ) ≤ r := by exact_mod_cast hr

/-- `H ≤ B` (so `J ≤ 3B + H ≤ 4B`). -/
theorem H_le_B (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) : (HP r : ℝ) ≤ BP d r := by
  have hd' := natCast_ge d hd
  have hr' := natCast_ge r hr
  unfold HP BP; push_cast
  have : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := pow_le_pow_right₀ hr' (by norm_num)
  have : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
  nlinarith

/-- `(q - 1) H ≤ B`, hence `(1 + H/B)^{q-1} ≤ e < 3`. -/
theorem qH_le_B (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ((qP r : ℝ) - 1) * HP r ≤ BP d r := by
  have hd' := natCast_ge d hd
  have hr' := natCast_ge r hr
  unfold qP HP BP; push_cast
  have : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
  have : (0 : ℝ) ≤ (r : ℝ) ^ 2 := by positivity
  nlinarith

theorem exp_param (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) :
    (1 + (HP r : ℝ) / BP d r) ^ (qP r - 1) ≤ 3 := by
  have hB : 0 < BP d r := by
    have := natCast_ge d hd; have := natCast_ge r hr; unfold BP; positivity
  exact one_add_pow_le_three (Nat.cast_nonneg _) hB (qH_le_B d r hd hr)

/-- `3q(H+1) ≤ 2^{-10} M` (linear cleanups obey the budget drift). -/
theorem linear_budget_param (r : ℕ) (hr : 1 ≤ r) :
    3 * (qP r : ℝ) * ((HP r : ℝ) + 1) ≤ 2⁻¹ ^ 10 * MP r := by
  have hr' := natCast_ge r hr
  unfold qP HP MP; push_cast
  have : (r : ℝ) ≤ (r : ℝ) ^ 3 := le_self_pow₀ hr' (by norm_num)
  nlinarith

/-- `3qH ≤ 2^{-10} L` (centred cleanups obey the budget drift). -/
theorem centered_budget_param (r : ℕ) : 3 * (qP r : ℝ) * (HP r : ℝ) ≤ 2⁻¹ ^ 10 * LP r := by
  unfold qP HP LP MP; push_cast
  have : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
  nlinarith

/-- `6dqH + 64B/1024 ≤ B` (the final budget sum). -/
theorem budget_param (d r : ℕ) :
    6 * (d : ℝ) * (qP r : ℝ) * (HP r : ℝ) + 64 * BP d r / 1024 ≤ BP d r := by
  unfold qP HP BP; push_cast
  have : (0 : ℝ) ≤ (d : ℝ) * (r : ℝ) ^ 3 := by positivity
  nlinarith

theorem neg_log_δP (r : ℕ) : -Real.log (δP r) ≤ HP r := neg_log_two_pow_inv_le (HP r)

theorem neg_log_sδP (r : ℕ) : -Real.log (sδP r) ≤ HP r :=
  (neg_log_two_pow_inv_le (512 * r ^ 2)).trans (by unfold HP; push_cast; nlinarith [sq_nonneg (r : ℝ)])

/-- The root is clean (Section 4, parameter part): `4H + 4H ≤ M`. -/
theorem root_param (r : ℕ) : 4 * (HP r : ℝ) + 4 * HP r ≤ MP r := by
  unfold HP MP; push_cast
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hr' := natCast_ge r hr
  have : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := pow_le_pow_right₀ hr' (by norm_num)
  nlinarith

/-- eq. (output-err): `2R⁴(2^{-q} + 2dε) ≤ 1` with `ε = R^8 √δ`, given `2d ≤ R`. -/
theorem output_param (d r : ℕ) (hr : 1 ≤ r) (hd : 2 * (d : ℝ) ≤ Rp r) :
    2 * Rp r ^ 4 * (((2 : ℝ) ^ qP r)⁻¹ + 2 * d * (Rp r ^ 8 * sδP r)) ≤ 1 := by
  have hR : 0 < Rp r := by unfold Rp; positivity
  have h1 : 2 * Rp r ^ 4 * ((2 : ℝ) ^ qP r)⁻¹ ≤ 1 / 2 := by
    have e : 2 * Rp r ^ 4 * ((2 : ℝ) ^ qP r)⁻¹ * 2
        = (2 : ℝ) ^ (2 + r * 4) * ((2 : ℝ) ^ qP r)⁻¹ := by
      unfold Rp; rw [← pow_mul, pow_add]; ring
    have := two_pow_mul_inv_le_one (a := 2 + r * 4) (b := qP r) (by unfold qP; omega)
    linarith
  have h2 : 2 * Rp r ^ 4 * (2 * d * (Rp r ^ 8 * sδP r)) ≤ 1 / 2 := by
    have hs := sδP_pos r
    have hle : 2 * Rp r ^ 4 * (2 * d * (Rp r ^ 8 * sδP r))
        ≤ 2 * Rp r ^ 4 * (Rp r * (Rp r ^ 8 * sδP r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)
    have e : 2 * Rp r ^ 4 * (Rp r * (Rp r ^ 8 * sδP r)) * 2
        = (2 : ℝ) ^ (2 + r * 13) * ((2 : ℝ) ^ (512 * r ^ 2))⁻¹ := by
      unfold Rp sδP; rw [← pow_mul, pow_add]; ring
    have := two_pow_mul_inv_le_one (a := 2 + r * 13) (b := 512 * r ^ 2) (by nlinarith)
    linarith
  rw [mul_add]
  linarith

/-- The centred-cleanup constant: `16L² - 2M² - 2 ≥ 2L²` for `L = 8M`, `M ≥ 1`. -/
theorem centered_const {M : ℝ} (hM : 1 ≤ M) : 2 * (8 * M) ^ 2 ≤ 16 * (8 * M) ^ 2 - 2 * M ^ 2 - 2 := by
  nlinarith

end Params

/-! ## Part 13. Bridge to `XorFG.Interval.CleanTail` -/

section Bridge

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem E_map {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (T : V →ₗ[ℝ] W')
    (X : Ω → V) : E P (fun ω => T (X ω)) = T (E P X) := by
  unfold E; rw [map_sum]; simp [map_smul]

theorem cmean_map {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (T : V →ₗ[ℝ] W')
    (S : Ω → Prop) [DecidablePred S] (X : Ω → V) :
    cmean P S (fun ω => T (X ω)) = T (cmean P S X) := by
  unfold cmean esum; rw [map_smul, map_sum]; simp [map_smul]

/-- Linear cleanliness passes to any contraction of the combined vector, in particular to the
`A`-block or the `D`-block alone. -/
theorem LinClean.map {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Ω → V}
    {M δ : ℝ} (h : LinClean P X M δ) (T : V →ₗ[ℝ] W') (hT : ∀ x, ‖T x‖ ≤ ‖x‖) :
    LinClean P (fun ω => T (X ω)) M δ := by
  intro S _ h1 h2
  have e : cmean P S (fun ω => T (X ω) - E P (fun ω => T (X ω)))
      = T (cmean P S (fun ω => X ω - E P X)) := by
    rw [E_map, ← cmean_map]
    congr 1; funext ω; rw [map_sub]
  rw [e]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hT _) 2).trans (h S h1 h2)

/-- **Bridge.** If at time `l` the conditional law on every `F_l`-atom is linearly clean for
`A` (with `g_l = E[A | F_l]`, `‖A - g_l‖ ≤ K`) and the parameters satisfy eq. (tiny), then
`XorFG.Interval.CleanTail P F A g (2p) M l` holds (its second disjunct, at every `ω`). -/
theorem cleanTail_of_linClean (F : Filt Ω) (A : Ω → W) (g : ℕ → Ω → W) (l p : ℕ)
    {M δ K : ℝ} (hg : ∀ ω, g l ω = condE P (F.σ l) A ω)
    (hlin : ∀ ω0, LinClean (XorFG.Interval.restrict P (F.σ l) ω0) (fun x => A x.1) M δ)
    (hK : ∀ ω, ‖A ω - g l ω‖ ≤ K) (hM : 1 ≤ M) (hK1 : 1 ≤ K) (hδ : 0 < δ) (hp : 1 ≤ p)
    (htiny : 2 * δ * K ^ (4 * p) ≤ 1) : XorFG.Interval.CleanTail P F A g (2 * p) M l := by
  intro ω
  right
  intro θ hθ hθ1
  set Q := XorFG.Interval.restrict P (F.σ l) ω
  have hEQ : E Q (fun x => A x.1) = g l ω := by
    rw [XorFG.Interval.E_restrict, hg]
  have hgat : ∀ x : XorFG.Interval.Atom (F.σ l) ω, g l x.1 = g l ω := by
    intro x
    rw [hg, hg]
    exact condE_meas P (F.σ l) A x.1 ω x.2
  have hθat : ∀ x : XorFG.Interval.Atom (F.σ l) ω, θ x.1 = θ ω := fun x => hθ x.1 ω x.2
  rw [← XorFG.Interval.mom_restrict]
  have hfun : (fun x : XorFG.Interval.Atom (F.σ l) ω => ⟪θ x.1, A x.1 - g l x.1⟫ ^ 2)
      = fun x => proj Q (fun x => A x.1) (θ ω) x ^ 2 := by
    funext x
    unfold proj
    rw [hEQ, hθat x, hgat x]
  rw [hfun]
  have hKQ : ∀ x : XorFG.Interval.Atom (F.σ l) ω, ‖A x.1 - E Q (fun x => A x.1)‖ ≤ K := by
    intro x
    rw [hEQ, ← hgat x]
    exact hK x.1
  exact (clean_tail Q (hlin ω) (hθ1 ω).le hKQ hM hK1 hδ hp htiny).2 (2 * p) (by omega) le_rfl

end Bridge

/-! ## Part 14. Section 4 statements at the paper's parameters -/

section Paper

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Eq. (clean-tail) at the parameters of eq. (params): `K = 4R`, `p = 2r`, `M = 2^{31} r³`,
`δ = 2^{-1024 r²}`, any `r ≥ 1`. -/
theorem clean_tail_paper (r : ℕ) (hr : 1 ≤ r) {X : Ω → V} (hlin : LinClean P X (MP r) (δP r))
    {θ : V} (hθ : ‖θ‖ ≤ 1) (hK : ∀ ω, ‖X ω - E P X‖ ≤ 4 * Rp r) :
    Pr P (fun ω => √(MP r) < |proj P X θ ω|) < 2 * δP r ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 2 * pP r → mom P j (fun ω => proj P X θ ω ^ 2) ≤ 2 * MP r :=
  clean_tail P hlin hθ hK (MP_ge_one r hr) (K_ge_one r) (δP_pos r) (by unfold pP; omega)
    (tiny_one r hr)

/-- The child-event parameter in the form used by Part 4: `2 √δ (4R)² ≤ M`. -/
theorem child_param_sqrt (r : ℕ) (hr : 1 ≤ r) : 2 * √(δP r) * (4 * Rp r) ^ 2 ≤ MP r := by
  rw [sqrt_δP]; exact child_param r hr

/-- Child events at the paper's parameters: second moment `≤ 2M` and mean shift `≤ 2M` on every
event of mass `≥ √δ` at a linearly clean node. -/
theorem child_bounds_paper (r : ℕ) (hr : 1 ≤ r) {X : Ω → V} (hlin : LinClean P X (MP r) (δP r))
    (hK : ∀ ω, ‖X ω - E P X‖ ≤ 4 * Rp r) (S : Ω → Prop) [DecidablePred S]
    (hS : √(δP r) ≤ Pr P S) :
    (∀ θ : V, ‖θ‖ ≤ 1 → cmean P S (fun ω => proj P X θ ω ^ 2) ≤ 2 * MP r) ∧
      ‖cmean P S X - E P X‖ ^ 2 ≤ 2 * MP r := by
  have htail := hlin.tail P (p := pP r) hK (MP_ge_one r hr) (K_ge_one r) (δP_pos r)
    (by unfold pP; omega) (tiny_one r hr)
  have hM0 : 0 ≤ MP r := le_trans zero_le_one (MP_ge_one r hr)
  refine ⟨fun θ hθ => child_second_moment P hθ hK hM0 (δP_pos r) (htail θ hθ)
    (child_param_sqrt r hr) S hS, ?_⟩
  exact child_mean_shift P hK hM0 (δP_pos r) htail (child_param_sqrt r hr) S hS

/-- The merging rule at the paper's parameters: at most `R^8` bins, threshold `√δ`. -/
theorem merge_rule_paper (r : ℕ) (hr : 1 ≤ r) {β : Type} [Fintype β] [DecidableEq β]
    (bin : Ω → β) (hcard : (Fintype.card β : ℝ) ≤ Rp r ^ 8) (kstar : β)
    (hmax : ∀ k, Pr P (fun ω => bin ω = k) ≤ Pr P (fun ω => bin ω = kstar)) :
    (∀ ω, √(δP r) ≤ Pr P (fun ω' => mergeBin P bin (√(δP r)) kstar ω'
        = mergeBin P bin (√(δP r)) kstar ω)) ∧
      Pr P (fun ω => mergeBin P bin (√(δP r)) kstar ω ≠ bin ω) ≤ Rp r ^ 8 * √(δP r) :=
  merge_rule P bin (Real.sqrt_nonneg _) hcard (by rw [sqrt_δP]; exact merge_param r hr) kstar hmax

end Paper

end XorFG.Cleanup

#print axioms XorFG.Cleanup.tail_upper
#print axioms XorFG.Cleanup.tail_two_sided
#print axioms XorFG.Cleanup.tail_moment
#print axioms XorFG.Cleanup.clean_tail
#print axioms XorFG.Cleanup.clean_tail_paper
#print axioms XorFG.Cleanup.child_second_moment
#print axioms XorFG.Cleanup.child_mean_shift
#print axioms XorFG.Cleanup.child_cov_bilinear
#print axioms XorFG.Cleanup.child_cov_opNorm
#print axioms XorFG.Cleanup.parent_cov_opNorm
#print axioms XorFG.Cleanup.child_shift_blocks
#print axioms XorFG.Cleanup.child_bounds_paper
#print axioms XorFG.Cleanup.merge_rule
#print axioms XorFG.Cleanup.merge_rule_paper
#print axioms XorFG.Cleanup.drift_ineq
#print axioms XorFG.Cleanup.linear_cleanup_gain_blocks
#print axioms XorFG.Cleanup.linear_cleanup_gain
#print axioms XorFG.Cleanup.centered_cleanup_gain
#print axioms XorFG.Cleanup.centered_cleanup_gain_clean
#print axioms XorFG.Cleanup.residual_bound
#print axioms XorFG.Cleanup.mean_value_step
#print axioms XorFG.Cleanup.one_add_pow_le_three
#print axioms XorFG.Cleanup.entropy_bound
#print axioms XorFG.Cleanup.abel_le
#print axioms XorFG.Cleanup.info_le_four
#print axioms XorFG.Cleanup.info_budget
#print axioms XorFG.Cleanup.E_info_split
#print axioms XorFG.Cleanup.linear_cleanup_budget
#print axioms XorFG.Cleanup.centered_cleanup_budget
#print axioms XorFG.Cleanup.output_err
#print axioms XorFG.Cleanup.output_err_one
#print axioms XorFG.Cleanup.tiny_one
#print axioms XorFG.Cleanup.tiny_two
#print axioms XorFG.Cleanup.tiny_three
#print axioms XorFG.Cleanup.child_param
#print axioms XorFG.Cleanup.residual_param
#print axioms XorFG.Cleanup.merge_param
#print axioms XorFG.Cleanup.bins_param
#print axioms XorFG.Cleanup.exp_param
#print axioms XorFG.Cleanup.linear_budget_param
#print axioms XorFG.Cleanup.centered_budget_param
#print axioms XorFG.Cleanup.budget_param
#print axioms XorFG.Cleanup.output_param
#print axioms XorFG.Cleanup.root_param
#print axioms XorFG.Cleanup.LinClean.map
#print axioms XorFG.Cleanup.cleanTail_of_linClean
