import XorFG.Prob
import XorFG.Dyadic
import XorFG.Hyp
import XorFG.Contraction

/-!
# Interval estimates of Section 5 (Correia, *Fourier growth of XOR fibers*)

* `qproj` : eq. (Qproj) of Lemma 5.1.
* `qg_grid` : eq. (Qg) on any deterministic coarser grid containing `0`.
* `prop_dyadic`, `prop_dyadic_max` : Proposition 5.2, eqs. (dyadic) and (dyadic-max).
* `contract_*` : the expectation bounds of Lemma 6.1 (contract).

The classical inequalities `Hyp.Doob`, `Hyp.BDGvec`, `Hyp.BDGscalar` and the inputs of Section 4
(clean-tail, the pointwise bound `‖g_t‖² ≤ 8B`, `g_0 = 0`, (C-energy)) are explicit hypotheses.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace

namespace XorFG.Interval
open XorFG.Prob

variable {Ω : Type} [Fintype Ω]

/-! ## Restriction of a finite probability space to an atom -/

section Restrict

variable (P : FinProb Ω) (π : Ω → ℕ) (ω0 : Ω)

/-- The atom of `ω0` as a type. -/
abbrev Atom := {ω // π ω = π ω0}

theorem sum_atom {V : Type*} [AddCommMonoid V] (f : Ω → V) :
    ∑ x : Atom π ω0, f x.1 = ∑ ω ∈ atom π ω0, f ω :=
  (Finset.sum_subtype (atom π ω0) (fun _ => mem_atom) f).symm

/-- The conditional law on the atom of `ω0`. -/
def restrict : FinProb (Atom π ω0) where
  μ x := P.μ x.1 / mass P π ω0
  pos x := div_pos (P.pos _) (mass_pos P π ω0)
  sum_one := by
    rw [← sum_div, sum_atom π ω0 (fun ω => P.μ ω)]
    exact div_self (mass_pos P π ω0).ne'

theorem E_restrict {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Ω → V) :
    E (restrict P π ω0) (fun x => f x.1) = condE P π f ω0 := by
  simp only [E, restrict, condE]
  rw [smul_sum, ← sum_atom π ω0 (fun ω => (mass P π ω0)⁻¹ • (P.μ ω • f ω))]
  refine sum_congr rfl fun x _ => ?_
  rw [smul_smul, div_eq_inv_mul]

theorem mom_restrict (j : ℕ) (f : Ω → ℝ) :
    mom (restrict P π ω0) j (fun x => f x.1) = condMom P π j f ω0 := by
  unfold mom condMom
  rw [E_restrict P π ω0 (fun ω => |f ω| ^ j)]

end Restrict

/-! ## Shifted filtration on an atom -/

section Shift

variable (P : FinProb Ω) (F : Filt Ω) (l : ℕ) (ω0 : Ω)

/-- The filtration `t ↦ F_{l+t}` restricted to the atom of `ω0` in `F_l`. -/
def shiftFilt : Filt (Atom (F.σ l) ω0) where
  σ t x := F.σ (l + t) x.1
  refines t x y h := F.refines (l + t) x.1 y.1 h

theorem sum_shift_atom {V : Type*} [AddCommMonoid V] (t : ℕ) (x : Atom (F.σ l) ω0) (f : Ω → V) :
    ∑ y ∈ atom ((shiftFilt F l ω0).σ t) x, f y.1 = ∑ ω ∈ atom (F.σ (l + t)) x.1, f ω := by
  classical
  have hsub : atom (F.σ (l + t)) x.1 ⊆ atom (F.σ l) ω0 := by
    intro ω hω
    rw [mem_atom] at hω ⊢
    rw [F.refines_of_le (Nat.le_add_right l t) ω x.1 hω]
    exact x.2
  rw [atom, sum_filter]
  show (∑ a : Atom (F.σ l) ω0, if F.σ (l + t) a.1 = F.σ (l + t) x.1 then f a.1 else 0) = _
  rw [sum_atom (F.σ l) ω0 (fun ω => if F.σ (l + t) ω = F.σ (l + t) x.1 then f ω else 0)]
  rw [← sum_filter]
  congr 1
  ext ω
  simp only [mem_filter, mem_atom]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨mem_atom.1 (hsub (mem_atom.2 h)), h⟩

theorem mass_shift (t : ℕ) (x : Atom (F.σ l) ω0) :
    mass (restrict P (F.σ l) ω0) ((shiftFilt F l ω0).σ t) x
      = mass P (F.σ (l + t)) x.1 / mass P (F.σ l) ω0 := by
  show ∑ y ∈ atom ((shiftFilt F l ω0).σ t) x, P.μ y.1 / mass P (F.σ l) ω0 = _
  rw [← sum_div, sum_shift_atom F l ω0 t x (fun ω => P.μ ω)]
  rfl

theorem condE_shift {V : Type*} [AddCommGroup V] [Module ℝ V] (t : ℕ)
    (f : Ω → V) (x : Atom (F.σ l) ω0) :
    condE (restrict P (F.σ l) ω0) ((shiftFilt F l ω0).σ t) (fun y => f y.1) x
      = condE P (F.σ (l + t)) f x.1 := by
  have hm := mass_pos P (F.σ l) ω0
  unfold condE
  rw [mass_shift P F l ω0 t x]
  simp only [restrict]
  have : ∑ y ∈ atom ((shiftFilt F l ω0).σ t) x, (P.μ y.1 / mass P (F.σ l) ω0) • f y.1
      = (mass P (F.σ l) ω0)⁻¹ • ∑ ω ∈ atom (F.σ (l + t)) x.1, P.μ ω • f ω := by
    rw [smul_sum, ← sum_shift_atom F l ω0 t x]
    refine sum_congr rfl fun y _ => ?_
    rw [smul_smul, div_eq_inv_mul]
  rw [this, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hm.ne', mul_one]

end Shift

/-! ## Elementary moment facts -/

section Moments

variable (P : FinProb Ω)

/-- `‖f²‖_j = ‖f‖_{2j}²`. -/
theorem mom_sq {j : ℕ} (hj : j ≠ 0) (f : Ω → ℝ) :
    mom P j (fun ω => f ω ^ 2) = mom P (2 * j) f ^ 2 := by
  rw [mom_eq_iff P hj _ (sq_nonneg _), ← pow_mul, mom_pow P (by omega)]
  congr 1
  funext ω
  rw [abs_pow, ← pow_mul]

theorem condMom_mono (π : Ω → ℕ) (j : ℕ) {f g : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    (hfg : ∀ ω, f ω ≤ g ω) (ω : Ω) : condMom P π j f ω ≤ condMom P π j g ω := by
  unfold condMom
  refine Real.rpow_le_rpow (condE_nonneg P (fun _ => by positivity) ω) ?_ (by positivity)
  refine condE_mono P (fun ω' => ?_) ω
  rw [abs_of_nonneg (hf ω'), abs_of_nonneg ((hf ω').trans (hfg ω'))]
  exact pow_le_pow_left₀ (hf ω') (hfg ω') j

theorem condMom_of_zero_on_atom (π : Ω → ℕ) {j : ℕ} (hj : j ≠ 0) {f : Ω → ℝ} (ω : Ω)
    (hf : ∀ ω' ∈ atom π ω, f ω' = 0) : condMom P π j f ω = 0 := by
  unfold condMom condE
  have : ∑ ω' ∈ atom π ω, P.μ ω' • |f ω'| ^ j = 0 :=
    sum_eq_zero fun ω' hω' => by rw [hf ω' hω']; simp [hj]
  rw [this, smul_zero, Real.zero_rpow (by positivity)]

/-- Conditional Jensen for squares through a finer conditional expectation, then the tower
property: `‖(E[Y | π'])²‖_{j | π} ≤ ‖Y²‖_{j | π}` when `π'` refines `π`. -/
theorem condMom_condE_sq_le {π π' : Ω → ℕ} (h : Refines π' π) (j : ℕ) (Y : Ω → ℝ) (ω : Ω) :
    condMom P π j (fun ω => condE P π' Y ω ^ 2) ω ≤ condMom P π j (fun ω => Y ω ^ 2) ω := by
  unfold condMom
  refine Real.rpow_le_rpow (condE_nonneg P (fun _ => by positivity) ω) ?_ (by positivity)
  have hfun : (fun ω => |Y ω ^ 2| ^ j) = (fun ω => |Y ω| ^ (2 * j)) := by
    funext ω; rw [abs_pow, ← pow_mul]
  calc condE P π (fun ω => |condE P π' Y ω ^ 2| ^ j) ω
      ≤ condE P π (condE P π' (fun ω => |Y ω ^ 2| ^ j)) ω := by
        refine condE_mono P (fun ω' => ?_) ω
        rw [abs_pow, ← pow_mul, hfun]
        exact abs_pow_condE_le P π' Y (2 * j) ω'
    _ = _ := by rw [condE_condE P h]

/-- `|μ|^{1/p}` style step: the factor `4p/(4p-1)` of Doob's inequality at `z = 4p` is at
most `2`. -/
theorem doob_const_le {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ ((2 * (2 * p) : ℕ) : ℝ) / ((2 * (2 * p) : ℕ) - 1) ∧
      ((2 * (2 * p) : ℕ) : ℝ) / ((2 * (2 * p) : ℕ) - 1) ≤ 2 := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  push_cast
  have hpos : (0 : ℝ) < 2 * (2 * p) - 1 := by linarith
  refine ⟨div_nonneg (by linarith) hpos.le, ?_⟩
  rw [div_le_iff₀ hpos]; linarith

end Moments

/-! ## Martingales from conditional expectations, projected martingales on an atom -/

section Mart

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {P : FinProb Ω} {F : Filt Ω}

/-- `g_t = E[A | F_t]` is a martingale. -/
theorem isMart_of_condE {A : Ω → W} {g : ℕ → Ω → W} (hg : ∀ t, g t = condE P (F.σ t) A) :
    IsMart P F g := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [hg t]; exact condE_meas P _ A
  · rw [hg (t + 1), hg t]
    exact condE_condE P (F.refines_of_le (Nat.le_succ t)) A

variable (F)

/-- `N_t = ⟪θ, g_{l+t} - g_l⟫` on the atom of `ω0` in `F_l`. -/
def projMart (g : ℕ → Ω → W) (θ : Ω → W) (l : ℕ) (ω0 : Ω) :
    ℕ → Atom (F.σ l) ω0 → ℝ :=
  fun t x => ⟪θ x.1, g (l + t) x.1 - g l x.1⟫

variable {F}

theorem projMart_isMart {g : ℕ → Ω → W} (hg : IsMart P F g) {θ : Ω → W}
    {l : ℕ} (hθ : Meas (F.σ l) θ) (ω0 : Ω) :
    IsMart (restrict P (F.σ l) ω0) (shiftFilt F l ω0) (projMart F g θ l ω0) := by
  refine ⟨fun t x y hxy => ?_, fun t => ?_⟩
  · have hxy' : F.σ (l + t) x.1 = F.σ (l + t) y.1 := hxy
    simp only [projMart]
    rw [Meas.of_le hθ (Nat.le_add_right l t) x.1 y.1 hxy', hg.1 (l + t) x.1 y.1 hxy',
      Meas.of_le (hg.1 l) (Nat.le_add_right l t) x.1 y.1 hxy']
  · funext x
    have hθ' : Meas (F.σ (l + t)) θ := Meas.of_le hθ (Nat.le_add_right l t)
    have hgl : Meas (F.σ (l + t)) (g l) := Meas.of_le (hg.1 l) (Nat.le_add_right l t)
    refine (condE_shift P F l ω0 t (fun ω => ⟪θ ω, g (l + (t + 1)) ω - g l ω⟫) x).trans ?_
    rw [condE_inner_left P hθ', condE_sub, condE_of_meas P hgl]
    simp only [projMart]
    congr 2
    have := hg.2 (l + t)
    rw [← add_assoc, this]

theorem projMart_zero (g : ℕ → Ω → W) (θ : Ω → W) (l : ℕ) (ω0 : Ω) (x : Atom (F.σ l) ω0) :
    projMart F g θ l ω0 0 x = 0 := by
  simp [projMart]

theorem sum_Ioc_eq_sum_range (f : ℕ → ℝ) (l h : ℕ) :
    ∑ t ∈ Ioc l h, f t = ∑ k ∈ range (h - l), f (l + k + 1) := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range, Nat.add_sub_add_right]
  refine sum_congr rfl fun k _ => ?_
  congr 1; omega

theorem sqFun_projMart (g : ℕ → Ω → W) (θ : Ω → W) (l h : ℕ) (ω0 : Ω) (x : Atom (F.σ l) ω0) :
    sqFun (projMart F g θ l ω0) (h - l) x
      = ∑ t ∈ Ioc l h, ⟪g t x.1 - g (t - 1) x.1, θ x.1⟫ ^ 2 := by
  rw [sum_Ioc_eq_sum_range]
  unfold sqFun
  refine sum_congr rfl fun k _ => ?_
  simp only [projMart, Real.norm_eq_abs, sq_abs]
  rw [← inner_sub_right, real_inner_comm]
  have e1 : l + k + 1 - 1 = l + k := by omega
  have e2 : l + (k + 1) = l + k + 1 := by omega
  rw [e1, e2]
  congr 2
  abel

end Mart

/-! ## Eq. (Qproj) -/

section Qproj

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **(clean-tail), conditional form at time `l`** (paper eq. (clean-tail), Section 4, used at
`j = 2p` in the proof of (Qproj)). At every `ω`, either the martingale `g` is frozen after `l` on
the `F_l`-atom of `ω` (the paper's "already stopped at time `l`, all future increments vanish"),
or for every `F_l`-measurable unit direction `θ` the conditional moment
`‖⟪θ, A - g_l⟫²‖_{j | F_l}(ω)` is at most `2M` (the paper's `‖Y²‖_j ≤ 2M` at a clean node). -/
def CleanTail (P : FinProb Ω) (F : Filt Ω) (A : Ω → W) (g : ℕ → Ω → W) (j : ℕ) (M : ℝ)
    (l : ℕ) : Prop :=
  ∀ ω, (∀ ω' ∈ atom (F.σ l) ω, ∀ t, l ≤ t → g t ω' = g l ω') ∨
    ∀ θ : Ω → W, Meas (F.σ l) θ → (∀ ω', ‖θ ω'‖ = 1) →
      condMom P (F.σ l) j (fun ω' => ⟪θ ω', A ω' - g l ω'⟫ ^ 2) ω ≤ 2 * M

open Classical in
/-- `v / ‖v‖`, or the fixed vector `e` when `v = 0`. -/
def unitOr (e v : W) : W := if v = 0 then e else ‖v‖⁻¹ • v

theorem norm_unitOr {e : W} (he : ‖e‖ = 1) (v : W) : ‖unitOr e v‖ = 1 := by
  unfold unitOr
  split_ifs with hv
  · exact he
  · rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)

theorem eq_norm_smul_unitOr (e v : W) : v = ‖v‖ • unitOr e v := by
  unfold unitOr
  split_ifs with hv
  · simp [hv]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

/-- (Qproj) for one fixed direction at one atom, from the clean-tail bound at that atom. -/
theorem qproj_of_tail (hDoob : Hyp.Doob) (hBDG : Hyp.BDGvec) (P : FinProb Ω) (F : Filt Ω)
    (A : Ω → W) (g : ℕ → Ω → W) (hg : ∀ t, g t = condE P (F.σ t) A) {p : ℕ} (hp : 1 ≤ p)
    {M : ℝ} {l h : ℕ} (hlh : l ≤ h) (θ : Ω → W) (hθ : Meas (F.σ l) θ) (ω : Ω)
    (htail : condMom P (F.σ l) (2 * p) (fun ω' => ⟪θ ω', A ω' - g l ω'⟫ ^ 2) ω ≤ 2 * M) :
    condMom P (F.σ l) (2 * p)
      (fun ω' => ∑ t ∈ Ioc l h, ⟪g t ω' - g (t - 1) ω', θ ω'⟫ ^ 2) ω ≤ 128 * p * M := by
  set P' := restrict P (F.σ l) ω
  set F' := shiftFilt F l ω
  set N := projMart F g θ l ω
  have hgm : IsMart P F g := isMart_of_condE hg
  have hN : IsMartUpTo P' F' (h - l) N := (projMart_isMart hgm hθ ω).upTo (h - l)
  have hN0 : ∀ x, N 0 x = 0 := projMart_zero g θ l ω
  have k1 : condMom P (F.σ l) (2 * p)
      (fun ω' => ∑ t ∈ Ioc l h, ⟪g t ω' - g (t - 1) ω', θ ω'⟫ ^ 2) ω
        = mom P' (2 * p) (sqFun N (h - l)) := by
    rw [← mom_restrict P (F.σ l) ω]
    congr 1; funext x; exact (sqFun_projMart g θ l h ω x).symm
  have k2 := hBDG _ P' F' ℝ N (h - l) (2 * p) (by omega) hN hN0
  have k3 : mom P' (2 * p) (fun x => maxFun N (h - l) x ^ 2)
      = mom P' (2 * (2 * p)) (maxFun N (h - l)) ^ 2 := mom_sq P' (by omega) _
  have k4 := hDoob _ P' F' ℝ N (h - l) (2 * (2 * p)) (by omega) hN
  have k5 : mom P' (2 * (2 * p)) (fun x => ‖N (h - l) x‖) ^ 2
      = mom P' (2 * p) (fun x => N (h - l) x ^ 2) := by
    rw [mom_sq P' (by omega)]
    congr 1
    simp only [Real.norm_eq_abs]; exact mom_abs P' _ _
  have k6 : mom P' (2 * p) (fun x => N (h - l) x ^ 2)
      = condMom P (F.σ l) (2 * p)
          (fun ω' => condE P (F.σ h) (fun ω'' => ⟪θ ω'', A ω'' - g l ω''⟫) ω' ^ 2) ω := by
    rw [← mom_restrict P (F.σ l) ω]
    congr 1; funext x
    show ⟪θ x.1, g (l + (h - l)) x.1 - g l x.1⟫ ^ 2 = _
    rw [Nat.add_sub_cancel' hlh]
    have hθh : Meas (F.σ h) θ := Meas.of_le hθ hlh
    have hglh : Meas (F.σ h) (g l) := Meas.of_le (hgm.1 l) hlh
    rw [condE_inner_left P hθh, condE_sub, condE_of_meas P hglh, ← hg h]
  have k7 := condMom_condE_sq_le P (F.refines_of_le hlh) (2 * p)
    (fun ω'' => ⟪θ ω'', A ω'' - g l ω''⟫) ω
  obtain ⟨hk0, hk2⟩ := doob_const_le hp
  set k := ((2 * (2 * p) : ℕ) : ℝ) / ((2 * (2 * p) : ℕ) - 1)
  set b := mom P' (2 * (2 * p)) (maxFun N (h - l))
  set c := mom P' (2 * (2 * p)) (fun x => ‖N (h - l) x‖)
  have hb0 : 0 ≤ b := mom_nonneg _ _ _
  have hc0 : 0 ≤ c := mom_nonneg _ _ _
  have hc2 : c ^ 2 ≤ 2 * M := by rw [k5, k6]; exact k7.trans htail
  have hb2 : b ^ 2 ≤ 4 * (2 * M) := by
    have e1 : b ^ 2 ≤ (k * c) ^ 2 := pow_le_pow_left₀ hb0 k4 2
    have e2 : k ^ 2 ≤ 4 := by nlinarith
    calc b ^ 2 ≤ k ^ 2 * c ^ 2 := by rw [← mul_pow]; exact e1
      _ ≤ 4 * c ^ 2 := mul_le_mul_of_nonneg_right e2 (sq_nonneg c)
      _ ≤ 4 * (2 * M) := by linarith
  rw [k1]
  refine k2.trans ?_
  rw [k3]
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  push_cast
  nlinarith

/-- **Eq. (Qproj).** For `g_t = E[A | F_t]`, an interval `(l, h]` and any `F_l`-measurable
direction `θ` with `‖θ‖ ≤ 1`, `‖Σ_{l<t≤h} ⟪Δg_t, θ⟫²‖_{2p | F_l} ≤ 128 p M`, given the
clean-tail hypothesis at time `l` (`j = 2p`), Doob's inequality and the vector BDG inequality. -/
theorem qproj (hDoob : Hyp.Doob) (hBDG : Hyp.BDGvec) (P : FinProb Ω) (F : Filt Ω)
    (A : Ω → W) (g : ℕ → Ω → W) (hg : ∀ t, g t = condE P (F.σ t) A) {p : ℕ} (hp : 1 ≤ p)
    {M : ℝ} (hM : 0 ≤ M) {l h : ℕ} (hlh : l ≤ h) (hclean : CleanTail P F A g (2 * p) M l)
    (θ : Ω → W) (hθ : Meas (F.σ l) θ) (hθ1 : ∀ ω, ‖θ ω‖ ≤ 1) (ω : Ω) :
    condMom P (F.σ l) (2 * p)
      (fun ω' => ∑ t ∈ Ioc l h, ⟪g t ω' - g (t - 1) ω', θ ω'⟫ ^ 2) ω ≤ 128 * p * M := by
  have hbound : (0 : ℝ) ≤ 128 * p * M := by positivity
  rcases hclean ω with hfro | hun
  · -- frozen after `l` on the atom: the projected square sum vanishes there
    rw [condMom_of_zero_on_atom P _ (by omega) ω]
    · exact hbound
    · intro ω' hω'
      refine sum_eq_zero fun t ht => ?_
      rw [mem_Ioc] at ht
      rw [hfro ω' hω' t (by omega), hfro ω' hω' (t - 1) (by omega)]
      simp
  · by_cases hW : ∃ e : W, ‖e‖ = 1
    · obtain ⟨e, he⟩ := hW
      -- unit direction field `θ'` with `θ = ‖θ‖ • θ'`
      set nz : W → W := unitOr e
      have hnz1 : ∀ v, ‖nz v‖ = 1 := norm_unitOr he
      have hnzv : ∀ v : W, v = ‖v‖ • nz v := eq_norm_smul_unitOr e
      set θ' : Ω → W := fun ω => nz (θ ω)
      have hθ' : Meas (F.σ l) θ' := hθ.comp nz
      have hmain := qproj_of_tail hDoob hBDG P F A g hg hp hlh θ' hθ' ω
        (hun θ' hθ' fun ω' => hnz1 _)
      refine le_trans (condMom_mono P _ _ (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
        (fun ω' => ?_) ω) hmain
      refine sum_le_sum fun t _ => ?_
      have hθω : θ ω' = ‖θ ω'‖ • θ' ω' := hnzv (θ ω')
      rw [hθω, real_inner_smul_right, mul_pow]
      have h1 : ‖θ ω'‖ ^ 2 ≤ 1 := by
        have := hθ1 ω'
        nlinarith [norm_nonneg (θ ω')]
      have h2 : 0 ≤ ⟪g t ω' - g (t - 1) ω', θ' ω'⟫ ^ 2 := sq_nonneg _
      nlinarith
    · -- every vector of `W` is zero
      simp only [not_exists] at hW
      have hzero : ∀ v : W, v = 0 := by
        intro v
        by_contra hv
        exact hW (‖v‖⁻¹ • v) (by
          rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv))
      rw [condMom_of_zero_on_atom P _ (by omega) ω]
      · exact hbound
      · intro ω' _
        refine sum_eq_zero fun t _ => ?_
        rw [hzero (θ ω')]; simp

end Qproj

/-! ## Eq. (Qg) on a deterministic coarser grid -/

section Qg

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem B_nonneg (P : FinProb Ω) {g : ℕ → Ω → W} {B : ℝ} (hgB : ∀ t ω, ‖g t ω‖ ^ 2 ≤ 8 * B) :
    0 ≤ B := by
  obtain ⟨ω⟩ := P.nonempty
  have := hgB 0 ω
  nlinarith [sq_nonneg ‖g 0 ω‖]

theorem maxFun_sq_le {X : ℕ → Ω → W} {B : ℝ} (hB : 0 ≤ B) (hXB : ∀ t ω, ‖X t ω‖ ^ 2 ≤ 8 * B)
    (n : ℕ) (ω : Ω) : maxFun X n ω ^ 2 ≤ 8 * B := by
  have h1 : maxFun X n ω ≤ Real.sqrt (8 * B) :=
    maxFun_le fun t _ => Real.le_sqrt_of_sq_le (hXB t ω)
  calc maxFun X n ω ^ 2 ≤ Real.sqrt (8 * B) ^ 2 :=
        pow_le_pow_left₀ (maxFun_nonneg X n ω) h1 2
    _ = 8 * B := Real.sq_sqrt (by linarith)

/-- **Eq. (Qg).** A martingale `g` with `g_0 = 0` and `‖g_t‖² ≤ 8B` everywhere, sampled on any
deterministic monotone grid `s` with `s 0 = 0`, has `‖Q_g‖_j ≤ 64 j B` for `j ≥ 2`. -/
theorem qg_grid (hBDG : Hyp.BDGvec) (P : FinProb Ω) (F : Filt Ω) (g : ℕ → Ω → W)
    (hgm : IsMart P F g) (hg0 : ∀ ω, g 0 ω = 0) {B : ℝ} (hgB : ∀ t ω, ‖g t ω‖ ^ 2 ≤ 8 * B)
    (s : ℕ → ℕ) (hs : Monotone s) (hs0 : s 0 = 0) (n j : ℕ) (hj : 2 ≤ j) :
    mom P j (sqFun (fun i => g (s i)) n) ≤ 64 * j * B := by
  have hB := B_nonneg P hgB
  have h1 := hBDG Ω P (F.sample s hs) W (fun i => g (s i)) n j hj ((hgm.sample s hs).upTo n)
    (fun ω => by simp only [hs0, hg0])
  have h2 : mom P j (fun ω => maxFun (fun i => g (s i)) n ω ^ 2) ≤ 8 * B :=
    mom_le_of_abs_le P (by omega) (by linarith) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact maxFun_sq_le hB (fun t ω => hgB (s t) ω) n ω
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc _ ≤ 8 * j * mom P j (fun ω => maxFun (fun i => g (s i)) n ω ^ 2) := h1
    _ ≤ 8 * j * (8 * B) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 64 * j * B := by ring

/-- (Qg) on the whole time axis (`s = id`). -/
theorem qg (hBDG : Hyp.BDGvec) (P : FinProb Ω) (F : Filt Ω) (g : ℕ → Ω → W)
    (hgm : IsMart P F g) (hg0 : ∀ ω, g 0 ω = 0) {B : ℝ} (hgB : ∀ t ω, ‖g t ω‖ ^ 2 ≤ 8 * B)
    (n j : ℕ) (hj : 2 ≤ j) : mom P j (sqFun g n) ≤ 64 * j * B :=
  qg_grid hBDG P F g hgm hg0 hgB id monotone_id rfl n j hj

end Qg

/-! ## Proposition 5.2 -/

section Dyadic

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The projected inner sum `Σ_{m_I < t ≤ h'_I} ⟪Δh_t, D₀ θ_I⟫²` for `I = ⟨j, c⟩`. -/
def innerSum (D0 : W →L[ℝ] W) (g h : ℕ → Ω → W) (ell j c : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Ioc (Dyadic.mid ell j c) (Dyadic.rgt ell j c),
    ⟪h t ω - h (t - 1) ω, D0 (Dyadic.θ (fun t => g t ω) ell ⟨j, c⟩)⟫ ^ 2

/-- Its maximum over the `2^j` intervals of depth `j`. -/
def innerMax (D0 : W →L[ℝ] W) (g h : ℕ → Ω → W) (ell j : ℕ) (ω : Ω) : ℝ :=
  (range (2 ^ j)).sup' (by simp) (fun c => innerSum D0 g h ell j c ω)

/-- The square sum of `g` on the depth-`j` grid of half-interval endpoints. -/
def gridSq (g : ℕ → Ω → W) (ell j : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range (2 ^ (j + 1)),
    ‖g ((i + 1) * 2 ^ (ell - j - 1)) ω - g (i * 2 ^ (ell - j - 1)) ω‖ ^ 2

theorem innerSum_nonneg (D0 : W →L[ℝ] W) (g h : ℕ → Ω → W) (ell j c : ℕ) (ω : Ω) :
    0 ≤ innerSum D0 g h ell j c ω := sum_nonneg fun _ _ => sq_nonneg _

theorem innerMax_nonneg (D0 : W →L[ℝ] W) (g h : ℕ → Ω → W) (ell j : ℕ) (ω : Ω) :
    0 ≤ innerMax D0 g h ell j ω :=
  (innerSum_nonneg D0 g h ell j 0 ω).trans (le_sup'_of_le _ (by simp) le_rfl)

theorem gridSq_nonneg (g : ℕ → Ω → W) (ell j : ℕ) (ω : Ω) : 0 ≤ gridSq g ell j ω :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem mid_lt_rgt {ell j : ℕ} (hj : j < ell) (c : ℕ) :
    Dyadic.mid ell j c < Dyadic.rgt ell j c := by
  have h2 : 2 ^ (ell - j) = 2 * 2 ^ (ell - j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hX : 0 < 2 ^ (ell - j - 1) := by positivity
  simp only [Dyadic.mid, Dyadic.rgt, h2]
  nlinarith

theorem lft_le_mid (ell j c : ℕ) : Dyadic.lft ell j c ≤ Dyadic.mid ell j c := by
  simp only [Dyadic.lft, Dyadic.mid]; exact Nat.le_add_right _ _

theorem norm_θ_le (g : ℕ → W) (ell : ℕ) (I : Σ _ : ℕ, ℕ) : ‖Dyadic.θ g ell I‖ ≤ 1 := by
  simp only [Dyadic.θ]
  rw [norm_smul, norm_inv, norm_norm]
  by_cases hw : Dyadic.w g ell I = 0
  · simp [hw]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

/-- **Prop. 5.2, one orientation.** `‖Σ_{t=1}^T ⟪Δh_t, D₀ g_{t-1}⟫²‖_p ≤ 2^15 ℓ² p² M B`.
Uses (Qg) for `g` on each depth grid and (Qproj) for `h` at each midpoint. -/
theorem half_bound (hDoob : Hyp.Doob) (hBDG : Hyp.BDGvec) (P : FinProb Ω) (F : Filt Ω)
    (g h : ℕ → Ω → W) (A' : Ω → W) (hgm : IsMart P F g) (hg0 : ∀ ω, g 0 ω = 0)
    {B : ℝ} (hgB : ∀ t ω, ‖g t ω‖ ^ 2 ≤ 8 * B)
    (hh : ∀ t, h t = condE P (F.σ t) A') {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) {ell : ℕ}
    (hT : (2 ^ ell : ℝ) ^ ((2 * p : ℝ)⁻¹) ≤ 2)
    (hch : ∀ l < 2 ^ ell, CleanTail P F A' h (2 * p) M l)
    (D0 : W →L[ℝ] W) (hD0 : ∀ x, ‖D0 x‖ ≤ ‖x‖) :
    mom P p (fun ω => ∑ t ∈ Icc 1 (2 ^ ell), ⟪h t ω - h (t - 1) ω, D0 (g (t - 1) ω)⟫ ^ 2)
      ≤ ell ^ 2 * (2 ^ 15 * p ^ 2 * M * B) := by
  have hB := B_nonneg P hgB
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  -- pathwise chain
  have hpath : ∀ ω, ∑ t ∈ Icc 1 (2 ^ ell), ⟪h t ω - h (t - 1) ω, D0 (g (t - 1) ω)⟫ ^ 2
      ≤ ell * ∑ j ∈ range ell, gridSq g ell j ω * innerMax D0 g h ell j ω := by
    intro ω
    have := Dyadic.pathwise_bound_grid ell (fun t => g t ω) (fun t => h t ω) (hg0 ω)
      D0.toLinearMap (fun j => innerMax D0 g h ell j ω)
      (fun j _ c hc => le_sup'_of_le (fun c => innerSum D0 g h ell j c ω)
        (mem_range.2 hc) le_rfl)
    exact this
  -- moment of each grid square sum
  have hG : ∀ j < ell, mom P (2 * p) (gridSq g ell j) ≤ 64 * ((2 * p : ℕ) : ℝ) * B := by
    intro j _
    exact qg_grid hBDG P F g hgm hg0 hgB (fun i => i * 2 ^ (ell - j - 1))
      (fun a b hab => Nat.mul_le_mul_right _ hab) (zero_mul _) (2 ^ (j + 1)) (2 * p) (by omega)
  -- moment of each depth maximum
  have hX : ∀ j < ell, mom P (2 * p) (innerMax D0 g h ell j) ≤ 2 * (128 * p * M) := by
    intro j hj
    have hc : ∀ c ∈ range (2 ^ j), mom P (2 * p) (innerSum D0 g h ell j c) ≤ 128 * p * M := by
      intro c hc
      have hc' := mem_range.1 hc
      refine mom_le_of_condMom_le P (F.σ (Dyadic.mid ell j c)) (by omega) _ fun ω => ?_
      have hmeas : Meas (F.σ (Dyadic.mid ell j c))
          (fun ω => D0 (Dyadic.θ (fun t => g t ω) ell ⟨j, c⟩)) := by
        intro ω₁ ω₂ e
        simp only [Dyadic.θ, Dyadic.w]
        rw [hgm.1 _ ω₁ ω₂ e, Meas.of_le (hgm.1 _) (lft_le_mid ell j c) ω₁ ω₂ e]
      exact qproj hDoob hBDG P F A' h hh hp hM (mid_lt_rgt hj c).le
        (hch _ ((mid_lt_rgt hj c).trans_le (Dyadic.rgt_le hj hc')))
        _ hmeas (fun ω => (hD0 _).trans (norm_θ_le _ _ _)) ω
    have := mom_sup'_le P (by omega : 2 * p ≠ 0) (range (2 ^ j)) (by simp)
      (fun c => innerSum D0 g h ell j c) (fun c _ ω => innerSum_nonneg D0 g h ell j c ω) hc
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [card_range]
    refine le_trans ?_ hT
    push_cast
    exact Real.rpow_le_rpow (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj.le) (by positivity)
  -- assemble
  have hL : ∀ ω, |∑ t ∈ Icc 1 (2 ^ ell), ⟪h t ω - h (t - 1) ω, D0 (g (t - 1) ω)⟫ ^ 2|
      ≤ |(ell : ℝ) * ∑ j ∈ range ell, gridSq g ell j ω * innerMax D0 g h ell j ω| := by
    intro ω
    rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    exact (hpath ω).trans (le_abs_self _)
  calc _ ≤ mom P p (fun ω => (ell : ℝ) * ∑ j ∈ range ell,
          gridSq g ell j ω * innerMax D0 g h ell j ω) := mom_mono_fun P p hL
    _ = ell * mom P p (fun ω => ∑ j ∈ range ell, gridSq g ell j ω * innerMax D0 g h ell j ω) := by
        rw [mom_const_mul P (by omega), abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ell * ∑ j ∈ range ell, mom P p (fun ω => gridSq g ell j ω * innerMax D0 g h ell j ω) :=
        mul_le_mul_of_nonneg_left (mom_sum_le P hp _ _) (Nat.cast_nonneg _)
    _ ≤ ell * ∑ j ∈ range ell, (64 * ((2 * p : ℕ) : ℝ) * B) * (2 * (128 * p * M)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (Nat.cast_nonneg _)
        have hj := mem_range.1 hj
        refine (mom_mul_le P (by omega) _ _).trans ?_
        exact mul_le_mul (hG j hj) (hX j hj) (mom_nonneg _ _ _) (by positivity)
    _ = ell ^ 2 * (2 ^ 15 * p ^ 2 * M * B) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The square sum `Q_Y = Σ_{t=1}^T (⟪Δg_t, D₀ h_{t-1}⟫² + ⟪Δh_t, D₀ g_{t-1}⟫²)`. -/
def QY (D0 : W →L[ℝ] W) (g h : ℕ → Ω → W) (ell : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Icc 1 (2 ^ ell),
    (⟪g t ω - g (t - 1) ω, D0 (h (t - 1) ω)⟫ ^ 2 + ⟪h t ω - h (t - 1) ω, D0 (g (t - 1) ω)⟫ ^ 2)

/-- The scalar process `Y_t = ⟪g_t, D₀ h_t⟫`. -/
def Yproc (D0 : W →L[ℝ] W) (g h : ℕ → Ω → W) : ℕ → Ω → ℝ := fun t ω => ⟪g t ω, D0 (h t ω)⟫

/-- `P_0 = 2^16 ℓ² p² M B`. -/
def P0 (ell p : ℕ) (M B : ℝ) : ℝ := 2 ^ 16 * ell ^ 2 * p ^ 2 * M * B

/-- **Prop. 5.2, eq. (dyadic), first bound**: `‖Q_Y‖_p ≤ P_0`. -/
theorem prop_dyadic_QY (hDoob : Hyp.Doob) (hBDG : Hyp.BDGvec) (P : FinProb Ω) (F : Filt Ω)
    (A A' : Ω → W) (g h : ℕ → Ω → W)
    (hg : ∀ t, g t = condE P (F.σ t) A) (hh : ∀ t, h t = condE P (F.σ t) A')
    (hg0 : ∀ ω, g 0 ω = 0) (hh0 : ∀ ω, h 0 ω = 0)
    {B : ℝ} (hgB : ∀ t ω, ‖g t ω‖ ^ 2 ≤ 8 * B) (hhB : ∀ t ω, ‖h t ω‖ ^ 2 ≤ 8 * B)
    {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) {ell : ℕ}
    (hT : (2 ^ ell : ℝ) ^ ((2 * p : ℝ)⁻¹) ≤ 2)
    (hcg : ∀ l < 2 ^ ell, CleanTail P F A g (2 * p) M l)
    (hch : ∀ l < 2 ^ ell, CleanTail P F A' h (2 * p) M l)
    (D0 : W →L[ℝ] W) (hD0 : ∀ x, ‖D0 x‖ ≤ ‖x‖) :
    mom P p (QY D0 g h ell) ≤ P0 ell p M B := by
  have h1 := half_bound hDoob hBDG P F g h A' (isMart_of_condE hg) hg0 hgB hh hp hM hT hch D0 hD0
  have h2 := half_bound hDoob hBDG P F h g A (isMart_of_condE hh) hh0 hhB hg hp hM hT hcg D0 hD0
  unfold QY
  simp only [sum_add_distrib]
  refine (mom_add_le P hp _ _).trans ?_
  unfold P0
  linarith

/-- One-step identity under alternation and self-adjointness:
`Y_{t+1} - Y_t = ⟪D₀ h_t, Δg⟫ + ⟪D₀ g_t, Δh⟫`, with one of the two terms zero. -/
theorem Yproc_incr (D0 : W →L[ℝ] W) (hsa : ∀ x y, ⟪D0 x, y⟫ = ⟪x, D0 y⟫)
    (g h : ℕ → Ω → W) (t : ℕ) (ω : Ω) (halt : g (t + 1) ω = g t ω ∨ h (t + 1) ω = h t ω) :
    Yproc D0 g h (t + 1) ω = Yproc D0 g h t ω + ⟪D0 (h t ω), g (t + 1) ω - g t ω⟫
      + ⟪D0 (g t ω), h (t + 1) ω - h t ω⟫ := by
  simp only [Yproc]
  rcases halt with e | e
  · rw [e, sub_self, inner_zero_right, hsa, map_sub, inner_sub_right]; ring
  · rw [e, sub_self, inner_zero_right, inner_sub_right, real_inner_comm (g (t + 1) ω),
      real_inner_comm (g t ω)]
    ring

theorem Yproc_isMart (P : FinProb Ω) (F : Filt Ω) (D0 : W →L[ℝ] W)
    (hsa : ∀ x y, ⟪D0 x, y⟫ = ⟪x, D0 y⟫) (g h : ℕ → Ω → W) (hgm : IsMart P F g)
    (hhm : IsMart P F h) (halt : ∀ t ω, g (t + 1) ω = g t ω ∨ h (t + 1) ω = h t ω) :
    IsMart P F (Yproc D0 g h) := by
  have hY : ∀ t, Meas (F.σ t) (Yproc D0 g h t) := by
    intro t ω₁ ω₂ e
    simp only [Yproc]
    rw [hgm.1 t ω₁ ω₂ e, hhm.1 t ω₁ ω₂ e]
  refine ⟨hY, fun t => ?_⟩
  have hfun : Yproc D0 g h (t + 1) = fun ω => (Yproc D0 g h t ω
      + ⟪D0 (h t ω), g (t + 1) ω - g t ω⟫) + ⟪D0 (g t ω), h (t + 1) ω - h t ω⟫ :=
    funext fun ω => Yproc_incr D0 hsa g h t ω (halt t ω)
  have hDh : Meas (F.σ t) (fun ω => D0 (h t ω)) := (hhm.1 t).comp D0
  have hDg : Meas (F.σ t) (fun ω => D0 (g t ω)) := (hgm.1 t).comp D0
  have e1 : condE P (F.σ t) (fun ω => ⟪D0 (h t ω), g (t + 1) ω - g t ω⟫) = fun _ => 0 := by
    funext ω
    rw [condE_inner_left P hDh, condE_sub, hgm.2 t, condE_of_meas P (hgm.1 t)]
    simp
  have e2 : condE P (F.σ t) (fun ω => ⟪D0 (g t ω), h (t + 1) ω - h t ω⟫) = fun _ => 0 := by
    funext ω
    rw [condE_inner_left P hDg, condE_sub, hhm.2 t, condE_of_meas P (hhm.1 t)]
    simp
  rw [hfun, condE_add, condE_add, e1, e2, condE_of_meas P (hY t)]
  simp

theorem sqFun_Yproc (D0 : W →L[ℝ] W) (hsa : ∀ x y, ⟪D0 x, y⟫ = ⟪x, D0 y⟫)
    (g h : ℕ → Ω → W) (halt : ∀ t ω, g (t + 1) ω = g t ω ∨ h (t + 1) ω = h t ω)
    (ell : ℕ) (ω : Ω) : sqFun (Yproc D0 g h) (2 ^ ell) ω = QY D0 g h ell ω := by
  unfold QY sqFun
  have hI : Icc 1 (2 ^ ell) = Ioc 0 (2 ^ ell) := by ext t; simp; omega
  rw [hI, sum_Ioc_eq_sum_range]
  refine sum_congr (by simp) fun k _ => ?_
  simp only [zero_add, Nat.add_sub_cancel, Real.norm_eq_abs, sq_abs]
  rw [Yproc_incr D0 hsa g h k ω (halt k ω), add_assoc, add_sub_cancel_left]
  rcases halt k ω with e | e
  · rw [e]; simp [real_inner_comm]
  · rw [e]; simp [real_inner_comm]

/-- **Prop. 5.2, eq. (dyadic), second bound**: `‖max_{t ≤ T} |Y_t|²‖_p ≤ 16 p² P_0`. -/
theorem prop_dyadic_Y (hDoob : Hyp.Doob) (hBDG : Hyp.BDGvec) (hBDGs : Hyp.BDGscalar)
    (P : FinProb Ω) (F : Filt Ω) (A A' : Ω → W) (g h : ℕ → Ω → W)
    (hg : ∀ t, g t = condE P (F.σ t) A) (hh : ∀ t, h t = condE P (F.σ t) A')
    (hg0 : ∀ ω, g 0 ω = 0) (hh0 : ∀ ω, h 0 ω = 0)
    {B : ℝ} (hgB : ∀ t ω, ‖g t ω‖ ^ 2 ≤ 8 * B) (hhB : ∀ t ω, ‖h t ω‖ ^ 2 ≤ 8 * B)
    (halt : ∀ t ω, g (t + 1) ω = g t ω ∨ h (t + 1) ω = h t ω)
    {p : ℕ} (hp : 2 ≤ p) {M : ℝ} (hM : 0 ≤ M) {ell : ℕ}
    (hT : (2 ^ ell : ℝ) ^ ((2 * p : ℝ)⁻¹) ≤ 2)
    (hcg : ∀ l < 2 ^ ell, CleanTail P F A g (2 * p) M l)
    (hch : ∀ l < 2 ^ ell, CleanTail P F A' h (2 * p) M l)
    (D0 : W →L[ℝ] W) (hD0 : ∀ x, ‖D0 x‖ ≤ ‖x‖) (hsa : ∀ x y, ⟪D0 x, y⟫ = ⟪x, D0 y⟫) :
    mom P p (fun ω => maxFun (Yproc D0 g h) (2 ^ ell) ω ^ 2) ≤ 16 * p ^ 2 * P0 ell p M B := by
  have hgm := isMart_of_condE hg
  have hhm := isMart_of_condE hh
  have hYm := Yproc_isMart P F D0 hsa g h hgm hhm halt
  have h1 := hBDGs Ω P F (Yproc D0 g h) (2 ^ ell) p hp (hYm.upTo _)
    (fun ω => by simp [Yproc, hg0 ω])
  have hsq : sqFun (Yproc D0 g h) (2 ^ ell) = QY D0 g h ell :=
    funext (sqFun_Yproc D0 hsa g h halt ell)
  rw [hsq] at h1
  have h2 := prop_dyadic_QY hDoob hBDG P F A A' g h hg hh hg0 hh0 hgB hhB (by omega) hM hT
    hcg hch D0 hD0
  refine h1.trans ?_
  have : (0 : ℝ) ≤ 16 * (p : ℝ) ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left h2 this

theorem P0_nonneg (ell p : ℕ) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) : 0 ≤ P0 ell p M B := by
  unfold P0; positivity

theorem QY_nonneg (D0 : W →L[ℝ] W) (g h : ℕ → Ω → W) (ell : ℕ) (ω : Ω) : 0 ≤ QY D0 g h ell ω :=
  sum_nonneg fun _ _ => by positivity

theorem card_rpow_le {ι : Type*} (s : Finset ι) {p : ℕ} {R : ℝ} (hR : (s.card : ℝ) ≤ R)
    (hRp : R ^ ((p : ℝ)⁻¹) ≤ 2) : (s.card : ℝ) ^ ((p : ℝ)⁻¹) ≤ 2 :=
  (Real.rpow_le_rpow (Nat.cast_nonneg _) hR (by positivity)).trans hRp

/-- **Prop. 5.2, eq. (dyadic-max), first bound**: for at most `R` maps `D_i` with
`R^{1/p} ≤ 2`, `‖max_i Q_{Y_i}‖_p ≤ 2 P_0`. -/
theorem prop_dyadic_max_QY (hDoob : Hyp.Doob) (hBDG : Hyp.BDGvec) (P : FinProb Ω) (F : Filt Ω)
    (A A' : Ω → W) (g h : ℕ → Ω → W)
    (hg : ∀ t, g t = condE P (F.σ t) A) (hh : ∀ t, h t = condE P (F.σ t) A')
    (hg0 : ∀ ω, g 0 ω = 0) (hh0 : ∀ ω, h 0 ω = 0)
    {B : ℝ} (hgB : ∀ t ω, ‖g t ω‖ ^ 2 ≤ 8 * B) (hhB : ∀ t ω, ‖h t ω‖ ^ 2 ≤ 8 * B)
    {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) {ell : ℕ}
    (hT : (2 ^ ell : ℝ) ^ ((2 * p : ℝ)⁻¹) ≤ 2)
    (hcg : ∀ l < 2 ^ ell, CleanTail P F A g (2 * p) M l)
    (hch : ∀ l < 2 ^ ell, CleanTail P F A' h (2 * p) M l)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (D : ι → W →L[ℝ] W)
    (hD : ∀ i ∈ s, ∀ x, ‖D i x‖ ≤ ‖x‖) {R : ℝ} (hR : (s.card : ℝ) ≤ R)
    (hRp : R ^ ((p : ℝ)⁻¹) ≤ 2) :
    mom P p (fun ω => s.sup' hs (fun i => QY (D i) g h ell ω)) ≤ 2 * P0 ell p M B := by
  have hB := B_nonneg P hgB
  refine (mom_sup'_le P (by omega) s hs (fun i => QY (D i) g h ell)
    (fun i _ ω => QY_nonneg _ _ _ _ ω) (fun i hi => prop_dyadic_QY hDoob hBDG P F A A' g h hg hh
      hg0 hh0 hgB hhB hp hM hT hcg hch (D i) (hD i hi))).trans ?_
  exact mul_le_mul_of_nonneg_right (card_rpow_le s hR hRp) (P0_nonneg ell p hM hB)

/-- **Prop. 5.2, eq. (dyadic-max), second bound**: `‖max_{i,t} |Y_{i,t}|²‖_p ≤ 32 p² P_0`. -/
theorem prop_dyadic_max_Y (hDoob : Hyp.Doob) (hBDG : Hyp.BDGvec) (hBDGs : Hyp.BDGscalar)
    (P : FinProb Ω) (F : Filt Ω) (A A' : Ω → W) (g h : ℕ → Ω → W)
    (hg : ∀ t, g t = condE P (F.σ t) A) (hh : ∀ t, h t = condE P (F.σ t) A')
    (hg0 : ∀ ω, g 0 ω = 0) (hh0 : ∀ ω, h 0 ω = 0)
    {B : ℝ} (hgB : ∀ t ω, ‖g t ω‖ ^ 2 ≤ 8 * B) (hhB : ∀ t ω, ‖h t ω‖ ^ 2 ≤ 8 * B)
    (halt : ∀ t ω, g (t + 1) ω = g t ω ∨ h (t + 1) ω = h t ω)
    {p : ℕ} (hp : 2 ≤ p) {M : ℝ} (hM : 0 ≤ M) {ell : ℕ}
    (hT : (2 ^ ell : ℝ) ^ ((2 * p : ℝ)⁻¹) ≤ 2)
    (hcg : ∀ l < 2 ^ ell, CleanTail P F A g (2 * p) M l)
    (hch : ∀ l < 2 ^ ell, CleanTail P F A' h (2 * p) M l)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (D : ι → W →L[ℝ] W)
    (hD : ∀ i ∈ s, ∀ x, ‖D i x‖ ≤ ‖x‖) (hsa : ∀ i ∈ s, ∀ x y, ⟪D i x, y⟫ = ⟪x, D i y⟫)
    {R : ℝ} (hR : (s.card : ℝ) ≤ R) (hRp : R ^ ((p : ℝ)⁻¹) ≤ 2) :
    mom P p (fun ω => s.sup' hs (fun i => maxFun (Yproc (D i) g h) (2 ^ ell) ω ^ 2))
      ≤ 32 * p ^ 2 * P0 ell p M B := by
  have hB := B_nonneg P hgB
  refine (mom_sup'_le P (by omega) s hs (fun i ω => maxFun (Yproc (D i) g h) (2 ^ ell) ω ^ 2)
    (fun i _ ω => sq_nonneg _) (fun i hi => prop_dyadic_Y hDoob hBDG hBDGs P F A A' g h hg hh
      hg0 hh0 hgB hhB halt hp hM hT hcg hch (D i) (hD i hi) (hsa i hi))).trans ?_
  have h0 : 0 ≤ 16 * (p : ℝ) ^ 2 * P0 ell p M B := by
    have := P0_nonneg ell p hM hB; positivity
  calc _ ≤ 2 * (16 * (p : ℝ) ^ 2 * P0 ell p M B) :=
        mul_le_mul_of_nonneg_right (card_rpow_le s hR hRp) h0
    _ = _ := by ring

end Dyadic

/-! ## Coordinates: Euclidean vectors, sign-diagonal maps -/

section Coord

open Matrix XorFG.Contraction

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The paper's `D_i`: the diagonal sign map `x ↦ (η i k x_k)_k` on `EuclideanSpace ℝ κ`. -/
def signDiag (η : Matrix ι κ ℝ) (i : ι) : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun k => η i k * x k)
      map_add' := fun x y => by ext k; simp [mul_add]
      map_smul' := fun c x => by ext k; simp; ring }

theorem signDiag_apply (η : Matrix ι κ ℝ) (i : ι) (x : EuclideanSpace ℝ κ) (k : κ) :
    signDiag η i x k = η i k * x k := rfl

theorem inner_signDiag (η : Matrix ι κ ℝ) (i : ι) (x y : EuclideanSpace ℝ κ) :
    ⟪x, signDiag η i y⟫ = ∑ k, x k * η i k * y k := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [signDiag_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
  simp only [RCLike.re_to_real]; ring

theorem signDiag_symm (η : Matrix ι κ ℝ) (i : ι) (x y : EuclideanSpace ℝ κ) :
    ⟪signDiag η i x, y⟫ = ⟪x, signDiag η i y⟫ := by
  rw [real_inner_comm, inner_signDiag, inner_signDiag]
  refine sum_congr rfl fun k _ => by ring

theorem norm_signDiag_le {η : Matrix ι κ ℝ} (hη : IsSignMatrix η) (i : ι)
    (x : EuclideanSpace ℝ κ) : ‖signDiag η i x‖ ≤ ‖x‖ := by
  refine le_of_eq ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [signDiag_apply, mul_pow, hη.sq_eq_one, one_mul]

theorem dot_rowDiag_eq_inner [DecidableEq κ] (η : Matrix ι κ ℝ) (i : ι)
    (x y : EuclideanSpace ℝ κ) : (⇑x ⬝ᵥ (rowDiag η i *ᵥ ⇑y)) = ⟪x, signDiag η i y⟫ := by
  rw [dot_rowDiag, inner_signDiag]

theorem sqNorm_eq_norm_sq (x : EuclideanSpace ℝ κ) : sqNorm (⇑x) = ‖x‖ ^ 2 :=
  (EuclideanSpace.real_norm_sq_eq x).symm

theorem condE_coord (P : FinProb Ω) (π : Ω → ℕ) (f : Ω → EuclideanSpace ℝ ι) (i : ι) (ω : Ω) :
    condE P π f ω i = condE P π (fun ω => f ω i) ω := by
  simp only [condE, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]

end Coord

/-! ## Lemma 6.1: expectation bounds -/

section Contract

open Matrix XorFG.Contraction

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem sum_Icc_eq_sqFun {W : Type} [NormedAddCommGroup W] (X : ℕ → Ω → W) (T : ℕ) (ω : Ω) :
    ∑ t ∈ Icc 1 T, ‖X t ω - X (t - 1) ω‖ ^ 2 = sqFun X T ω := by
  have hI : Icc 1 T = Ioc 0 T := by ext t; simp; omega
  rw [hI, sum_Ioc_eq_sum_range]
  unfold sqFun
  refine sum_congr (by simp) fun k _ => ?_
  simp only [zero_add, Nat.add_sub_cancel]

/-- Tower step of Lemma 6.1 (second bullet): `u_{t,i}² ≤ E[u_{T,i}² | F_t]` against
nonnegative `F_t`-measurable weights. -/
theorem tower_step (P : FinProb Ω) (F : Filt Ω) (u : ℕ → Ω → EuclideanSpace ℝ ι)
    (hum : IsMart P F u) (T : ℕ) (X : ℕ → ι → Ω → ℝ) (hX : ∀ t i, Meas (F.σ t) (X t i))
    (hX0 : ∀ t i ω, 0 ≤ X t i ω) :
    E P (fun ω => ∑ t ∈ Icc 1 T, ∑ i, u t ω i ^ 2 * X t i ω)
      ≤ E P (fun ω => ∑ i, u T ω i ^ 2 * ∑ t ∈ Icc 1 T, X t i ω) := by
  have hstep : ∀ t ∈ Icc 1 T, ∀ i, E P (fun ω => u t ω i ^ 2 * X t i ω)
      ≤ E P (fun ω => u T ω i ^ 2 * X t i ω) := by
    intro t ht i
    have htT : t ≤ T := (mem_Icc.1 ht).2
    have hc : ∀ ω, u t ω i = condE P (F.σ t) (fun ω => u T ω i) ω := by
      intro ω
      rw [← condE_coord, hum.condE_of_le htT]
    have hj : ∀ ω, u t ω i ^ 2 ≤ condE P (F.σ t) (fun ω => u T ω i ^ 2) ω := by
      intro ω
      have := abs_pow_condE_le P (F.σ t) (fun ω => u T ω i) 2 ω
      simpa only [sq_abs, ← hc] using this
    calc E P (fun ω => u t ω i ^ 2 * X t i ω)
        ≤ E P (fun ω => X t i ω * condE P (F.σ t) (fun ω => u T ω i ^ 2) ω) :=
          E_mono P fun ω => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hj ω) (hX0 t i ω)
      _ = E P (fun ω => X t i ω * u T ω i ^ 2) := E_mul_condE P (hX t i) _
      _ = E P (fun ω => u T ω i ^ 2 * X t i ω) := by simp only [mul_comm]
  have e1 := E_sum P (Icc 1 T) (fun t ω => ∑ i, u t ω i ^ 2 * X t i ω)
  have e2 := E_sum P (Icc 1 T) (fun t ω => ∑ i, u T ω i ^ 2 * X t i ω)
  have hfun : (fun ω => ∑ i, u T ω i ^ 2 * ∑ t ∈ Icc 1 T, X t i ω)
      = (fun ω => ∑ t ∈ Icc 1 T, ∑ i, u T ω i ^ 2 * X t i ω) := by
    funext ω; simp only [mul_sum]; exact sum_comm
  rw [hfun, e1, e2]
  refine sum_le_sum fun t ht => ?_
  rw [E_sum, E_sum]
  exact sum_le_sum fun i _ => hstep t ht i

/-- `V_t = C_{1,t} + u_t v_tᵀ`. -/
def Vmat (C1 : ℕ → Ω → Matrix ι κ ℝ) (u : ℕ → Ω → EuclideanSpace ℝ ι)
    (v : ℕ → Ω → EuclideanSpace ℝ κ) (t : ℕ) (ω : Ω) : Matrix ι κ ℝ :=
  C1 t ω + vecMulVec (⇑(u t ω)) (⇑(v t ω))

variable [DecidableEq κ]

/-- **Lemma 6.1, eq. (contract), first bound** (Bob slots):
`E Σ_{t good Bob} ‖E_t b_t‖² ≤ 2^15 p² B P_0`, where `E_t = J_η(ΔV_t)`.
Inputs: (C-energy) for `C_1`, Prop. 5.2 for `(b, v)` (through its own hypotheses), (Qg) for `u`. -/
theorem contract_bob (hDoob : Hyp.Doob) (hBDG : Hyp.BDGvec) (hBDGs : Hyp.BDGscalar)
    (P : FinProb Ω) (F : Filt Ω) [Nonempty ι]
    {η : Matrix ι κ ℝ} (hη : IsSignMatrix η)
    (Ab Av : Ω → EuclideanSpace ℝ κ) (Au : Ω → EuclideanSpace ℝ ι)
    (b v : ℕ → Ω → EuclideanSpace ℝ κ) (u : ℕ → Ω → EuclideanSpace ℝ ι)
    (hb : ∀ t, b t = condE P (F.σ t) Ab) (hv : ∀ t, v t = condE P (F.σ t) Av)
    (hu : ∀ t, u t = condE P (F.σ t) Au)
    (hb0 : ∀ ω, b 0 ω = 0) (hv0 : ∀ ω, v 0 ω = 0) (hu0 : ∀ ω, u 0 ω = 0)
    {B : ℝ} (hbB : ∀ t ω, ‖b t ω‖ ^ 2 ≤ 8 * B) (hvB : ∀ t ω, ‖v t ω‖ ^ 2 ≤ 8 * B)
    (huB : ∀ t ω, ‖u t ω‖ ^ 2 ≤ 8 * B)
    (halt : ∀ t ω, b (t + 1) ω = b t ω ∨ v (t + 1) ω = v t ω)
    {p : ℕ} (hp : 2 ≤ p) {M : ℝ} (hM : 0 ≤ M) {ell : ℕ} (hell : 1 ≤ ell)
    (hT : (2 ^ ell : ℝ) ^ ((2 * p : ℝ)⁻¹) ≤ 2)
    (hcb : ∀ l < 2 ^ ell, CleanTail P F Ab b (2 * p) M l)
    (hcv : ∀ l < 2 ^ ell, CleanTail P F Av v (2 * p) M l)
    {R : ℝ} (hR : (Fintype.card ι : ℝ) ≤ R) (hRp : R ^ ((p : ℝ)⁻¹) ≤ 2)
    (C1 : ℕ → Ω → Matrix ι κ ℝ) (good : ℕ → Ω → Prop) [∀ t ω, Decidable (good t ω)]
    (hBob : ∀ t ω, good t ω → b t ω = b (t - 1) ω)
    (hCenergy : E P (fun ω => ∑ t ∈ Icc 1 (2 ^ ell),
      if good t ω then frobSq (C1 t ω - C1 (t - 1) ω) else 0) ≤ 64 * (8 * M) * B) :
    E P (fun ω => ∑ t ∈ Icc 1 (2 ^ ell), if good t ω then
        sqNorm (J η (Vmat C1 u v t ω - Vmat C1 u v (t - 1) ω) *ᵥ ⇑(b t ω)) else 0)
      ≤ 2 ^ 15 * p ^ 2 * B * P0 ell p M B := by
  have hB := B_nonneg P hbB
  have hbm := isMart_of_condE hb
  have hvm := isMart_of_condE hv
  have hum := isMart_of_condE hu
  set T := 2 ^ ell with hTdef
  set D : ι → EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ := signDiag η
  set X : ℕ → ι → Ω → ℝ := fun t i ω => ⟪v t ω - v (t - 1) ω, D i (b (t - 1) ω)⟫ ^ 2
  set Z : ℕ → ι → Ω → ℝ := fun t i ω => ⟪v (t - 1) ω, D i (b (t - 1) ω)⟫ ^ 2
  set G1 : Ω → ℝ := fun ω => ∑ t ∈ Icc 1 T,
    if good t ω then ‖b (t - 1) ω‖ ^ 2 * frobSq (C1 t ω - C1 (t - 1) ω) else 0
  set S2 : Ω → ℝ := fun ω => ∑ t ∈ Icc 1 T, ∑ i, u t ω i ^ 2 * X t i ω
  set S3 : Ω → ℝ := fun ω => ∑ t ∈ Icc 1 T, ∑ i, (u t ω - u (t - 1) ω) i ^ 2 * Z t i ω
  have hfrob : ∀ F' : Matrix ι κ ℝ, 0 ≤ frobSq F' := fun F' =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  -- pointwise bound
  have hpt : ∀ ω, (∑ t ∈ Icc 1 T, if good t ω then
      sqNorm (J η (Vmat C1 u v t ω - Vmat C1 u v (t - 1) ω) *ᵥ ⇑(b t ω)) else 0)
        ≤ 3 * (G1 ω + S2 ω + S3 ω) := by
    intro ω
    simp only [G1, S2, S3, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun t _ => ?_
    have h2 : 0 ≤ ∑ i, u t ω i ^ 2 * X t i ω := sum_nonneg fun _ _ => by positivity
    have h3 : 0 ≤ ∑ i, (u t ω - u (t - 1) ω) i ^ 2 * Z t i ω :=
      sum_nonneg fun _ _ => by positivity
    split_ifs with hg
    · rw [hBob t ω hg]
      have := contraction_pointwise hη (C1 (t - 1) ω) (C1 t ω) (⇑(u (t - 1) ω)) (⇑(u t ω))
        (⇑(v (t - 1) ω)) (⇑(v t ω)) (⇑(b (t - 1) ω))
      have e1 : ∀ i, (⇑(v t ω) - ⇑(v (t - 1) ω)) ⬝ᵥ (rowDiag η i *ᵥ ⇑(b (t - 1) ω))
          = ⟪v t ω - v (t - 1) ω, D i (b (t - 1) ω)⟫ := fun i =>
        dot_rowDiag_eq_inner η i (v t ω - v (t - 1) ω) (b (t - 1) ω)
      have e2 : ∀ i, (⇑(v (t - 1) ω)) ⬝ᵥ (rowDiag η i *ᵥ ⇑(b (t - 1) ω))
          = ⟪v (t - 1) ω, D i (b (t - 1) ω)⟫ := fun i =>
        dot_rowDiag_eq_inner η i (v (t - 1) ω) (b (t - 1) ω)
      simp only [e1, e2, sqNorm_eq_norm_sq] at this
      exact this
    · nlinarith
  -- expectation of the first piece
  have hE1 : E P G1 ≤ 8 * B * (64 * (8 * M) * B) := by
    calc E P G1 ≤ E P (fun ω => 8 * B * ∑ t ∈ Icc 1 T,
          if good t ω then frobSq (C1 t ω - C1 (t - 1) ω) else 0) := by
          refine E_mono P fun ω => ?_
          simp only [G1, mul_sum]
          refine sum_le_sum fun t _ => ?_
          split_ifs
          · exact mul_le_mul_of_nonneg_right (hbB _ ω) (hfrob _)
          · simp
      _ = 8 * B * E P (fun ω => ∑ t ∈ Icc 1 T,
          if good t ω then frobSq (C1 t ω - C1 (t - 1) ω) else 0) := E_mul_left P _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hCenergy (by positivity)
  -- second piece
  set maxQ : Ω → ℝ := fun ω => (univ : Finset ι).sup' univ_nonempty (fun i => QY (D i) b v ell ω)
  have hQ := prop_dyadic_max_QY hDoob hBDG P F Ab Av b v hb hv hb0 hv0 hbB hvB (by omega) hM hT
    hcb hcv univ univ_nonempty D (fun i _ x => norm_signDiag_le hη i x)
    (by rw [card_univ]; exact hR) hRp
  have hE2 : E P S2 ≤ 8 * B * (2 * P0 ell p M B) := by
    have hXm : ∀ t i, Meas (F.σ t) (X t i) := by
      intro t i ω₁ ω₂ e
      simp only [X]
      rw [hvm.1 t ω₁ ω₂ e, Meas.of_le (hvm.1 (t - 1)) (Nat.sub_le t 1) ω₁ ω₂ e,
        Meas.of_le (hbm.1 (t - 1)) (Nat.sub_le t 1) ω₁ ω₂ e]
    refine (tower_step P F u hum T X hXm (fun _ _ _ => sq_nonneg _)).trans ?_
    calc E P (fun ω => ∑ i, u T ω i ^ 2 * ∑ t ∈ Icc 1 T, X t i ω)
        ≤ E P (fun ω => 8 * B * maxQ ω) := by
          refine E_mono P fun ω => ?_
          have hm0 : 0 ≤ maxQ ω := (QY_nonneg _ _ _ _ ω).trans
            (le_sup'_of_le _ (mem_univ (Classical.arbitrary ι)) le_rfl)
          calc ∑ i, u T ω i ^ 2 * ∑ t ∈ Icc 1 T, X t i ω ≤ ∑ i, u T ω i ^ 2 * maxQ ω := by
                refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                refine le_trans ?_ (le_sup'_of_le (fun i => QY (D i) b v ell ω) (mem_univ i)
                  le_rfl)
                exact sum_le_sum fun t _ => le_add_of_nonneg_left (sq_nonneg _)
            _ = ‖u T ω‖ ^ 2 * maxQ ω := by rw [← sum_mul, EuclideanSpace.real_norm_sq_eq]
            _ ≤ 8 * B * maxQ ω := mul_le_mul_of_nonneg_right (huB T ω) hm0
      _ = 8 * B * E P maxQ := E_mul_left P _ _
      _ ≤ 8 * B * mom P p maxQ := mul_le_mul_of_nonneg_left (E_le_mom P (by omega) _)
          (by positivity)
      _ ≤ 8 * B * (2 * P0 ell p M B) := mul_le_mul_of_nonneg_left hQ (by positivity)
  -- third piece
  set maxY : Ω → ℝ := fun ω => (univ : Finset ι).sup' univ_nonempty
    (fun i => maxFun (Yproc (D i) b v) T ω ^ 2)
  have hY := prop_dyadic_max_Y hDoob hBDG hBDGs P F Ab Av b v hb hv hb0 hv0 hbB hvB halt hp hM hT
    hcb hcv univ univ_nonempty D (fun i _ x => norm_signDiag_le hη i x)
    (fun i _ x y => signDiag_symm η i x y) (by rw [card_univ]; exact hR) hRp
  have hE3 : E P S3 ≤ (64 * 2 * B) * (32 * p ^ 2 * P0 ell p M B) := by
    have hZ : ∀ t ∈ Icc 1 T, ∀ i ω, Z t i ω ≤ maxY ω := by
      intro t ht i ω
      have htT : t - 1 ≤ T := le_trans (Nat.sub_le t 1) (mem_Icc.1 ht).2
      have hZY : Z t i ω = Yproc (D i) b v (t - 1) ω ^ 2 := by
        simp only [Z, Yproc]
        rw [← signDiag_symm, real_inner_comm]
      rw [hZY]
      refine le_trans ?_ (le_sup'_of_le (fun i => maxFun (Yproc (D i) b v) T ω ^ 2) (mem_univ i)
        le_rfl)
      have := norm_le_maxFun (Yproc (D i) b v) htT ω
      rw [Real.norm_eq_abs] at this
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    calc E P S3 ≤ E P (fun ω => sqFun u T ω * maxY ω) := by
          refine E_mono P fun ω => ?_
          rw [← sum_Icc_eq_sqFun, sum_mul]
          refine sum_le_sum fun t ht => ?_
          rw [EuclideanSpace.real_norm_sq_eq, sum_mul]
          refine sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (hZ t ht i ω) (sq_nonneg _)
      _ ≤ mom P 2 (sqFun u T) * mom P p maxY := E_mul_le_mom_two_mom P hp _ _
      _ ≤ (64 * 2 * B) * (32 * p ^ 2 * P0 ell p M B) := by
          refine mul_le_mul ?_ hY (mom_nonneg _ _ _) (by positivity)
          have := qg hBDG P F u hum hu0 huB T 2 le_rfl
          simpa using this
  -- assemble
  have hP0 : 2 ^ 16 * M * B ≤ P0 ell p M B := by
    unfold P0
    have h1 : (1 : ℝ) ≤ (ell : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
      have h1l : (1 : ℝ) ≤ ell := by exact_mod_cast hell
      have h1p : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1l) (one_le_pow₀ h1p)
    have hMB : 0 ≤ 2 ^ 16 * M * B := by positivity
    nlinarith
  have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    nlinarith
  have hX0 : 0 ≤ B * P0 ell p M B := mul_nonneg hB (P0_nonneg ell p hM hB)
  have hk1 : 4096 * (M * B * B) ≤ B * P0 ell p M B / 16 := by nlinarith
  have hk2 : B * P0 ell p M B ≤ (p : ℝ) ^ 2 * (B * P0 ell p M B) := by nlinarith
  calc _ ≤ E P (fun ω => 3 * (G1 ω + S2 ω + S3 ω)) := E_mono P hpt
    _ = 3 * (E P G1 + E P S2 + E P S3) := by
        rw [E_mul_left, E_add, E_add]
    _ ≤ 3 * (8 * B * (64 * (8 * M) * B) + 8 * B * (2 * P0 ell p M B)
          + (64 * 2 * B) * (32 * p ^ 2 * P0 ell p M B)) := by linarith
    _ ≤ 2 ^ 15 * p ^ 2 * B * P0 ell p M B := by nlinarith

omit [DecidableEq κ] in
theorem J_Vmat_transpose (η : Matrix ι κ ℝ) (C1 : ℕ → Ω → Matrix ι κ ℝ)
    (u : ℕ → Ω → EuclideanSpace ℝ ι) (v : ℕ → Ω → EuclideanSpace ℝ κ) (t s : ℕ) (ω : Ω) :
    (J η (Vmat C1 u v t ω - Vmat C1 u v s ω))ᵀ
      = J ηᵀ (Vmat (fun t ω => (C1 t ω)ᵀ) v u t ω - Vmat (fun t ω => (C1 t ω)ᵀ) v u s ω) := by
  simp only [Vmat]
  rw [XorFG.Contraction.J_transpose, transpose_sub, transpose_add, transpose_add,
    transpose_vecMulVec,
    transpose_vecMulVec]

omit [DecidableEq κ] in
theorem frobSq_transpose_sub (F₁ F₂ : Matrix ι κ ℝ) : frobSq (F₁ᵀ - F₂ᵀ) = frobSq (F₁ - F₂) := by
  unfold frobSq; rw [sum_comm]; rfl

omit [DecidableEq κ] in
/-- **Lemma 6.1, eq. (contract), second bound** (Bob slots, transpose orientation):
`E Σ_{t good Bob} ‖E_tᵀ a_t‖² ≤ 2^15 p² B P_0`, with Prop. 5.2 applied to `(a, u)` and the
column sign maps of `η`. Obtained from `contract_bob` applied to the transposed data. -/
theorem contract_bob_transpose [DecidableEq ι] (hDoob : Hyp.Doob) (hBDG : Hyp.BDGvec)
    (hBDGs : Hyp.BDGscalar) (P : FinProb Ω) (F : Filt Ω) [Nonempty κ]
    {η : Matrix ι κ ℝ} (hη : IsSignMatrix η)
    (Aa Au : Ω → EuclideanSpace ℝ ι) (Av : Ω → EuclideanSpace ℝ κ)
    (a u : ℕ → Ω → EuclideanSpace ℝ ι) (v : ℕ → Ω → EuclideanSpace ℝ κ)
    (ha : ∀ t, a t = condE P (F.σ t) Aa) (hu : ∀ t, u t = condE P (F.σ t) Au)
    (hv : ∀ t, v t = condE P (F.σ t) Av)
    (ha0 : ∀ ω, a 0 ω = 0) (hu0 : ∀ ω, u 0 ω = 0) (hv0 : ∀ ω, v 0 ω = 0)
    {B : ℝ} (haB : ∀ t ω, ‖a t ω‖ ^ 2 ≤ 8 * B) (huB : ∀ t ω, ‖u t ω‖ ^ 2 ≤ 8 * B)
    (hvB : ∀ t ω, ‖v t ω‖ ^ 2 ≤ 8 * B)
    (halt : ∀ t ω, a (t + 1) ω = a t ω ∨ u (t + 1) ω = u t ω)
    {p : ℕ} (hp : 2 ≤ p) {M : ℝ} (hM : 0 ≤ M) {ell : ℕ} (hell : 1 ≤ ell)
    (hT : (2 ^ ell : ℝ) ^ ((2 * p : ℝ)⁻¹) ≤ 2)
    (hca : ∀ l < 2 ^ ell, CleanTail P F Aa a (2 * p) M l)
    (hcu : ∀ l < 2 ^ ell, CleanTail P F Au u (2 * p) M l)
    {R : ℝ} (hR : (Fintype.card κ : ℝ) ≤ R) (hRp : R ^ ((p : ℝ)⁻¹) ≤ 2)
    (C1 : ℕ → Ω → Matrix ι κ ℝ) (good : ℕ → Ω → Prop) [∀ t ω, Decidable (good t ω)]
    (hBob : ∀ t ω, good t ω → a t ω = a (t - 1) ω)
    (hCenergy : E P (fun ω => ∑ t ∈ Icc 1 (2 ^ ell),
      if good t ω then frobSq (C1 t ω - C1 (t - 1) ω) else 0) ≤ 64 * (8 * M) * B) :
    E P (fun ω => ∑ t ∈ Icc 1 (2 ^ ell), if good t ω then
        sqNorm ((J η (Vmat C1 u v t ω - Vmat C1 u v (t - 1) ω))ᵀ *ᵥ ⇑(a t ω)) else 0)
      ≤ 2 ^ 15 * p ^ 2 * B * P0 ell p M B := by
  simp only [J_Vmat_transpose]
  refine contract_bob hDoob hBDG hBDGs P F hη.transpose Aa Au Av a u v ha hu hv ha0 hu0 hv0
    haB huB hvB halt hp hM hell hT hca hcu hR hRp (fun t ω => (C1 t ω)ᵀ) good hBob ?_
  simpa only [frobSq_transpose_sub] using hCenergy

end Contract

end XorFG.Interval

#print axioms XorFG.Interval.qproj
#print axioms XorFG.Interval.qg_grid
#print axioms XorFG.Interval.qg
#print axioms XorFG.Interval.half_bound
#print axioms XorFG.Interval.prop_dyadic_QY
#print axioms XorFG.Interval.prop_dyadic_Y
#print axioms XorFG.Interval.prop_dyadic_max_QY
#print axioms XorFG.Interval.prop_dyadic_max_Y
#print axioms XorFG.Interval.tower_step
#print axioms XorFG.Interval.contract_bob
#print axioms XorFG.Interval.contract_bob_transpose
