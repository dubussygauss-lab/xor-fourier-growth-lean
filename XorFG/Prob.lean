import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-!
# Finite probability foundation

Elementary finite probability for the probabilistic layer (Sections 5-6) of Correia,
"Fourier growth of XOR fibers of communication protocols". No measure theory: a probability
space is a finite type with strictly positive weights summing to one, expectations are finite
sums, a sigma-algebra is the partition into level sets of a label map `π : Ω → ℕ`.

## API (namespace `XorFG.Prob`)

Basic objects
* `FinProb Ω` : weights `μ`, `pos : ∀ ω, 0 < μ ω`, `sum_one : ∑ ω, μ ω = 1`; `FinProb.nonempty`.
* `E P f` : expectation `∑ ω, μ ω • f ω` (any real module `V`); `E_real` unfolds the real case.
  Linearity `E_add E_sub E_neg E_smul E_mul_left E_sum E_const E_zero`; order `E_mono E_nonneg
  E_le_const const_le_E abs_E_le`; Jensen `jensen_E` (convex `φ` on a set holding the values).
* `atom π ω`, `mass P π ω` (`mass_pos`), `Meas π f` (constant on atoms), `Refines π π'`
  (`π` finer than `π'`; `Refines.refl/trans`, `Meas.mono`, `meas_const`, `Meas.comp/comp₂`).
* `condE P π f ω` : `(mass)⁻¹ • ∑_{atom} μ • f`, the conditional expectation given `π`.

Conditional expectation
* `condE_meas` (adapted), `condE_of_meas` (`E[f|π] = f` for measurable `f`), `condE_const`.
* Linearity `condE_add condE_sub condE_neg condE_smul condE_sum`; order `condE_mono condE_nonneg
  condE_le_const`; weights `condE_eq_wsum wsum_weights_nonneg wsum_weights_sum`.
* Pull-out `condE_smul_left condE_mul_left condE_inner_left`; `E_condE` (`E[E[f|π]] = E f`),
  `E_smul_condE E_mul_condE E_inner_condE` (defining property for measurable `g`).
* Tower `condE_condE` (`Refines π π'` ⇒ `E[E[f|π]|π'] = E[f|π']`), `condE_condE_of_le`.
* Conditional Jensen `jensen_condE`, `norm_pow_condE_le` (`‖E[f|π]‖^q ≤ E[‖f‖^q|π]`),
  `norm_sq_condE_le`, `abs_pow_condE_le`, `norm_E_pow_le`.

Filtrations and martingales
* `Filt Ω` : `σ : ℕ → Ω → ℕ`, `refines`; `Filt.refines_of_le`, `Meas.of_le`,
  `Filt.sample g hg` (monotone time change).
* `Adapted F X`, `IsMart P F X` (adapted and `E[X(t+1)|F_t] = X t`), `IsMartUpTo P F T X`
  (same on times `≤ T`); `IsMart.upTo`, `IsMartUpTo.freeze` (stopped at `T`, all times).
* `IsMart.condE_of_le` / `IsMartUpTo.condE_of_le` (`E[X t|F_s] = X s`, `s ≤ t`),
  `IsMart.condE_incr`, `IsMart.E_eq`, `IsMart.sample`.
* Inner product space: `IsMart.E_inner_incr` / `IsMartUpTo.E_inner_incr` (orthogonal increments),
  `IsMart.E_norm_sq_sub` / `IsMartUpTo.E_norm_sq_sub` (`E‖X_T-X_0‖² = ∑ E‖ΔX‖²`),
  `IsMart.norm_sq_le_condE` / `IsMartUpTo.norm_sq_le_condE` (`‖X_s‖² ≤ E[‖X_t‖²|F_s]`).

Moments (real `f`, `j : ℕ`)
* `mom P j f = (E|f|^j)^(1/j)`, `condMom P π j f ω = (E[|f|^j|π] ω)^(1/j)`.
* `mom_nonneg condMom_nonneg mom_pow condMom_pow mom_le_iff condMom_le_iff mom_eq_iff mom_one
  mom_le_of_abs_le mom_mono_fun mom_abs mom_zero mom_const_mul`.
* `mom_mono` (`mom j ≤ mom k`, `1 ≤ j ≤ k`), `E_abs_le_mom`, `E_le_mom`.
* Hölder `holder_E` (real conjugates), Cauchy–Schwarz `E_mul_le_mom_two E_abs_mul_le_mom_two
  E_mul_le_mom_two_mom`, `mom_two_abs_pow`, `mom_mul_le` (`mom p (fg) ≤ mom 2p f * mom 2p g`).
* Minkowski `mom_add_le`, `mom_sum_le`.
* Maxima `E_sup'_pow_le`, `mom_sup'_le` (`≤ card^(1/j) * c`), `mom_sup'_le_sup'`.
* `Pr P A` (`Pr_nonneg Pr_le_one Pr_eq_E Pr_mono`), Markov `markov_of_le markov markov_mom`.
* `mom_le_of_condMom_le` (conditional bounds integrate), `abs_condE_le_condMom`.

Square and maximal functions
* `sqFun X T ω = ∑_{t<T} ‖X(t+1) ω - X t ω‖²`, `maxFun X T ω = max_{t≤T} ‖X t ω‖`;
  `sqFun_nonneg norm_le_maxFun maxFun_nonneg maxFun_le`, `IsMart.E_sqFun IsMartUpTo.E_sqFun`.

-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace

namespace XorFG.Prob

/-- A finite probability space: strictly positive weights summing to one. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  μ : Ω → ℝ
  pos : ∀ ω, 0 < μ ω
  sum_one : ∑ ω, μ ω = 1

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

namespace FinProb

theorem nonneg (ω : Ω) : 0 ≤ P.μ ω := (P.pos ω).le

include P in
theorem nonempty : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := P.sum_one
  simp at this

end FinProb

/-! ## Expectation -/

/-- Expectation `E f = ∑ ω, μ ω • f ω` of a vector-valued random variable. -/
def E (f : Ω → V) : V := ∑ ω, P.μ ω • f ω

theorem E_real (f : Ω → ℝ) : E P f = ∑ ω, P.μ ω * f ω := rfl

theorem E_add (f g : Ω → V) : E P (fun ω => f ω + g ω) = E P f + E P g := by
  simp [E, smul_add, sum_add_distrib]

theorem E_sub (f g : Ω → V) : E P (fun ω => f ω - g ω) = E P f - E P g := by
  simp [E, smul_sub, sum_sub_distrib]

theorem E_neg (f : Ω → V) : E P (fun ω => -f ω) = -E P f := by
  simp [E, smul_neg, sum_neg_distrib]

theorem E_smul (c : ℝ) (f : Ω → V) : E P (fun ω => c • f ω) = c • E P f := by
  simp [E, smul_sum, smul_comm (P.μ _) c]

theorem E_mul_left (c : ℝ) (f : Ω → ℝ) : E P (fun ω => c * f ω) = c * E P f :=
  E_smul P c f

theorem E_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → V) :
    E P (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, E P (f i) := by
  simp only [E, smul_sum]
  exact sum_comm

theorem E_const (v : V) : E P (fun _ => v) = v := by
  simp [E, ← sum_smul, P.sum_one]

theorem E_zero : E P (fun _ : Ω => (0 : V)) = 0 := E_const P 0

theorem E_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : E P f ≤ E P g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω)

theorem E_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ E P f := by
  have := E_mono P h
  rwa [E_zero] at this

theorem E_le_const {f : Ω → ℝ} {c : ℝ} (h : ∀ ω, f ω ≤ c) : E P f ≤ c := by
  have := E_mono P (g := fun _ => c) h
  rwa [E_const] at this

theorem const_le_E {f : Ω → ℝ} {c : ℝ} (h : ∀ ω, c ≤ f ω) : c ≤ E P f := by
  have := E_mono P (f := fun _ => c) h
  rwa [E_const] at this

theorem abs_E_le (f : Ω → ℝ) : |E P f| ≤ E P (fun ω => |f ω|) := by
  rw [abs_le]
  constructor
  · rw [neg_le, ← E_neg]; exact E_mono P fun ω => neg_le_abs (f ω)
  · exact E_mono P fun ω => le_abs_self (f ω)

/-- Jensen's inequality for the expectation. -/
theorem jensen_E {s : Set V} {φ : V → ℝ} (hφ : ConvexOn ℝ s φ) {f : Ω → V}
    (hf : ∀ ω, f ω ∈ s) : φ (E P f) ≤ E P (fun ω => φ (f ω)) :=
  hφ.map_sum_le (fun ω _ => P.nonneg ω) P.sum_one (fun ω _ => hf ω)

/-! ## Partitions and conditional expectation -/

/-- The atom of `ω` in the partition given by the label map `π`. -/
def atom (π : Ω → ℕ) (ω : Ω) : Finset Ω := univ.filter (fun ω' => π ω' = π ω)

/-- The probability of the atom of `ω`. -/
def mass (π : Ω → ℕ) (ω : Ω) : ℝ := ∑ ω' ∈ atom π ω, P.μ ω'

/-- `f` is measurable for the partition `π` (constant on atoms). -/
def Meas {β : Type*} (π : Ω → ℕ) (f : Ω → β) : Prop := ∀ ω ω', π ω = π ω' → f ω = f ω'

/-- `π` refines `π'` (the sigma-algebra of `π` contains that of `π'`). -/
def Refines (π π' : Ω → ℕ) : Prop := ∀ ω ω', π ω = π ω' → π' ω = π' ω'

/-- Conditional expectation given the partition `π`, evaluated at `ω`. -/
def condE (π : Ω → ℕ) (f : Ω → V) (ω : Ω) : V :=
  (mass P π ω)⁻¹ • ∑ ω' ∈ atom π ω, P.μ ω' • f ω'

variable {P}

theorem mem_atom {π : Ω → ℕ} {ω ω' : Ω} : ω' ∈ atom π ω ↔ π ω' = π ω := by
  simp [atom]

theorem self_mem_atom (π : Ω → ℕ) (ω : Ω) : ω ∈ atom π ω := mem_atom.2 rfl

theorem atom_congr {π : Ω → ℕ} {ω₁ ω₂ : Ω} (h : π ω₁ = π ω₂) : atom π ω₁ = atom π ω₂ := by
  simp [atom, h]

theorem mass_congr {π : Ω → ℕ} {ω₁ ω₂ : Ω} (h : π ω₁ = π ω₂) : mass P π ω₁ = mass P π ω₂ := by
  simp [mass, atom_congr h]

variable (P)

theorem mass_pos (π : Ω → ℕ) (ω : Ω) : 0 < mass P π ω :=
  sum_pos (fun ω' _ => P.pos ω') ⟨ω, self_mem_atom π ω⟩

theorem Refines.refl (π : Ω → ℕ) : Refines π π := fun _ _ h => h

theorem Refines.trans {π₁ π₂ π₃ : Ω → ℕ} (h₁ : Refines π₁ π₂) (h₂ : Refines π₂ π₃) :
    Refines π₁ π₃ := fun ω ω' h => h₂ ω ω' (h₁ ω ω' h)

theorem Meas.mono {β : Type*} {π π' : Ω → ℕ} {f : Ω → β} (h : Refines π π') (hf : Meas π' f) :
    Meas π f := fun ω ω' hω => hf ω ω' (h ω ω' hω)

theorem meas_const {β : Type*} (π : Ω → ℕ) (b : β) : Meas π (fun _ : Ω => b) :=
  fun _ _ _ => rfl

theorem Meas.comp {β γ : Type*} {π : Ω → ℕ} {f : Ω → β} (hf : Meas π f) (g : β → γ) :
    Meas π (fun ω => g (f ω)) := fun ω ω' h => by
  show g (f ω) = g (f ω')
  rw [hf ω ω' h]

theorem Meas.comp₂ {β γ δ : Type*} {π : Ω → ℕ} {f : Ω → β} {g : Ω → γ} (hf : Meas π f)
    (hg : Meas π g) (u : β → γ → δ) : Meas π (fun ω => u (f ω) (g ω)) :=
  fun ω ω' h => by
  show u (f ω) (g ω) = u (f ω') (g ω')
  rw [hf ω ω' h, hg ω ω' h]

/-- Conditional expectation as a weighted average with weights `μ ω' / mass ω`. -/
theorem condE_eq_wsum (π : Ω → ℕ) (f : Ω → V) (ω : Ω) :
    condE P π f ω = ∑ ω' ∈ atom π ω, ((mass P π ω)⁻¹ * P.μ ω') • f ω' := by
  simp [condE, smul_sum, smul_smul]

theorem wsum_weights_nonneg (π : Ω → ℕ) (ω ω' : Ω) : 0 ≤ (mass P π ω)⁻¹ * P.μ ω' :=
  mul_nonneg (inv_nonneg.2 (mass_pos P π ω).le) (P.nonneg ω')

theorem wsum_weights_sum (π : Ω → ℕ) (ω : Ω) :
    ∑ ω' ∈ atom π ω, (mass P π ω)⁻¹ * P.μ ω' = 1 := by
  rw [← mul_sum]
  exact inv_mul_cancel₀ (mass_pos P π ω).ne'

theorem condE_meas (π : Ω → ℕ) (f : Ω → V) : Meas π (condE P π f) := by
  intro ω ω' h
  simp only [condE, mass, atom_congr h]

theorem condE_of_meas {π : Ω → ℕ} {f : Ω → V} (hf : Meas π f) : condE P π f = f := by
  funext ω
  have : ∑ ω' ∈ atom π ω, P.μ ω' • f ω' = mass P π ω • f ω := by
    rw [mass, sum_smul]
    exact sum_congr rfl fun ω' hω' => by rw [hf ω' ω (mem_atom.1 hω')]
  rw [condE, this, inv_smul_smul₀ (mass_pos P π ω).ne']

theorem condE_const (π : Ω → ℕ) (v : V) : condE P π (fun _ => v) = fun _ => v :=
  condE_of_meas P (meas_const π v)

theorem condE_add (π : Ω → ℕ) (f g : Ω → V) :
    condE P π (fun ω => f ω + g ω) = fun ω => condE P π f ω + condE P π g ω := by
  funext ω; simp [condE, smul_add, sum_add_distrib]

theorem condE_sub (π : Ω → ℕ) (f g : Ω → V) :
    condE P π (fun ω => f ω - g ω) = fun ω => condE P π f ω - condE P π g ω := by
  funext ω; simp [condE, smul_sub, sum_sub_distrib]

theorem condE_neg (π : Ω → ℕ) (f : Ω → V) :
    condE P π (fun ω => -f ω) = fun ω => -condE P π f ω := by
  funext ω; simp [condE, smul_neg, sum_neg_distrib]

theorem condE_smul (π : Ω → ℕ) (c : ℝ) (f : Ω → V) :
    condE P π (fun ω => c • f ω) = fun ω => c • condE P π f ω := by
  funext ω; simp [condE, smul_sum, smul_comm _ c]

theorem condE_sum {ι : Type*} (s : Finset ι) (π : Ω → ℕ) (f : ι → Ω → V) :
    condE P π (fun ω => ∑ i ∈ s, f i ω) = fun ω => ∑ i ∈ s, condE P π (f i) ω := by
  funext ω
  simp only [condE, smul_sum]
  rw [sum_comm]

theorem condE_mono {π : Ω → ℕ} {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) (ω : Ω) :
    condE P π f ω ≤ condE P π g ω := by
  rw [condE_eq_wsum, condE_eq_wsum]
  exact sum_le_sum fun ω' _ =>
    mul_le_mul_of_nonneg_left (h ω') (wsum_weights_nonneg P π ω ω')

theorem condE_nonneg {π : Ω → ℕ} {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) (ω : Ω) :
    0 ≤ condE P π f ω := by
  have := condE_mono P (π := π) h ω
  rwa [condE_const] at this

theorem condE_le_const {π : Ω → ℕ} {f : Ω → ℝ} {c : ℝ} (h : ∀ ω, f ω ≤ c) (ω : Ω) :
    condE P π f ω ≤ c := by
  have := condE_mono P (π := π) (g := fun _ => c) h ω
  rwa [condE_const] at this

/-- Pull-out property: a `π`-measurable scalar factor comes out of `condE`. -/
theorem condE_smul_left {π : Ω → ℕ} {g : Ω → ℝ} (hg : Meas π g) (f : Ω → V) :
    condE P π (fun ω => g ω • f ω) = fun ω => g ω • condE P π f ω := by
  funext ω
  have : ∑ ω' ∈ atom π ω, P.μ ω' • (g ω' • f ω') = g ω • ∑ ω' ∈ atom π ω, P.μ ω' • f ω' := by
    rw [smul_sum]
    exact sum_congr rfl fun ω' hω' => by
      rw [hg ω' ω (mem_atom.1 hω'), smul_comm]
  show (mass P π ω)⁻¹ • ∑ ω' ∈ atom π ω, P.μ ω' • (g ω' • f ω') = _
  rw [this, smul_comm]
  rfl

theorem condE_mul_left {π : Ω → ℕ} {g : Ω → ℝ} (hg : Meas π g) (f : Ω → ℝ) :
    condE P π (fun ω => g ω * f ω) = fun ω => g ω * condE P π f ω :=
  condE_smul_left P hg f

/-- The expectation of the conditional expectation is the expectation. -/
theorem E_condE (π : Ω → ℕ) (f : Ω → V) : E P (condE P π f) = E P f := by
  unfold E condE
  have h1 : ∀ ω, P.μ ω • ((mass P π ω)⁻¹ • ∑ ω' ∈ atom π ω, P.μ ω' • f ω')
      = ∑ ω', if π ω = π ω' then (P.μ ω * (mass P π ω')⁻¹ * P.μ ω') • f ω' else 0 := by
    intro ω
    rw [atom, sum_filter, smul_sum, smul_sum]
    refine sum_congr rfl fun ω' _ => ?_
    by_cases h : π ω' = π ω
    · simp only [h, ite_true]
      rw [smul_smul, smul_smul, mass_congr h]
    · simp only [h, Ne.symm h, ite_false, smul_zero]
  rw [sum_congr rfl fun ω _ => h1 ω, sum_comm]
  refine sum_congr rfl fun ω' _ => ?_
  rw [← sum_filter, ← sum_smul, ← sum_mul, ← sum_mul]
  have : ∑ ω ∈ univ.filter (fun ω => π ω = π ω'), P.μ ω = mass P π ω' := rfl
  rw [this, mul_inv_cancel₀ (mass_pos P π ω').ne', one_mul]

/-- Defining property of `condE`: for `π`-measurable `g`, `E[g • condE f] = E[g • f]`. -/
theorem E_smul_condE {π : Ω → ℕ} {g : Ω → ℝ} (hg : Meas π g) (f : Ω → V) :
    E P (fun ω => g ω • condE P π f ω) = E P (fun ω => g ω • f ω) := by
  rw [← condE_smul_left P hg, E_condE]

theorem E_mul_condE {π : Ω → ℕ} {g : Ω → ℝ} (hg : Meas π g) (f : Ω → ℝ) :
    E P (fun ω => g ω * condE P π f ω) = E P (fun ω => g ω * f ω) :=
  E_smul_condE P hg f

/-- Tower property: conditioning on a finer partition first does not matter. -/
theorem condE_condE {π π' : Ω → ℕ} (h : Refines π π') (f : Ω → V) :
    condE P π' (condE P π f) = condE P π' f := by
  funext ω
  have key : ∀ X : Ω → V, ∑ ω' ∈ atom π' ω, P.μ ω' • X ω'
      = E P (fun ω' => (if π' ω' = π' ω then (1 : ℝ) else 0) • X ω') := by
    intro X
    rw [atom, sum_filter, E]
    refine sum_congr rfl fun ω' _ => ?_
    split_ifs <;> simp
  have hind : Meas π (fun ω' => if π' ω' = π' ω then (1 : ℝ) else 0) := by
    intro a b hab
    simp only [h a b hab]
  show (mass P π' ω)⁻¹ • ∑ ω' ∈ atom π' ω, P.μ ω' • condE P π f ω'
    = (mass P π' ω)⁻¹ • ∑ ω' ∈ atom π' ω, P.μ ω' • f ω'
  rw [key, key, E_smul_condE P hind]


/-! ## Conditional Jensen -/

/-- Conditional Jensen: `φ (E[f | π]) ≤ E[φ ∘ f | π]` for `φ` convex on a set containing the
values of `f`. -/
theorem jensen_condE {s : Set V} {φ : V → ℝ} (hφ : ConvexOn ℝ s φ) {π : Ω → ℕ}
    {f : Ω → V} (hf : ∀ ω, f ω ∈ s) (ω : Ω) :
    φ (condE P π f ω) ≤ condE P π (fun ω => φ (f ω)) ω := by
  rw [condE_eq_wsum, condE_eq_wsum]
  exact hφ.map_sum_le (fun ω' _ => wsum_weights_nonneg P π ω ω') (wsum_weights_sum P π ω)
    (fun ω' _ => hf ω')

section Normed

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Conditional Jensen for powers of the norm: `‖E[f|π]‖^q ≤ E[‖f‖^q | π]`. -/
theorem norm_pow_condE_le (π : Ω → ℕ) (f : Ω → W) (q : ℕ) (ω : Ω) :
    ‖condE P π f ω‖ ^ q ≤ condE P π (fun ω => ‖f ω‖ ^ q) ω := by
  have hc : ConvexOn ℝ Set.univ (fun x : W => ‖x‖ ^ q) :=
    (convexOn_univ_norm).pow (fun _ _ => norm_nonneg _) q
  exact jensen_condE P hc (fun _ => Set.mem_univ _) ω

theorem norm_sq_condE_le (π : Ω → ℕ) (f : Ω → W) (ω : Ω) :
    ‖condE P π f ω‖ ^ 2 ≤ condE P π (fun ω => ‖f ω‖ ^ 2) ω :=
  norm_pow_condE_le P π f 2 ω

/-- Conditional Jensen for `|·|^q`. -/
theorem abs_pow_condE_le (π : Ω → ℕ) (f : Ω → ℝ) (q : ℕ) (ω : Ω) :
    |condE P π f ω| ^ q ≤ condE P π (fun ω => |f ω| ^ q) ω := by
  simpa [Real.norm_eq_abs] using norm_pow_condE_le P π f q ω

theorem norm_E_pow_le (f : Ω → W) (q : ℕ) : ‖E P f‖ ^ q ≤ E P (fun ω => ‖f ω‖ ^ q) := by
  have hc : ConvexOn ℝ Set.univ (fun x : W => ‖x‖ ^ q) :=
    (convexOn_univ_norm).pow (fun _ _ => norm_nonneg _) q
  exact jensen_E P hc (fun _ => Set.mem_univ _)

end Normed

/-! ## Inner products -/

section Inner

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Pull-out for inner products with a `π`-measurable vector. -/
theorem condE_inner_left {π : Ω → ℕ} {g : Ω → W} (hg : Meas π g) (f : Ω → W) (ω : Ω) :
    condE P π (fun ω => ⟪g ω, f ω⟫) ω = ⟪g ω, condE P π f ω⟫ := by
  simp only [condE, inner_smul_right, inner_sum, smul_eq_mul]
  congr 1
  exact sum_congr rfl fun ω' hω' => by rw [hg ω' ω (mem_atom.1 hω')]

theorem E_inner_condE {π : Ω → ℕ} {g : Ω → W} (hg : Meas π g) (f : Ω → W) :
    E P (fun ω => ⟪g ω, condE P π f ω⟫) = E P (fun ω => ⟪g ω, f ω⟫) := by
  rw [← E_condE P π (fun ω => ⟪g ω, f ω⟫)]
  exact congrArg (E P) (funext fun ω => (condE_inner_left P hg f ω).symm)

end Inner

/-! ## Filtrations and martingales -/

/-- A filtration: label maps `σ t` with `σ (t+1)` refining `σ t`. The atom of `ω` at time `t`
is `atom (F.σ t) ω`, and `condE P (F.σ t) f` is `E[f | F_t]`. -/
structure Filt (Ω : Type*) where
  σ : ℕ → Ω → ℕ
  refines : ∀ t ω ω', σ (t + 1) ω = σ (t + 1) ω' → σ t ω = σ t ω'

namespace Filt

variable (F : Filt Ω)

theorem refines_of_le {s t : ℕ} (h : s ≤ t) : Refines (F.σ t) (F.σ s) := by
  induction t, h using Nat.le_induction with
  | base => exact Refines.refl _
  | succ t _ ih => exact Refines.trans (fun ω ω' h => F.refines t ω ω' h) ih

/-- Sampling a filtration along a monotone time change `g`. -/
def sample (g : ℕ → ℕ) (hg : Monotone g) : Filt Ω where
  σ t := F.σ (g t)
  refines t := F.refines_of_le (hg (Nat.le_succ t))

end Filt

variable (F : Filt Ω)

/-- `X` is adapted: `X t` is `F_t`-measurable for every `t`. -/
def Adapted {β : Type*} (X : ℕ → Ω → β) : Prop := ∀ t, Meas (F.σ t) (X t)

/-- `X` is a martingale for `F` under `P` (all times). -/
def IsMart (X : ℕ → Ω → V) : Prop :=
  Adapted F X ∧ ∀ t, condE P (F.σ t) (X (t + 1)) = X t

/-- `X` is a martingale for `F` under `P` on the times `0, …, T`. -/
def IsMartUpTo (T : ℕ) (X : ℕ → Ω → V) : Prop :=
  (∀ t ≤ T, Meas (F.σ t) (X t)) ∧ ∀ t < T, condE P (F.σ t) (X (t + 1)) = X t

variable {P F}

theorem Meas.of_le {β : Type*} {f : Ω → β} {s t : ℕ} (hf : Meas (F.σ s) f) (h : s ≤ t) :
    Meas (F.σ t) f :=
  Meas.mono (F.refines_of_le h) hf

/-- Tower property along a filtration. -/
theorem condE_condE_of_le {s t : ℕ} (h : s ≤ t) (f : Ω → V) :
    condE P (F.σ s) (condE P (F.σ t) f) = condE P (F.σ s) f :=
  condE_condE P (F.refines_of_le h) f

/-- Martingale property over several steps: `E[X t | F_s] = X s` for `s ≤ t`. -/
theorem IsMart.condE_of_le {X : ℕ → Ω → V} (hX : IsMart P F X) {s t : ℕ} (h : s ≤ t) :
    condE P (F.σ s) (X t) = X s := by
  induction t, h using Nat.le_induction with
  | base => exact condE_of_meas P (hX.1 s)
  | succ t hst ih => rw [← condE_condE_of_le hst, hX.2 t, ih]

/-- Martingale increments have zero conditional mean. -/
theorem IsMart.condE_incr {X : ℕ → Ω → V} (hX : IsMart P F X) (t : ℕ) :
    condE P (F.σ t) (fun ω => X (t + 1) ω - X t ω) = 0 := by
  rw [condE_sub, hX.2 t, condE_of_meas P (hX.1 t)]
  funext ω; simp

/-- The expectation of a martingale is constant. -/
theorem IsMart.E_eq {X : ℕ → Ω → V} (hX : IsMart P F X) (t : ℕ) : E P (X t) = E P (X 0) := by
  rw [← hX.condE_of_le (Nat.zero_le t), E_condE]

theorem IsMart.sample {X : ℕ → Ω → V} (hX : IsMart P F X) (g : ℕ → ℕ) (hg : Monotone g) :
    IsMart P (F.sample g hg) (fun t => X (g t)) :=
  ⟨fun t => hX.1 (g t), fun t => hX.condE_of_le (hg (Nat.le_succ t))⟩

/-- Freezing a martingale on `0..T` at time `T` gives a martingale for all times. -/
theorem IsMartUpTo.freeze {T : ℕ} {X : ℕ → Ω → V} (hX : IsMartUpTo P F T X) :
    IsMart P F (fun t => X (min t T)) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · by_cases ht : t ≤ T
    · simp only [min_eq_left ht]; exact hX.1 t ht
    · push Not at ht
      simp only [min_eq_right ht.le]
      exact (hX.1 T le_rfl).of_le ht.le
  · by_cases ht : t < T
    · simp only [min_eq_left ht.le, min_eq_left (Nat.succ_le_of_lt ht)]; exact hX.2 t ht
    · push Not at ht
      simp only [min_eq_right ht, min_eq_right (ht.trans (Nat.le_succ t))]
      exact condE_of_meas P ((hX.1 T le_rfl).of_le ht)

theorem IsMart.upTo {X : ℕ → Ω → V} (hX : IsMart P F X) (T : ℕ) : IsMartUpTo P F T X :=
  ⟨fun t _ => hX.1 t, fun t _ => hX.2 t⟩

theorem IsMartUpTo.condE_of_le {T : ℕ} {X : ℕ → Ω → V} (hX : IsMartUpTo P F T X) {s t : ℕ}
    (h : s ≤ t) (ht : t ≤ T) : condE P (F.σ s) (X t) = X s := by
  have := hX.freeze.condE_of_le h
  simpa only [min_eq_left ht, min_eq_left (h.trans ht)] using this

section InnerMart

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Orthogonality of martingale increments: for `s < t`,
`E ⟪X (s+1) - X s, X (t+1) - X t⟫ = 0`. -/
theorem IsMart.E_inner_incr {X : ℕ → Ω → W} (hX : IsMart P F X) {s t : ℕ} (h : s < t) :
    E P (fun ω => ⟪X (s + 1) ω - X s ω, X (t + 1) ω - X t ω⟫) = 0 := by
  have hm : Meas (F.σ t) (fun ω => X (s + 1) ω - X s ω) :=
    ((hX.1 (s + 1)).of_le h).comp₂ ((hX.1 s).of_le (h.le)) (fun a b => a - b)
  rw [← E_inner_condE P hm, hX.condE_incr t]
  simp [E]

/-- Pythagoras for martingales: `E ‖X T - X 0‖² = ∑_{t<T} E ‖X (t+1) - X t‖²`. -/
theorem IsMart.E_norm_sq_sub {X : ℕ → Ω → W} (hX : IsMart P F X) (T : ℕ) :
    E P (fun ω => ‖X T ω - X 0 ω‖ ^ 2)
      = ∑ t ∈ range T, E P (fun ω => ‖X (t + 1) ω - X t ω‖ ^ 2) := by
  induction T with
  | zero => simp [E]
  | succ T ih =>
    rw [sum_range_succ, ← ih]
    have hsplit : ∀ ω, ‖X (T + 1) ω - X 0 ω‖ ^ 2
        = ‖X T ω - X 0 ω‖ ^ 2 + 2 * ⟪X T ω - X 0 ω, X (T + 1) ω - X T ω⟫
          + ‖X (T + 1) ω - X T ω‖ ^ 2 := by
      intro ω
      rw [← norm_add_sq_real]
      congr 2
      abel
    have hm : Meas (F.σ T) (fun ω => X T ω - X 0 ω) :=
      (hX.1 T).comp₂ ((hX.1 0).of_le (Nat.zero_le T)) (fun a b => a - b)
    have horth : E P (fun ω => ⟪X T ω - X 0 ω, X (T + 1) ω - X T ω⟫) = 0 := by
      rw [← E_inner_condE P hm, hX.condE_incr T]
      simp [E]
    simp only [hsplit]
    rw [E_add, E_add, E_mul_left, horth]
    ring

theorem IsMartUpTo.E_norm_sq_sub {T : ℕ} {X : ℕ → Ω → W} (hX : IsMartUpTo P F T X) :
    E P (fun ω => ‖X T ω - X 0 ω‖ ^ 2)
      = ∑ t ∈ range T, E P (fun ω => ‖X (t + 1) ω - X t ω‖ ^ 2) := by
  have := hX.freeze.E_norm_sq_sub T
  simp only [min_self, Nat.zero_min] at this
  rw [this]
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range.1 ht
  simp only [min_eq_left ht'.le, min_eq_left (Nat.succ_le_of_lt ht')]

theorem IsMartUpTo.E_inner_incr {T : ℕ} {X : ℕ → Ω → W} (hX : IsMartUpTo P F T X) {s t : ℕ}
    (h : s < t) (ht : t < T) :
    E P (fun ω => ⟪X (s + 1) ω - X s ω, X (t + 1) ω - X t ω⟫) = 0 := by
  have := hX.freeze.E_inner_incr h
  have h1 : s + 1 ≤ T := by omega
  simpa only [min_eq_left h1, min_eq_left (h.le.trans ht.le), min_eq_left ht.le,
    min_eq_left (Nat.succ_le_of_lt ht)] using this

/-- `‖X s‖² ≤ E[‖X t‖² | F_s]` for a martingale and `s ≤ t` (conditional Jensen). -/
theorem IsMart.norm_sq_le_condE {X : ℕ → Ω → W} (hX : IsMart P F X) {s t : ℕ} (h : s ≤ t)
    (ω : Ω) : ‖X s ω‖ ^ 2 ≤ condE P (F.σ s) (fun ω => ‖X t ω‖ ^ 2) ω := by
  have := norm_sq_condE_le P (F.σ s) (X t) ω
  rwa [hX.condE_of_le h] at this

theorem IsMartUpTo.norm_sq_le_condE {T : ℕ} {X : ℕ → Ω → W} (hX : IsMartUpTo P F T X)
    {s t : ℕ} (h : s ≤ t) (ht : t ≤ T) (ω : Ω) :
    ‖X s ω‖ ^ 2 ≤ condE P (F.σ s) (fun ω => ‖X t ω‖ ^ 2) ω := by
  have := norm_sq_condE_le P (F.σ s) (X t) ω
  rwa [hX.condE_of_le h ht] at this

end InnerMart


/-! ## Moments -/

variable (P)

/-- The `L_j` moment norm `mom P j f = (E |f|^j)^(1/j)`. -/
def mom (j : ℕ) (f : Ω → ℝ) : ℝ := (E P (fun ω => |f ω| ^ j)) ^ ((j : ℝ)⁻¹)

/-- The conditional `L_j` moment `condMom P π j f ω = (E[|f|^j | π] ω)^(1/j)`. -/
def condMom (π : Ω → ℕ) (j : ℕ) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (condE P π (fun ω => |f ω| ^ j) ω) ^ ((j : ℝ)⁻¹)

theorem E_abs_pow_nonneg (j : ℕ) (f : Ω → ℝ) : 0 ≤ E P (fun ω => |f ω| ^ j) :=
  E_nonneg P fun ω => by positivity

theorem mom_nonneg (j : ℕ) (f : Ω → ℝ) : 0 ≤ mom P j f :=
  Real.rpow_nonneg (E_abs_pow_nonneg P j f) _

theorem condMom_nonneg (π : Ω → ℕ) (j : ℕ) (f : Ω → ℝ) (ω : Ω) : 0 ≤ condMom P π j f ω :=
  Real.rpow_nonneg (condE_nonneg P (fun ω => by positivity) ω) _

theorem mom_pow {j : ℕ} (hj : j ≠ 0) (f : Ω → ℝ) : mom P j f ^ j = E P (fun ω => |f ω| ^ j) :=
  Real.rpow_inv_natCast_pow (E_abs_pow_nonneg P j f) hj

theorem condMom_pow (π : Ω → ℕ) {j : ℕ} (hj : j ≠ 0) (f : Ω → ℝ) (ω : Ω) :
    condMom P π j f ω ^ j = condE P π (fun ω => |f ω| ^ j) ω :=
  Real.rpow_inv_natCast_pow (condE_nonneg P (fun ω => by positivity) ω) hj

theorem mom_le_iff {j : ℕ} (hj : j ≠ 0) (f : Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    mom P j f ≤ c ↔ E P (fun ω => |f ω| ^ j) ≤ c ^ j := by
  rw [← pow_le_pow_iff_left₀ (mom_nonneg P j f) hc hj, mom_pow P hj]

theorem condMom_le_iff (π : Ω → ℕ) {j : ℕ} (hj : j ≠ 0) (f : Ω → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ω : Ω) : condMom P π j f ω ≤ c ↔ condE P π (fun ω => |f ω| ^ j) ω ≤ c ^ j := by
  rw [← pow_le_pow_iff_left₀ (condMom_nonneg P π j f ω) hc hj, condMom_pow P π hj]

theorem mom_eq_iff {j : ℕ} (hj : j ≠ 0) (f : Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    mom P j f = c ↔ E P (fun ω => |f ω| ^ j) = c ^ j := by
  rw [← pow_left_inj₀ (mom_nonneg P j f) hc hj, mom_pow P hj]

theorem mom_one (f : Ω → ℝ) : mom P 1 f = E P (fun ω => |f ω|) := by
  simp [mom]

theorem mom_le_of_abs_le {j : ℕ} (hj : j ≠ 0) {f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ω, |f ω| ≤ c) : mom P j f ≤ c := by
  rw [mom_le_iff P hj f hc]
  exact E_le_const P fun ω => pow_le_pow_left₀ (abs_nonneg _) (h ω) j

theorem mom_mono_fun (j : ℕ) {f g : Ω → ℝ} (h : ∀ ω, |f ω| ≤ |g ω|) : mom P j f ≤ mom P j g :=
  Real.rpow_le_rpow (E_abs_pow_nonneg P j f)
    (E_mono P fun ω => pow_le_pow_left₀ (abs_nonneg _) (h ω) j) (by positivity)

theorem mom_abs (j : ℕ) (f : Ω → ℝ) : mom P j (fun ω => |f ω|) = mom P j f := by
  simp [mom]

theorem mom_zero {j : ℕ} (hj : j ≠ 0) : mom P j (fun _ => 0) = 0 := by
  rw [mom_eq_iff P hj _ le_rfl]
  simp [E, hj]

theorem mom_const_mul {j : ℕ} (hj : j ≠ 0) (c : ℝ) (f : Ω → ℝ) :
    mom P j (fun ω => c * f ω) = |c| * mom P j f := by
  rw [mom_eq_iff P hj _ (mul_nonneg (abs_nonneg c) (mom_nonneg P j f)), mul_pow, mom_pow P hj,
    ← E_mul_left]
  congr 1; funext ω; rw [abs_mul, mul_pow]

/-- Monotonicity of moment norms: `mom j f ≤ mom k f` for `1 ≤ j ≤ k`. -/
theorem mom_mono {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (f : Ω → ℝ) : mom P j f ≤ mom P k f := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le hj hjk)
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  set r : ℝ := (k : ℝ) / j with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hj0]; simpa using hjk'
  have hpow : ∀ ω, (|f ω| ^ j) ^ r = |f ω| ^ k := by
    intro ω
    rw [← Real.rpow_natCast (|f ω|) j, ← Real.rpow_mul (abs_nonneg _), hr,
      show (j : ℝ) * (k / j) = k by field_simp, Real.rpow_natCast]
  have hJ := jensen_E P (convexOn_rpow hr1) (f := fun ω => |f ω| ^ j)
    (fun ω => Set.mem_Ici.2 (by positivity))
  simp only [hpow] at hJ
  have ha := E_abs_pow_nonneg P j f
  unfold mom
  calc (E P fun ω => |f ω| ^ j) ^ ((j : ℝ)⁻¹)
      = ((E P fun ω => |f ω| ^ j) ^ r) ^ ((k : ℝ)⁻¹) := by
        rw [← Real.rpow_mul ha]; congr 1; rw [hr]; field_simp
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hJ (by positivity)

theorem E_abs_le_mom {j : ℕ} (hj : 1 ≤ j) (f : Ω → ℝ) : E P (fun ω => |f ω|) ≤ mom P j f := by
  rw [← mom_one]; exact mom_mono P le_rfl hj f

theorem E_le_mom {j : ℕ} (hj : 1 ≤ j) (f : Ω → ℝ) : E P f ≤ mom P j f :=
  (le_abs_self _).trans ((abs_E_le P f).trans (E_abs_le_mom P hj f))

/-- `|μ^(1/p) x|^p = μ |x|^p`, used to reduce weighted sums to unweighted ones. -/
theorem wpow {p : ℝ} (hp : 0 < p) (ω : Ω) (x : ℝ) :
    |P.μ ω ^ (1 / p) * x| ^ p = P.μ ω * |x| ^ p := by
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (P.nonneg ω) _),
    Real.mul_rpow (Real.rpow_nonneg (P.nonneg ω) _) (abs_nonneg _), ← Real.rpow_mul (P.nonneg ω),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Hölder's inequality for real conjugate exponents. -/
theorem holder_E {p q : ℝ} (hpq : p.HolderConjugate q) (f g : Ω → ℝ) :
    E P (fun ω => f ω * g ω)
      ≤ (E P (fun ω => |f ω| ^ p)) ^ (1 / p) * (E P (fun ω => |g ω| ^ q)) ^ (1 / q) := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have key := Real.inner_le_Lp_mul_Lq univ (fun ω => P.μ ω ^ (1 / p) * f ω)
    (fun ω => P.μ ω ^ (1 / q) * g ω) hpq
  have hsum : 1 / p + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
  have h1 : ∀ ω, (P.μ ω ^ (1 / p) * f ω) * (P.μ ω ^ (1 / q) * g ω) = P.μ ω * (f ω * g ω) := by
    intro ω
    have : P.μ ω ^ (1 / p) * P.μ ω ^ (1 / q) = P.μ ω := by
      rw [← Real.rpow_add (P.pos ω), hsum, Real.rpow_one]
    calc (P.μ ω ^ (1 / p) * f ω) * (P.μ ω ^ (1 / q) * g ω)
        = (P.μ ω ^ (1 / p) * P.μ ω ^ (1 / q)) * (f ω * g ω) := by ring
      _ = _ := by rw [this]
  simp only [h1, wpow P hp, wpow P hq] at key
  exact key

/-- Cauchy–Schwarz: `E[f g] ≤ mom 2 f * mom 2 g`. -/
theorem E_mul_le_mom_two (f g : Ω → ℝ) : E P (fun ω => f ω * g ω) ≤ mom P 2 f * mom P 2 g := by
  have := holder_E P Real.HolderConjugate.two_two f g
  simp only [Real.rpow_two] at this
  unfold mom
  convert this using 2 <;> norm_num

theorem E_abs_mul_le_mom_two (f g : Ω → ℝ) :
    E P (fun ω => |f ω * g ω|) ≤ mom P 2 f * mom P 2 g := by
  have := E_mul_le_mom_two P (fun ω => |f ω|) (fun ω => |g ω|)
  simp only [mom_abs] at this
  simpa [abs_mul] using this

theorem mom_two_abs_pow {p : ℕ} (hp : p ≠ 0) (f : Ω → ℝ) :
    mom P 2 (fun ω => |f ω| ^ p) = mom P (2 * p) f ^ p := by
  rw [mom_eq_iff P two_ne_zero _ (pow_nonneg (mom_nonneg P _ f) p), ← pow_mul, mul_comm p 2,
    mom_pow P (by omega)]
  congr 1; funext ω
  rw [abs_pow, abs_abs, ← pow_mul, mul_comm p 2]

/-- The moment product bound used in the paper: `‖f g‖_p ≤ ‖f‖_{2p} ‖g‖_{2p}`. -/
theorem mom_mul_le {p : ℕ} (hp : p ≠ 0) (f g : Ω → ℝ) :
    mom P p (fun ω => f ω * g ω) ≤ mom P (2 * p) f * mom P (2 * p) g := by
  rw [mom_le_iff P hp _ (mul_nonneg (mom_nonneg P _ f) (mom_nonneg P _ g)), mul_pow,
    ← mom_two_abs_pow P hp, ← mom_two_abs_pow P hp]
  have := E_mul_le_mom_two P (fun ω => |f ω| ^ p) (fun ω => |g ω| ^ p)
  simpa [abs_mul, mul_pow] using this

/-- Cauchy–Schwarz followed by moment monotonicity: `E[f g] ≤ mom 2 f * mom k g` for `k ≥ 2`. -/
theorem E_mul_le_mom_two_mom {k : ℕ} (hk : 2 ≤ k) (f g : Ω → ℝ) :
    E P (fun ω => f ω * g ω) ≤ mom P 2 f * mom P k g :=
  (E_mul_le_mom_two P f g).trans
    (mul_le_mul_of_nonneg_left (mom_mono P (by norm_num) hk g) (mom_nonneg P 2 f))

/-- Minkowski's inequality for `mom j`, `j ≥ 1`. -/
theorem mom_add_le {j : ℕ} (hj : 1 ≤ j) (f g : Ω → ℝ) :
    mom P j (fun ω => f ω + g ω) ≤ mom P j f + mom P j g := by
  have hp : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp0 : (0 : ℝ) < j := by linarith
  have key := Real.Lp_add_le univ (fun ω => P.μ ω ^ (1 / (j : ℝ)) * f ω)
    (fun ω => P.μ ω ^ (1 / (j : ℝ)) * g ω) hp
  have hsum : ∀ ω, P.μ ω ^ (1 / (j : ℝ)) * f ω + P.μ ω ^ (1 / (j : ℝ)) * g ω
      = P.μ ω ^ (1 / (j : ℝ)) * (f ω + g ω) := fun ω => by ring
  simp only [hsum, wpow P hp0, Real.rpow_natCast] at key
  unfold mom
  simp only [E_real]
  simpa [one_div] using key

theorem mom_sum_le {ι : Type*} {j : ℕ} (hj : 1 ≤ j) (s : Finset ι) (f : ι → Ω → ℝ) :
    mom P j (fun ω => ∑ i ∈ s, f i ω) ≤ ∑ i ∈ s, mom P j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mom_zero P (by omega : j ≠ 0)]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (mom_add_le P hj _ _).trans (add_le_add le_rfl ih)

/-! ## Maxima over finite families -/

theorem E_sup'_pow_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω) (j : ℕ) :
    E P (fun ω => (s.sup' hs (fun i => f i ω)) ^ j) ≤ ∑ i ∈ s, E P (fun ω => f i ω ^ j) := by
  rw [← E_sum]
  refine E_mono P fun ω => ?_
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' hs (fun i => f i ω)
  rw [he]
  exact single_le_sum (f := fun i => f i ω ^ j) (fun k hk => pow_nonneg (hf k hk ω) j) hi

/-- Max bound: if each nonnegative `f i` has `mom j (f i) ≤ c`, then the pointwise maximum has
`mom j ≤ (card s)^(1/j) * c`. -/
theorem mom_sup'_le {ι : Type*} {j : ℕ} (hj : j ≠ 0) (s : Finset ι) (hs : s.Nonempty)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω) {c : ℝ} (hc : ∀ i ∈ s, mom P j (f i) ≤ c) :
    mom P j (fun ω => s.sup' hs (fun i => f i ω)) ≤ (s.card : ℝ) ^ ((j : ℝ)⁻¹) * c := by
  obtain ⟨i0, hi0⟩ := hs
  have hc0 : 0 ≤ c := (mom_nonneg P j (f i0)).trans (hc i0 hi0)
  rw [mom_le_iff P hj _ (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc0), mul_pow,
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hj]
  have hM : ∀ ω, 0 ≤ s.sup' ⟨i0, hi0⟩ (fun i => f i ω) :=
    fun ω => (hf i0 hi0 ω).trans (le_sup'_of_le _ hi0 le_rfl)
  simp only [abs_of_nonneg (hM _)]
  refine (E_sup'_pow_le P s ⟨i0, hi0⟩ f hf j).trans ?_
  calc ∑ i ∈ s, E P (fun ω => f i ω ^ j) ≤ ∑ _i ∈ s, c ^ j := by
        refine sum_le_sum fun i hi => ?_
        have := (mom_le_iff P hj (f i) hc0).1 (hc i hi)
        simpa only [abs_of_nonneg (hf i hi _)] using this
    _ = _ := by simp

theorem mom_sup'_le_sup' {ι : Type*} {j : ℕ} (hj : j ≠ 0) (s : Finset ι) (hs : s.Nonempty)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω) :
    mom P j (fun ω => s.sup' hs (fun i => f i ω))
      ≤ (s.card : ℝ) ^ ((j : ℝ)⁻¹) * s.sup' hs (fun i => mom P j (f i)) :=
  mom_sup'_le P hj s hs f hf fun _ hi => le_sup'_of_le _ hi le_rfl

/-! ## Probabilities and Markov's inequality -/

/-- Probability of an event given as a decidable predicate. -/
def Pr (A : Ω → Prop) [DecidablePred A] : ℝ := ∑ ω ∈ univ.filter A, P.μ ω

theorem Pr_nonneg (A : Ω → Prop) [DecidablePred A] : 0 ≤ Pr P A :=
  sum_nonneg fun ω _ => P.nonneg ω

theorem Pr_le_one (A : Ω → Prop) [DecidablePred A] : Pr P A ≤ 1 := by
  rw [← P.sum_one]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => P.nonneg ω

theorem Pr_eq_E (A : Ω → Prop) [DecidablePred A] :
    Pr P A = E P (fun ω => if A ω then (1 : ℝ) else 0) := by
  rw [Pr, sum_filter, E_real]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp

theorem Pr_mono {A B : Ω → Prop} [DecidablePred A] [DecidablePred B] (h : ∀ ω, A ω → B ω) :
    Pr P A ≤ Pr P B :=
  sum_le_sum_of_subset_of_nonneg (fun ω hω => by simp at hω ⊢; exact h ω hω)
    fun ω _ _ => P.nonneg ω

/-- Markov's inequality in the form: if `a ≤ f` on `A` and `f ≥ 0`, then `P(A) ≤ E f / a`. -/
theorem markov_of_le {A : Ω → Prop} [DecidablePred A] {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {a : ℝ}
    (ha : 0 < a) (hA : ∀ ω, A ω → a ≤ f ω) : Pr P A ≤ E P f / a := by
  rw [le_div_iff₀ ha, Pr, sum_mul, E_real]
  calc ∑ ω ∈ univ.filter A, P.μ ω * a ≤ ∑ ω ∈ univ.filter A, P.μ ω * f ω :=
        sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hA ω (mem_filter.1 hω).2) (P.nonneg ω)
    _ ≤ ∑ ω, P.μ ω * f ω := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun ω _ _ => mul_nonneg (P.nonneg ω) (hf ω)

/-- Markov's inequality: `P(f ≥ a) ≤ E f / a` for `f ≥ 0`, `a > 0`. -/
theorem markov {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : 0 < a) :
    Pr P (fun ω => a ≤ f ω) ≤ E P f / a :=
  markov_of_le P hf ha fun _ h => h

/-- Markov for moments: `P(|f| ≥ a) ≤ mom j f ^ j / a ^ j`. -/
theorem markov_mom {j : ℕ} (hj : j ≠ 0) (f : Ω → ℝ) {a : ℝ} (ha : 0 < a) :
    Pr P (fun ω => a ≤ |f ω|) ≤ mom P j f ^ j / a ^ j := by
  rw [mom_pow P hj]
  exact markov_of_le P (fun ω => by positivity) (pow_pos ha j)
    fun ω h => pow_le_pow_left₀ ha.le h j

/-! ## Conditional moments integrate -/

/-- If the conditional `L_j` moment is bounded by `c` everywhere, so is the `L_j` moment. -/
theorem mom_le_of_condMom_le (π : Ω → ℕ) {j : ℕ} (hj : j ≠ 0) (f : Ω → ℝ) {c : ℝ}
    (h : ∀ ω, condMom P π j f ω ≤ c) : mom P j f ≤ c := by
  obtain ⟨ω0⟩ := P.nonempty
  have hc : 0 ≤ c := (condMom_nonneg P π j f ω0).trans (h ω0)
  rw [mom_le_iff P hj f hc, ← E_condE P π]
  exact E_le_const P fun ω => (condMom_le_iff P π hj f hc ω).1 (h ω)

/-- Jensen for conditional moments: `|E[f|π]| ≤ condMom P π j f` for `j ≥ 1`. -/
theorem abs_condE_le_condMom (π : Ω → ℕ) {j : ℕ} (hj : j ≠ 0) (f : Ω → ℝ) (ω : Ω) :
    |condE P π f ω| ≤ condMom P π j f ω := by
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (condMom_nonneg P π j f ω) hj, condMom_pow P π hj]
  exact abs_pow_condE_le P π f j ω

/-! ## Square function and maximal function -/

section SqMax

variable {W : Type*} [NormedAddCommGroup W]

/-- Square function `Q_X(T) = ∑_{t<T} ‖X (t+1) - X t‖²`. -/
def sqFun (X : ℕ → Ω → W) (T : ℕ) (ω : Ω) : ℝ := ∑ t ∈ range T, ‖X (t + 1) ω - X t ω‖ ^ 2

/-- Maximal function `X_*(T) = max_{t ≤ T} ‖X t‖`. -/
def maxFun (X : ℕ → Ω → W) (T : ℕ) (ω : Ω) : ℝ :=
  (range (T + 1)).sup' nonempty_range_add_one (fun t => ‖X t ω‖)

theorem sqFun_nonneg (X : ℕ → Ω → W) (T : ℕ) (ω : Ω) : 0 ≤ sqFun X T ω :=
  sum_nonneg fun _ _ => by positivity

theorem norm_le_maxFun (X : ℕ → Ω → W) {t T : ℕ} (ht : t ≤ T) (ω : Ω) :
    ‖X t ω‖ ≤ maxFun X T ω :=
  le_sup'_of_le _ (mem_range.2 (Nat.lt_succ_of_le ht)) le_rfl

theorem maxFun_nonneg (X : ℕ → Ω → W) (T : ℕ) (ω : Ω) : 0 ≤ maxFun X T ω :=
  (norm_nonneg _).trans (norm_le_maxFun X (Nat.zero_le T) ω)

theorem maxFun_le {X : ℕ → Ω → W} {T : ℕ} {ω : Ω} {c : ℝ} (h : ∀ t ≤ T, ‖X t ω‖ ≤ c) :
    maxFun X T ω ≤ c :=
  sup'_le _ _ fun t ht => h t (Nat.le_of_lt_succ (mem_range.1 ht))

end SqMax

section SqMaxInner

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem IsMart.E_sqFun {X : ℕ → Ω → W} (hX : IsMart P F X) (T : ℕ) :
    E P (sqFun X T) = E P (fun ω => ‖X T ω - X 0 ω‖ ^ 2) := by
  rw [hX.E_norm_sq_sub T, ← E_sum]; rfl

theorem IsMartUpTo.E_sqFun {T : ℕ} {X : ℕ → Ω → W} (hX : IsMartUpTo P F T X) :
    E P (sqFun X T) = E P (fun ω => ‖X T ω - X 0 ω‖ ^ 2) := by
  rw [hX.E_norm_sq_sub, ← E_sum]; rfl

end SqMaxInner

end XorFG.Prob

#print axioms XorFG.Prob.E_condE
#print axioms XorFG.Prob.condE_condE
#print axioms XorFG.Prob.condE_smul_left
#print axioms XorFG.Prob.jensen_condE
#print axioms XorFG.Prob.norm_pow_condE_le
#print axioms XorFG.Prob.abs_pow_condE_le
#print axioms XorFG.Prob.IsMart.condE_of_le
#print axioms XorFG.Prob.IsMartUpTo.freeze
#print axioms XorFG.Prob.IsMart.E_inner_incr
#print axioms XorFG.Prob.IsMart.E_norm_sq_sub
#print axioms XorFG.Prob.IsMartUpTo.E_norm_sq_sub
#print axioms XorFG.Prob.IsMart.norm_sq_le_condE
#print axioms XorFG.Prob.mom_mono
#print axioms XorFG.Prob.holder_E
#print axioms XorFG.Prob.E_mul_le_mom_two
#print axioms XorFG.Prob.mom_mul_le
#print axioms XorFG.Prob.mom_add_le
#print axioms XorFG.Prob.mom_sup'_le
#print axioms XorFG.Prob.markov
#print axioms XorFG.Prob.markov_mom
#print axioms XorFG.Prob.mom_le_of_condMom_le
#print axioms XorFG.Prob.IsMart.E_sqFun
