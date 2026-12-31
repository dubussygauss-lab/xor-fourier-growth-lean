import XorFG.Discharged
import XorFG.Cleanup

/-!
# Final assembly of Theorem 1 at level `k = 2` (Correia, Sections 4 end and 6)

`RefinedRun` bundles the output of the slot refinement algorithm (Section 4) sampled at slot
endpoints `t = 0, …, T = 2^ℓ`, as a list of properties that Sections 2-4 of the paper assert for
the refined tree. From a `RefinedRun` we prove

* eq. (C-energy): `E Σ_{good t} (‖ΔC₀‖² + ‖ΔC₁‖²) ≤ 64 L B` (`c_energy`);
* eq. (raw-energy): `E Σ_t (‖ΔU‖² + ‖ΔV‖²) ≤ 2^21 B²` (`raw_energy`);
* eq. (Z-var): `E[Z_T²] ≤ 2^42 p⁴ ℓ² M² B²` (`z_var`);
* the level-2 constant chain: restricted signed sum `≤ 2^101 d ℓ^9` (`restricted_sum_le`),
  and `4 ·` that `≤ 2^103 d ℓ^9` (`level_two`).

See `NOTES_Assembly.md` for the field list with paper labels.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix
open scoped RealInnerProductSpace Matrix

namespace XorFG.Assembly
open XorFG XorFG.Prob XorFG.Interval XorFG.Contraction XorFG.Potential XorFG.Cleanup
open scoped Matrix.Norms.L2Operator

/-! ## Part 1. Derived processes -/

section Defs

variable {Ω : Type} [Fintype Ω] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The mean martingale `g_t = E[X | F_t]` (the paper's `a, b, u, v`). -/
def mean (P : FinProb Ω) (F : Filt Ω) {W : Type} [AddCommGroup W] [Module ℝ W] (X : Ω → W)
    (t : ℕ) (ω : Ω) : W :=
  condE P (F.σ t) X ω

/-- The raw second-moment matrix `U_t = E[A Dᵀ | F_t]` (the paper's `U, V`). -/
def raw (P : FinProb Ω) (F : Filt Ω) (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → EuclideanSpace ℝ κ)
    (t : ℕ) (ω : Ω) : Matrix ι κ ℝ :=
  condE P (F.σ t) (fun ω => vecMulVec ⇑(X ω) ⇑(Y ω)) ω

/-- The centred cross-covariance `C_t = U_t - a_t b_tᵀ` (the paper's `C₀, C₁`; it equals
`E[(A - a)(D - b)ᵀ | F_t]`, see `cov_eq_condE`). -/
def cov (P : FinProb Ω) (F : Filt Ω) (X : Ω → EuclideanSpace ℝ ι)
    (Y : Ω → EuclideanSpace ℝ κ) (t : ℕ) (ω : Ω) : Matrix ι κ ℝ :=
  raw P F X Y t ω - vecMulVec ⇑(mean P F X t ω) ⇑(mean P F Y t ω)

variable [DecidableEq κ]

/-- The maximizer `G₀` of the clipped potential `Φ(C)` (unique, by
`Potential.matPot_exists_unique_maximizer`). -/
def maximizer (L : ℝ) (C : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  if h : 0 ≤ L then Classical.choose (matPot_exists_unique_maximizer h C) else 0

theorem maximizer_spec {L : ℝ} (hL : 0 ≤ L) (C : Matrix ι κ ℝ) :
    ‖maximizer L C‖ ≤ L ∧ IsPotMaximizer (opBall ι κ L) (toFrob C) (toFrob (maximizer L C)) := by
  unfold maximizer
  split_ifs
  exact ⟨(Classical.choose_spec (matPot_exists_unique_maximizer hL C)).1,
    (Classical.choose_spec (matPot_exists_unique_maximizer hL C)).2.1⟩

/-- The Bregman remainder `𝒟 = Φ(C') - Φ(C) - 2⟪G₀, C' - C⟫`. -/
def breg (L : ℝ) (C C' : Matrix ι κ ℝ) : ℝ :=
  matPot L C' - matPot L C - 2 * frobInner (maximizer L C) (C' - C)

/-- The combined potential of eq. (F-pot). -/
def Fpot (P : FinProb Ω) (F : Filt Ω) (L : ℝ) (XA YA : Ω → EuclideanSpace ℝ ι)
    (XD YD : Ω → EuclideanSpace ℝ κ) (t : ℕ) (ω : Ω) : ℝ :=
  (matPot L (cov P F XA XD t ω) + matPot L (cov P F YA YD t ω)) / L
    + 2 * ‖mean P F XA t ω‖ ^ 2 + 2 * ‖mean P F XD t ω‖ ^ 2
    + 2 * ‖mean P F YA t ω‖ ^ 2 + 2 * ‖mean P F YD t ω‖ ^ 2

/-- The integrand of the right side of eq. (F-drift) over slot `t` (both pairs; the pair that
does not move contributes zero). -/
def driftRHS (P : FinProb Ω) (F : Filt Ω) (L : ℝ) (XA YA : Ω → EuclideanSpace ℝ ι)
    (XD YD : Ω → EuclideanSpace ℝ κ) (t : ℕ) (ω : Ω) : ℝ :=
  ‖mean P F XA t ω - mean P F XA (t - 1) ω‖ ^ 2 + ‖mean P F XD t ω - mean P F XD (t - 1) ω‖ ^ 2
    + ‖mean P F YA t ω - mean P F YA (t - 1) ω‖ ^ 2
    + ‖mean P F YD t ω - mean P F YD (t - 1) ω‖ ^ 2
    + (breg L (cov P F XA XD (t - 1) ω) (cov P F XA XD t ω)
      + breg L (cov P F YA YD (t - 1) ω) (cov P F YA YD t ω)) / L

end Defs

/-! ## Part 2. The refined run -/

open Classical

/-- **Output of the slot refinement algorithm, sampled at slot endpoints** (k = 2).
Index types: `ι` is `I` (rows), `κ` is `{S ⊆ J₀, |S| = 1}` (columns). Parameters (eq. (params)
at `k = 2`): `r = 2ℓ`, `p = 2r`, `q = 32r`, `R = 2^r`, `M = 2^31 r³`, `L = 8M`,
`B = 2^21 d r³`, `T = 2^ℓ`. Every field is a statement of Sections 2-4; see
`NOTES_Assembly.md` for the paper label of each. -/
structure RefinedRun (Ω : Type) [Fintype Ω] (ι κ : Type) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] where
  /-- communication cost `d` and `ℓ = ⌈log₂ 2n⌉` (Sec. 2). -/
  d : ℕ
  ell : ℕ
  one_le_d : 1 ≤ d
  two_le_ell : 2 ≤ ell
  /-- `2d ≤ 2n ≤ 2^ℓ = T` (Sec. 2). -/
  two_d_le_T : 2 * d ≤ 2 ^ ell
  /-- uniform law on inputs, transcript filtration sampled at slot endpoints. -/
  P : FinProb Ω
  F : Filt Ω
  /-- the sign matrix `η` (Sec. 2). -/
  η : Matrix ι κ ℝ
  sign_η : IsSignMatrix η
  /-- dimensions at most `R` (Sec. 2). -/
  card_ι : (Fintype.card ι : ℝ) ≤ Rp (2 * ell)
  card_κ : (Fintype.card κ : ℝ) ≤ Rp (2 * ell)
  /-- `A(x), D(x), A(y), D(y)` (Sec. 2). -/
  XA : Ω → EuclideanSpace ℝ ι
  XD : Ω → EuclideanSpace ℝ κ
  YA : Ω → EuclideanSpace ℝ ι
  YD : Ω → EuclideanSpace ℝ κ
  /-- Euclidean norms at most `R` (Sec. 2). -/
  norm_XA : ∀ ω, ‖XA ω‖ ≤ Rp (2 * ell)
  norm_XD : ∀ ω, ‖XD ω‖ ≤ Rp (2 * ell)
  norm_YA : ∀ ω, ‖YA ω‖ ≤ Rp (2 * ell)
  norm_YD : ∀ ω, ‖YD ω‖ ≤ Rp (2 * ell)
  /-- root means vanish: `a_0 = b_0 = u_0 = v_0 = 0`, `U_0 = V_0 = 0` (Sec. 2, `Z_0 = 0`;
  Sec. 6 "`V_0 = 0`"). -/
  a0 : ∀ ω, mean P F XA 0 ω = 0
  b0 : ∀ ω, mean P F XD 0 ω = 0
  u0 : ∀ ω, mean P F YA 0 ω = 0
  v0 : ∀ ω, mean P F YD 0 ω = 0
  U0 : ∀ ω, raw P F XA XD 0 ω = 0
  V0 : ∀ ω, raw P F YA YD 0 ω = 0
  /-- eq. (Z-mart): `E[K | F_t] = ⟪U_t, J_η(V_t)⟫` with `K = ⟪A Dᵀ, J_η(A(y) D(y)ᵀ)⟫`. -/
  z_mart : ∀ t ω, condE P (F.σ t)
      (fun ω => frobInner (vecMulVec ⇑(XA ω) ⇑(XD ω)) (J η (vecMulVec ⇑(YA ω) ⇑(YD ω)))) ω
    = frobInner (raw P F XA XD t ω) (J η (raw P F YA YD t ω))
  /-- Alternation (Sec. 2 slots, Sec. 5 "only one side changes per slot"): in an Alice slot
  (odd `t`) Bob's `u, v, V` do not move. -/
  alice_slot : ∀ t ω, Odd t → mean P F YA t ω = mean P F YA (t - 1) ω ∧
    mean P F YD t ω = mean P F YD (t - 1) ω ∧ raw P F YA YD t ω = raw P F YA YD (t - 1) ω
  /-- In a Bob slot (even `t`) Alice's `a, b, U` do not move. -/
  bob_slot : ∀ t ω, Even t → mean P F XA t ω = mean P F XA (t - 1) ω ∧
    mean P F XD t ω = mean P F XD (t - 1) ω ∧ raw P F XA XD t ω = raw P F XA XD (t - 1) ω
  /-- `good t`: no stop has occurred through endpoint `t` (Sec. 4, after Lemma 4.1). -/
  good : ℕ → Ω → Prop
  good_meas : ∀ t, Meas (F.σ t) (good t)
  good_mono : ∀ t ω, good (t + 1) ω → good t ω
  /-- after a stop the atom is never refined again ("immediately stop all further
  refinement", Sec. 4). -/
  stop_frozen : ∀ t ω, ¬ good t ω → atom (F.σ (t + 1)) ω = atom (F.σ t) ω
  /-- at good endpoints both `C₀, C₁` lie in the unclipped ball (Sec. 4, `‖C₀'‖_op ≤ 2M < L`). -/
  ball0 : ∀ t ω, good t ω → ‖cov P F XA XD t ω‖ ≤ LP (2 * ell)
  ball1 : ∀ t ω, good t ω → ‖cov P F YA YD t ω‖ ≤ LP (2 * ell)
  /-- eq. (slice) and eq. (proj) at every node (`J ≤ 4B` everywhere, Lemma 4.1). -/
  a_sq : ∀ t ω, ‖mean P F XA t ω‖ ^ 2 ≤ 8 * BP d (2 * ell)
  b_sq : ∀ t ω, ‖mean P F XD t ω‖ ^ 2 ≤ BP d (2 * ell)
  u_sq : ∀ t ω, ‖mean P F YA t ω‖ ^ 2 ≤ 8 * BP d (2 * ell)
  v_sq : ∀ t ω, ‖mean P F YD t ω‖ ^ 2 ≤ BP d (2 * ell)
  /-- eq. (phi-bound) at every node. -/
  phi0 : ∀ t ω, matPot (LP (2 * ell)) (cov P F XA XD t ω) ≤ 14 * LP (2 * ell) * BP d (2 * ell)
  phi1 : ∀ t ω, matPot (LP (2 * ell)) (cov P F YA YD t ω) ≤ 14 * LP (2 * ell) * BP d (2 * ell)
  /-- eq. (F-drift), applied to the subtree of slot `t`. -/
  drift : ∀ t, 1 ≤ t → ∀ ω,
    condE P (F.σ (t - 1)) (driftRHS P F (LP (2 * ell)) XA YA XD YD t) ω
      ≤ condE P (F.σ (t - 1))
          (fun ω => Fpot P F (LP (2 * ell)) XA YA XD YD t ω
            - Fpot P F (LP (2 * ell)) XA YA XD YD (t - 1) ω) ω
  /-- eq. (stop-prob). -/
  stop_prob : Pr P (fun ω => ¬ good (2 ^ ell) ω) ≤ ((2 : ℝ) ^ qP (2 * ell))⁻¹
  /-- eq. (clean-tail) at `j = 2p` in the form used by Lemma 5.1 (stopped: frozen; else clean). -/
  tail_a : ∀ l < 2 ^ ell, CleanTail P F XA (mean P F XA) (2 * pP (2 * ell)) (MP (2 * ell)) l
  tail_b : ∀ l < 2 ^ ell, CleanTail P F XD (mean P F XD) (2 * pP (2 * ell)) (MP (2 * ell)) l
  tail_u : ∀ l < 2 ^ ell, CleanTail P F YA (mean P F YA) (2 * pP (2 * ell)) (MP (2 * ell)) l
  tail_v : ∀ l < 2 ^ ell, CleanTail P F YD (mean P F YD) (2 * pP (2 * ell)) (MP (2 * ell)) l
  /-- eq. (clean-tail) at `j = 1` at good endpoints, unit directions in the `A`-block and the
  `D`-block of each side. -/
  tail1_XA : ∀ t ω, good t ω → ∀ θ : EuclideanSpace ℝ ι, ‖θ‖ = 1 →
    condE P (F.σ t) (fun ω' => ⟪θ, XA ω' - mean P F XA t ω'⟫ ^ 2) ω ≤ 2 * MP (2 * ell)
  tail1_XD : ∀ t ω, good t ω → ∀ θ : EuclideanSpace ℝ κ, ‖θ‖ = 1 →
    condE P (F.σ t) (fun ω' => ⟪θ, XD ω' - mean P F XD t ω'⟫ ^ 2) ω ≤ 2 * MP (2 * ell)
  tail1_YA : ∀ t ω, good t ω → ∀ θ : EuclideanSpace ℝ ι, ‖θ‖ = 1 →
    condE P (F.σ t) (fun ω' => ⟪θ, YA ω' - mean P F YA t ω'⟫ ^ 2) ω ≤ 2 * MP (2 * ell)
  tail1_YD : ∀ t ω, good t ω → ∀ θ : EuclideanSpace ℝ κ, ‖θ‖ = 1 →
    condE P (F.σ t) (fun ω' => ⟪θ, YD ω' - mean P F YD t ω'⟫ ^ 2) ω ≤ 2 * MP (2 * ell)
  /-- eq. (clean-var) at good endpoints (Definition 4.1), conditional on the atom. -/
  var_X : ∀ t ω, good t ω → ∀ G : Matrix ι κ ℝ, frobSq G = 1 →
    condE P (F.σ t) (fun ω' => (frobInner G (vecMulVec (⇑(XA ω') - ⇑(mean P F XA t ω'))
        (⇑(XD ω') - ⇑(mean P F XD t ω'))) - frobInner G (cov P F XA XD t ω')) ^ 2) ω
      ≤ 16 * LP (2 * ell) ^ 2
  var_Y : ∀ t ω, good t ω → ∀ G : Matrix ι κ ℝ, frobSq G = 1 →
    condE P (F.σ t) (fun ω' => (frobInner G (vecMulVec (⇑(YA ω') - ⇑(mean P F YA t ω'))
        (⇑(YD ω') - ⇑(mean P F YD t ω'))) - frobInner G (cov P F YA YD t ω')) ^ 2) ω
      ≤ 16 * LP (2 * ell) ^ 2
  /-- Proof of Theorem 1, old-projection report: at an active Alice slot `t ≥ 3` there is an
  `F_{t-1}`-measurable `p̂` with `E[I_t (P_old - p̂)²] ≤ 2R⁻²`,
  `P_old = ⟪A Dᵀ, J_η(V_{t-3})⟫`, `I_t = [good (t-1)]`. -/
  report_A : ∀ t, 3 ≤ t → t ≤ 2 ^ ell → Odd t → ∃ ph : Ω → ℝ, Meas (F.σ (t - 1)) ph ∧
    E P (fun ω => (if good (t - 1) ω then (1 : ℝ) else 0) *
      (frobInner (vecMulVec ⇑(XA ω) ⇑(XD ω)) (J η (raw P F YA YD (t - 3) ω)) - ph ω) ^ 2)
      ≤ 2 / Rp (2 * ell) ^ 2
  /-- the same for Bob, `P_old = ⟪U_{t-3}, J_η(A(y) D(y)ᵀ)⟫`. -/
  report_B : ∀ t, 3 ≤ t → t ≤ 2 ^ ell → Even t → ∃ ph : Ω → ℝ, Meas (F.σ (t - 1)) ph ∧
    E P (fun ω => (if good (t - 1) ω then (1 : ℝ) else 0) *
      (frobInner (raw P F XA XD (t - 3) ω) (J η (vecMulVec ⇑(YA ω) ⇑(YD ω))) - ph ω) ^ 2)
      ≤ 2 / Rp (2 * ell) ^ 2
  /-- protocol output `C` and refined output `C'` (Lemma 4.1, proof of eq. (output-err)). -/
  Cout : Ω → ℝ
  Cref : Ω → ℝ
  Cout_le : ∀ ω, |Cout ω| ≤ 1
  Cref_le : ∀ ω, |Cref ω| ≤ 1
  Cref_meas : Meas (F.σ (2 ^ ell)) Cref
  /-- misreport event of the merging rule, probability `≤ 2dε`, `ε = R^8 √δ`. -/
  mis : Ω → Prop
  mis_prob : Pr P mis ≤ 2 * d * (Rp (2 * ell) ^ 8 * sδP (2 * ell))
  /-- `C' = C` unless a stop or a misreport occurs. -/
  diff : ∀ ω, Cout ω ≠ Cref ω → ¬ good (2 ^ ell) ω ∨ mis ω

/-! ## Part 3. General lemmas -/

section General

variable {Ω : Type} [Fintype Ω] (P : FinProb Ω)

theorem condE_map {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (T : V →ₗ[ℝ] W) (π : Ω → ℕ) (f : Ω → V) (ω : Ω) :
    condE P π (fun ω => T (f ω)) ω = T (condE P π f ω) := by
  unfold condE
  rw [map_smul, map_sum]
  simp [map_smul]

theorem condE_congr_atom {V : Type} [AddCommGroup V] [Module ℝ V] {π : Ω → ℕ} {f g : Ω → V}
    {ω : Ω} (h : ∀ ω' ∈ atom π ω, f ω' = g ω') : condE P π f ω = condE P π g ω := by
  unfold condE
  congr 1
  exact sum_congr rfl fun ω' hω' => by rw [h ω' hω']

theorem condE_eq_of_atom_eq {V : Type} [AddCommGroup V] [Module ℝ V] {π π' : Ω → ℕ} {ω : Ω}
    (h : atom π' ω = atom π ω) (f : Ω → V) : condE P π' f ω = condE P π f ω := by
  unfold condE mass
  rw [h]

theorem sum_Icc_one {M : Type*} [AddCommMonoid M] (T : ℕ) (g : ℕ → M) :
    ∑ t ∈ Icc 1 T, g t = ∑ i ∈ range T, g (i + 1) := by
  induction T with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

theorem sum_Icc_sub (T : ℕ) (f : ℕ → ℝ) : ∑ t ∈ Icc 1 T, (f t - f (t - 1)) = f T - f 0 := by
  rw [sum_Icc_one]
  simp only [Nat.add_sub_cancel]
  exact sum_range_sub f T

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem frobInner_comm (A B : Matrix ι κ ℝ) : frobInner A B = frobInner B A := by
  unfold frobInner
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

theorem frobInner_J (η A B : Matrix ι κ ℝ) : frobInner A (J η B) = frobInner (J η A) B := by
  unfold frobInner
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [J_apply, J_apply]; ring

theorem toFrob_condE (π : Ω → ℕ) (f : Ω → Matrix ι κ ℝ) (ω : Ω) :
    toFrob (condE P π f ω) = condE P π (fun ω => toFrob (f ω)) ω :=
  (condE_map P toFrobₗ π f ω).symm

/-- Pull-out for the Frobenius pairing with a `π`-measurable matrix. -/
theorem condE_frobInner {π : Ω → ℕ} {G : Ω → Matrix ι κ ℝ} (hG : Meas π G)
    (f : Ω → Matrix ι κ ℝ) (ω : Ω) :
    condE P π (fun ω => frobInner (G ω) (f ω)) ω = frobInner (G ω) (condE P π f ω) := by
  simp only [← inner_toFrob]
  rw [condE_inner_left P (hG.comp toFrob), toFrob_condE]

theorem frobSq_eq_norm_sq (A : Matrix ι κ ℝ) : frobSq A = ‖toFrob A‖ ^ 2 := by
  rw [norm_toFrob_sq]; rfl

theorem frobSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobSq A := by
  rw [frobSq_eq_norm_sq]; positivity

theorem frobSq_vecMulVec (x : ι → ℝ) (y : κ → ℝ) :
    frobSq (vecMulVec x y) = sqNorm x * sqNorm y := by
  unfold frobSq sqNorm
  rw [sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [vecMulVec_apply]; ring

theorem frobSq_add_le (A B : Matrix ι κ ℝ) : frobSq (A + B) ≤ 2 * frobSq A + 2 * frobSq B := by
  unfold frobSq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply]
  nlinarith [sq_nonneg (A i j - B i j)]

theorem abs_frobInner_le (A B : Matrix ι κ ℝ) : frobInner A B ^ 2 ≤ frobSq A * frobSq B := by
  rw [frobSq_eq_norm_sq, frobSq_eq_norm_sq, ← inner_toFrob, ← mul_pow]
  have := abs_real_inner_le_norm (toFrob A) (toFrob B)
  have h0 := abs_nonneg ⟪toFrob A, toFrob B⟫
  calc ⟪toFrob A, toFrob B⟫ ^ 2 = |⟪toFrob A, toFrob B⟫| ^ 2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ h0 this 2

theorem sqNorm_eq (x : EuclideanSpace ℝ ι) : sqNorm (⇑x) = ‖x‖ ^ 2 :=
  (EuclideanSpace.real_norm_sq_eq x).symm

/-- `E[w (E[X|F_t] - E[X|F_{t-1}])²] ≤ E[w (X - E[X|F_{t-1}])²]` for `w ≥ 0`
`F_{t-1}`-measurable (conditional Jensen and the tower property). -/
theorem E_incr_sq_le {π π' : Ω → ℕ} (hr : Refines π' π) {w : Ω → ℝ} (hw : Meas π w)
    (hw0 : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) :
    E P (fun ω => w ω * (condE P π' X ω - condE P π X ω) ^ 2)
      ≤ E P (fun ω => w ω * (X ω - condE P π X ω) ^ 2) := by
  have hm : Meas π' (condE P π X) := Meas.mono hr (condE_meas P π X)
  have h1 : ∀ ω, condE P π' X ω - condE P π X ω
      = condE P π' (fun ω => X ω - condE P π X ω) ω := by
    intro ω
    rw [condE_sub, condE_of_meas P hm]
  have h2 : ∀ ω, (condE P π' X ω - condE P π X ω) ^ 2
      ≤ condE P π' (fun ω => (X ω - condE P π X ω) ^ 2) ω := by
    intro ω
    rw [h1]
    have := abs_pow_condE_le P π' (fun ω => X ω - condE P π X ω) 2 ω
    simpa only [sq_abs] using this
  calc E P (fun ω => w ω * (condE P π' X ω - condE P π X ω) ^ 2)
      ≤ E P (fun ω => w ω * condE P π' (fun ω => (X ω - condE P π X ω) ^ 2) ω) :=
        E_mono P fun ω => mul_le_mul_of_nonneg_left (h2 ω) (hw0 ω)
    _ = _ := E_mul_condE P (Meas.mono hr hw) _

/-- Variance minimality: `E[w (X - E[X|π])²] ≤ E[w (X - c)²]` for `π`-measurable `w ≥ 0`
and `c`. -/
theorem E_var_le {π : Ω → ℕ} {w c : Ω → ℝ} (hw : Meas π w) (hw0 : ∀ ω, 0 ≤ w ω)
    (hc : Meas π c) (X : Ω → ℝ) :
    E P (fun ω => w ω * (X ω - condE P π X ω) ^ 2) ≤ E P (fun ω => w ω * (X ω - c ω) ^ 2) := by
  set m := condE P π X
  have hm : Meas π m := condE_meas P π X
  have hcross : E P (fun ω => (2 * w ω * (m ω - c ω)) * (X ω - m ω)) = 0 := by
    have hg : Meas π (fun ω => 2 * w ω * (m ω - c ω)) :=
      fun ω ω' h => by
        show 2 * w ω * (m ω - c ω) = 2 * w ω' * (m ω' - c ω')
        rw [hw ω ω' h, hm ω ω' h, hc ω ω' h]
    rw [← E_mul_condE P hg, condE_sub, condE_of_meas P hm]
    simp [m, E]
  have hpt : ∀ ω, w ω * (X ω - c ω) ^ 2 = w ω * (X ω - m ω) ^ 2
      + (2 * w ω * (m ω - c ω)) * (X ω - m ω) + w ω * (m ω - c ω) ^ 2 := by
    intro ω; ring
  simp only [hpt]
  rw [E_add, E_add, hcross]
  have : 0 ≤ E P (fun ω => w ω * (m ω - c ω) ^ 2) :=
    E_nonneg P fun ω => mul_nonneg (hw0 ω) (sq_nonneg _)
  linarith

theorem condE_mat_apply {ι κ : Type} [Fintype ι] [Fintype κ] (π : Ω → ℕ)
    (f : Ω → Matrix ι κ ℝ) (ω : Ω) (i : ι) (j : κ) :
    condE P π f ω i j = condE P π (fun ω => f ω i j) ω := by
  simp only [condE, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- `C_t = U_t - a_t b_tᵀ` is the conditional cross-covariance `E[(A - a)(D - b)ᵀ | F_t]`
(Section 2, definition of `C₀`). -/
theorem cov_eq_condE {ι κ : Type} [Fintype ι] [Fintype κ] (F : Filt Ω)
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → EuclideanSpace ℝ κ) (t : ℕ) (ω : Ω) :
    cov P F X Y t ω = condE P (F.σ t) (fun ω' => vecMulVec (⇑(X ω') - ⇑(mean P F X t ω'))
      (⇑(Y ω') - ⇑(mean P F Y t ω'))) ω := by
  ext i j
  rw [condE_mat_apply]
  simp only [cov, raw, mean, Matrix.sub_apply, vecMulVec_apply, Pi.sub_apply, condE_mat_apply,
    condE_coord]
  rw [condE_cov]

end General

/-! ## Part 4. Notation for a run, basic facts -/

namespace RefinedRun

variable {Ω : Type} [Fintype Ω] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] (S : RefinedRun Ω ι κ)

abbrev r : ℕ := 2 * S.ell
abbrev T : ℕ := 2 ^ S.ell
abbrev p : ℕ := pP S.r
abbrev M : ℝ := MP S.r
abbrev L : ℝ := LP S.r
abbrev B : ℝ := BP S.d S.r
abbrev R : ℝ := Rp S.r
abbrev q : ℕ := qP S.r
abbrev a : ℕ → Ω → EuclideanSpace ℝ ι := mean S.P S.F S.XA
abbrev b : ℕ → Ω → EuclideanSpace ℝ κ := mean S.P S.F S.XD
abbrev u : ℕ → Ω → EuclideanSpace ℝ ι := mean S.P S.F S.YA
abbrev v : ℕ → Ω → EuclideanSpace ℝ κ := mean S.P S.F S.YD
abbrev U : ℕ → Ω → Matrix ι κ ℝ := raw S.P S.F S.XA S.XD
abbrev V : ℕ → Ω → Matrix ι κ ℝ := raw S.P S.F S.YA S.YD
abbrev C0 : ℕ → Ω → Matrix ι κ ℝ := cov S.P S.F S.XA S.XD
abbrev C1 : ℕ → Ω → Matrix ι κ ℝ := cov S.P S.F S.YA S.YD
/-- `K(x, y) = ⟪A Dᵀ, J_η(A(y) D(y)ᵀ)⟫`. -/
abbrev K : Ω → ℝ := fun ω =>
  frobInner (vecMulVec ⇑(S.XA ω) ⇑(S.XD ω)) (J S.η (vecMulVec ⇑(S.YA ω) ⇑(S.YD ω)))
/-- `Z_t = E[K | F_t]`. -/
abbrev Z : ℕ → Ω → ℝ := fun t => condE S.P (S.F.σ t) S.K
/-- The indicator of `good t`. -/
abbrev I (t : ℕ) (ω : Ω) : ℝ := if S.good t ω then 1 else 0

theorem one_le_r : 1 ≤ S.r := by have := S.two_le_ell; simp only [r]; omega

theorem L_pos : 0 < S.L := by
  have := natCast_ge S.r S.one_le_r
  simp only [L, LP, MP]; positivity

theorem B_pos : 0 < S.B := by
  have := natCast_ge S.r S.one_le_r
  have := natCast_ge S.d S.one_le_d
  simp only [B, BP]; positivity

theorem M_pos : 0 < S.M := by
  have := natCast_ge S.r S.one_le_r
  simp only [M, MP]; positivity

theorem L_eq : S.L = 8 * S.M := rfl

theorem I_nonneg (t : ℕ) (ω : Ω) : 0 ≤ S.I t ω := by unfold I; split_ifs <;> norm_num

theorem I_meas (t : ℕ) : Meas (S.F.σ t) (S.I t) := fun ω ω' h => by
  have := S.good_meas t ω ω' h
  simp only [I, this]

theorem mean_isMart {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (X : Ω → W) :
    IsMart S.P S.F (mean S.P S.F X) :=
  isMart_of_condE (fun _ => rfl)

theorem good_le {s t : ℕ} (h : s ≤ t) (ω : Ω) (hg : S.good t ω) : S.good s ω := by
  induction t, h using Nat.le_induction with
  | base => exact hg
  | succ t _ ih => exact ih (S.good_mono t ω hg)

theorem good_pred {t : ℕ} (ω : Ω) (hg : S.good t ω) : S.good (t - 1) ω :=
  S.good_le (Nat.sub_le t 1) ω hg

/-- The protocol is frozen after a stop: `Z_{t+1} = Z_t` off `good t`. -/
theorem condE_frozen {V : Type} [AddCommGroup V] [Module ℝ V] {t : ℕ} {ω : Ω}
    (hg : ¬ S.good t ω) (f : Ω → V) :
    condE S.P (S.F.σ (t + 1)) f ω = condE S.P (S.F.σ t) f ω :=
  condE_eq_of_atom_eq S.P (S.stop_frozen t ω hg) f

theorem matPot_zero (L : ℝ) (hL : 0 ≤ L) : matPot L (0 : Matrix ι κ ℝ) = 0 := by
  rw [matPot_of_opNorm_le (by simpa using hL)]
  simp

theorem C0_zero (ω : Ω) : S.C0 0 ω = 0 := by
  simp only [C0, cov]
  rw [S.U0 ω, S.a0 ω, S.b0 ω]
  ext i j; simp

theorem C1_zero (ω : Ω) : S.C1 0 ω = 0 := by
  simp only [C1, cov]
  rw [S.V0 ω, S.u0 ω, S.v0 ω]
  ext i j; simp

/-! ## Part 5. Eq. (C-energy) -/

abbrev Fp (t : ℕ) (ω : Ω) : ℝ := Fpot S.P S.F S.L S.XA S.YA S.XD S.YD t ω

theorem Fp_zero (ω : Ω) : S.Fp 0 ω = 0 := by
  simp only [Fp, Fpot]
  have h0 := S.C0_zero ω
  have h1 := S.C1_zero ω
  simp only [C0, C1] at h0 h1
  rw [h0, h1, matPot_zero _ S.L_pos.le, S.a0 ω, S.b0 ω, S.u0 ω, S.v0 ω]
  simp

/-- `F ≤ 64B` at every node (Lemma 3.2), from eq. (phi-bound), eq. (proj), eq. (slice). -/
theorem Fp_le (t : ℕ) (ω : Ω) : S.Fp t ω ≤ 64 * S.B := by
  simp only [Fp, Fpot]
  have hL := S.L_pos
  have h0 := S.phi0 t ω
  have h1 := S.phi1 t ω
  have hdiv : (matPot S.L (S.C0 t ω) + matPot S.L (S.C1 t ω)) / S.L ≤ 28 * S.B := by
    rw [div_le_iff₀ hL]; simp only [C0, C1, L, B] at *; nlinarith
  have := S.a_sq t ω; have := S.b_sq t ω; have := S.u_sq t ω; have := S.v_sq t ω
  simp only [L, B] at *
  linarith

theorem breg_nonneg (C C' : Matrix ι κ ℝ) : 0 ≤ breg S.L C C' :=
  matBregman_nonneg (maximizer_spec S.L_pos.le C).2 C'

theorem breg_eq {C C' : Matrix ι κ ℝ} (hC : ‖C‖ ≤ S.L) (hC' : ‖C'‖ ≤ S.L) :
    breg S.L C C' = frobSq (C' - C) :=
  matBregman_eq (maximizer_spec S.L_pos.le C).2 hC hC'

/-- Pointwise: at a good endpoint the Bregman remainders are `‖ΔC₀‖² + ‖ΔC₁‖²`, elsewhere `≥ 0`. -/
theorem good_energy_le (t : ℕ) (ht : 1 ≤ t) (ω : Ω) :
    (if S.good t ω then frobSq (S.C0 t ω - S.C0 (t - 1) ω) + frobSq (S.C1 t ω - S.C1 (t - 1) ω)
      else 0) ≤ S.L * driftRHS S.P S.F S.L S.XA S.YA S.XD S.YD t ω := by
  have hL := S.L_pos
  have hrest : 0 ≤ ‖S.a t ω - S.a (t - 1) ω‖ ^ 2 + ‖S.b t ω - S.b (t - 1) ω‖ ^ 2
      + ‖S.u t ω - S.u (t - 1) ω‖ ^ 2 + ‖S.v t ω - S.v (t - 1) ω‖ ^ 2 := by positivity
  have hb0 := S.breg_nonneg (S.C0 (t - 1) ω) (S.C0 t ω)
  have hb1 := S.breg_nonneg (S.C1 (t - 1) ω) (S.C1 t ω)
  have hD : S.L * driftRHS S.P S.F S.L S.XA S.YA S.XD S.YD t ω
      = S.L * (‖S.a t ω - S.a (t - 1) ω‖ ^ 2 + ‖S.b t ω - S.b (t - 1) ω‖ ^ 2
      + ‖S.u t ω - S.u (t - 1) ω‖ ^ 2 + ‖S.v t ω - S.v (t - 1) ω‖ ^ 2)
        + (breg S.L (S.C0 (t - 1) ω) (S.C0 t ω) + breg S.L (S.C1 (t - 1) ω) (S.C1 t ω)) := by
    simp only [driftRHS, a, b, u, v, C0, C1]
    field_simp
  rw [hD]
  split_ifs with hg
  · have hg' := S.good_pred ω hg
    rw [S.breg_eq (S.ball0 _ ω hg') (S.ball0 _ ω hg), S.breg_eq (S.ball1 _ ω hg') (S.ball1 _ ω hg)]
    nlinarith
  · nlinarith

/-- **Eq. (C-energy).** `E Σ_{good t} (‖ΔC₀,t‖² + ‖ΔC₁,t‖²) ≤ 64 L B`. -/
theorem c_energy :
    E S.P (fun ω => ∑ t ∈ Icc 1 S.T, if S.good t ω then
      frobSq (S.C0 t ω - S.C0 (t - 1) ω) + frobSq (S.C1 t ω - S.C1 (t - 1) ω) else 0)
      ≤ 64 * S.L * S.B := by
  have hL := S.L_pos
  have hstep : ∀ t ∈ Icc 1 S.T, E S.P (fun ω => driftRHS S.P S.F S.L S.XA S.YA S.XD S.YD t ω)
      ≤ E S.P (fun ω => S.Fp t ω - S.Fp (t - 1) ω) := by
    intro t ht
    have ht1 : 1 ≤ t := (mem_Icc.1 ht).1
    rw [← E_condE S.P (S.F.σ (t - 1)), ← E_condE S.P (S.F.σ (t - 1)) (fun ω => S.Fp t ω - _)]
    exact E_mono S.P fun ω => S.drift t ht1 ω
  have htel : ∑ t ∈ Icc 1 S.T, E S.P (fun ω => S.Fp t ω - S.Fp (t - 1) ω)
      = E S.P (S.Fp S.T) - E S.P (S.Fp 0) := by
    rw [← sum_Icc_sub S.T (fun t => E S.P (S.Fp t))]
    exact sum_congr rfl fun t _ => E_sub S.P _ _
  have hT : E S.P (S.Fp S.T) ≤ 64 * S.B := E_le_const S.P fun ω => S.Fp_le _ ω
  have h0 : E S.P (S.Fp 0) = 0 := by
    rw [show S.Fp 0 = fun _ => (0 : ℝ) from funext S.Fp_zero, E_zero]
  calc E S.P (fun ω => ∑ t ∈ Icc 1 S.T, if S.good t ω then
        frobSq (S.C0 t ω - S.C0 (t - 1) ω) + frobSq (S.C1 t ω - S.C1 (t - 1) ω) else 0)
      ≤ E S.P (fun ω => ∑ t ∈ Icc 1 S.T, S.L * driftRHS S.P S.F S.L S.XA S.YA S.XD S.YD t ω) :=
        E_mono S.P fun ω => sum_le_sum fun t ht => S.good_energy_le t (mem_Icc.1 ht).1 ω
    _ = S.L * ∑ t ∈ Icc 1 S.T, E S.P (fun ω => driftRHS S.P S.F S.L S.XA S.YA S.XD S.YD t ω) := by
        rw [E_sum, mul_sum]
        exact sum_congr rfl fun t _ => E_mul_left S.P _ _
    _ ≤ S.L * ∑ t ∈ Icc 1 S.T, E S.P (fun ω => S.Fp t ω - S.Fp (t - 1) ω) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hstep) hL.le
    _ ≤ 64 * S.L * S.B := by rw [htel, h0]; nlinarith

end RefinedRun

/-! ## Part 6. Eq. (raw-energy) -/

section Raw

variable {Ω : Type} [Fintype Ω] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem raw_isMart (P : FinProb Ω) (F : Filt Ω) (X : Ω → EuclideanSpace ℝ ι)
    (Y : Ω → EuclideanSpace ℝ κ) :
    IsMart P F (fun t ω => toFrob (raw P F X Y t ω)) :=
  isMart_of_condE (A := fun ω => toFrob (vecMulVec ⇑(X ω) ⇑(Y ω)))
    (fun t => funext fun ω => toFrob_condE P _ _ ω)

theorem frobSq_raw_le (P : FinProb Ω) (F : Filt Ω) (X : Ω → EuclideanSpace ℝ ι)
    (Y : Ω → EuclideanSpace ℝ κ) {Rc : ℝ} (hX : ∀ ω, ‖X ω‖ ≤ Rc) (hY : ∀ ω, ‖Y ω‖ ≤ Rc)
    (t : ℕ) (ω : Ω) : frobSq (raw P F X Y t ω) ≤ Rc ^ 4 := by
  rw [frobSq_eq_norm_sq, raw, toFrob_condE]
  refine (norm_sq_condE_le P _ _ ω).trans (condE_le_const P (fun ω' => ?_) ω)
  rw [← frobSq_eq_norm_sq, frobSq_vecMulVec, sqNorm_eq, sqNorm_eq]
  have h1 := hX ω'; have h2 := hY ω'
  have h3 := norm_nonneg (X ω'); have h4 := norm_nonneg (Y ω')
  have : ‖X ω'‖ ^ 2 * ‖Y ω'‖ ^ 2 ≤ Rc ^ 2 * Rc ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ h3 h1 2) (pow_le_pow_left₀ h4 h2 2) (by positivity)
      (by positivity)
  nlinarith

/-- One side of eq. (raw-energy): orthogonality of martingale increments and the endpoint
bounds. -/
theorem raw_side (P : FinProb Ω) (F : Filt Ω) (X : Ω → EuclideanSpace ℝ ι)
    (Y : Ω → EuclideanSpace ℝ κ) (T : ℕ) (good : Ω → Prop) [DecidablePred good]
    {Lc Bc Rc : ℝ} (hL : 0 ≤ Lc) (hB : 0 ≤ Bc) (hU0 : ∀ ω, raw P F X Y 0 ω = 0)
    (hX : ∀ ω, ‖X ω‖ ≤ Rc) (hY : ∀ ω, ‖Y ω‖ ≤ Rc)
    (ha : ∀ ω, ‖mean P F X T ω‖ ^ 2 ≤ 8 * Bc) (hb : ∀ ω, ‖mean P F Y T ω‖ ^ 2 ≤ Bc)
    (hphi : ∀ ω, matPot Lc (cov P F X Y T ω) ≤ 14 * Lc * Bc)
    (hball : ∀ ω, good ω → ‖cov P F X Y T ω‖ ≤ Lc) :
    E P (fun ω => ∑ t ∈ Icc 1 T, frobSq (raw P F X Y t ω - raw P F X Y (t - 1) ω))
      ≤ 28 * Lc * Bc + 16 * Bc ^ 2 + Rc ^ 4 * Pr P (fun ω => ¬ good ω) := by
  have hm := raw_isMart P F X Y
  have horth := hm.E_norm_sq_sub T
  have hlhs : E P (fun ω => ∑ t ∈ Icc 1 T, frobSq (raw P F X Y t ω - raw P F X Y (t - 1) ω))
      = E P (fun ω => frobSq (raw P F X Y T ω)) := by
    rw [E_sum, sum_Icc_one]
    simp only [Nat.add_sub_cancel]
    have e1 : ∀ i, E P (fun ω => frobSq (raw P F X Y (i + 1) ω - raw P F X Y i ω))
        = E P (fun ω => ‖toFrob (raw P F X Y (i + 1) ω) - toFrob (raw P F X Y i ω)‖ ^ 2) :=
      fun i => by simp only [frobSq_eq_norm_sq, toFrob_sub]
    rw [sum_congr rfl fun i _ => e1 i, ← horth]
    simp only [hU0, toFrob_zero, sub_zero, frobSq_eq_norm_sq]
  rw [hlhs, Pr_eq_E, ← E_mul_left, ← E_const P (28 * Lc * Bc + 16 * Bc ^ 2), ← E_add]
  refine E_mono P fun ω => ?_
  have hR := frobSq_raw_le P F X Y hX hY T ω
  by_cases hg : good ω
  · simp only [hg, not_true_eq_false, ite_false, mul_zero, add_zero]
    have hsplit : raw P F X Y T ω = cov P F X Y T ω + vecMulVec ⇑(mean P F X T ω)
        ⇑(mean P F Y T ω) := by simp [cov]
    rw [hsplit]
    refine (frobSq_add_le _ _).trans ?_
    have h1 : frobSq (cov P F X Y T ω) ≤ 14 * Lc * Bc := by
      have := hphi ω
      rwa [matPot_of_opNorm_le (hball ω hg)] at this
    rw [frobSq_vecMulVec, sqNorm_eq, sqNorm_eq]
    have h2 : ‖mean P F X T ω‖ ^ 2 * ‖mean P F Y T ω‖ ^ 2 ≤ 8 * Bc * Bc :=
      mul_le_mul (ha ω) (hb ω) (by positivity) (by positivity)
    nlinarith
  · simp only [hg, not_false_eq_true, ite_true, mul_one]
    have := frobSq_nonneg (raw P F X Y T ω)
    have : 0 ≤ Lc * Bc := mul_nonneg hL hB
    nlinarith

end Raw

namespace RefinedRun

variable {Ω : Type} [Fintype Ω] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] (S : RefinedRun Ω ι κ)

theorem one_le_B : 1 ≤ S.B := by
  have := natCast_ge S.r S.one_le_r
  have := natCast_ge S.d S.one_le_d
  simp only [B, BP]
  have : (1 : ℝ) ≤ (S.r : ℝ) ^ 3 := one_le_pow₀ (by assumption)
  nlinarith

theorem one_le_R : 1 ≤ S.R := by simp only [R, Rp]; exact one_le_pow₀ (by norm_num)

theorem L_le_B : S.L ≤ 8192 * S.B := by
  have h := LP_div_BP S.d S.r S.one_le_d S.one_le_r
  have hB := S.B_pos
  have hd := natCast_ge S.d S.one_le_d
  have : S.L / S.B ≤ 8192 := by
    simp only [L, B] at *; rw [h]; exact div_le_self (by norm_num) hd
  rw [div_le_iff₀ hB] at this; linarith

theorem R4_stop_le : S.R ^ 4 * Pr S.P (fun ω => ¬ S.good S.T ω) ≤ 1 := by
  have h3 := tiny_three S.r S.one_le_r
  have hR := S.one_le_R
  have hs := S.stop_prob
  have hq : (0 : ℝ) < ((2 : ℝ) ^ qP S.r)⁻¹ := by positivity
  have h6 : S.R ^ 4 ≤ 2 ^ 8 * S.R ^ 6 := by
    have : S.R ^ 4 ≤ S.R ^ 6 := pow_le_pow_right₀ hR (by norm_num)
    nlinarith [pow_pos (show (0 : ℝ) < S.R by linarith) 6]
  calc S.R ^ 4 * Pr S.P (fun ω => ¬ S.good S.T ω) ≤ S.R ^ 4 * ((2 : ℝ) ^ qP S.r)⁻¹ :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ 2 ^ 8 * S.R ^ 6 * ((2 : ℝ) ^ qP S.r)⁻¹ := mul_le_mul_of_nonneg_right h6 hq.le
    _ ≤ 1 := h3

/-- **Eq. (raw-energy).** `E Σ_t (‖ΔU_t‖² + ‖ΔV_t‖²) ≤ 2^21 B²`. -/
theorem raw_energy :
    E S.P (fun ω => ∑ t ∈ Icc 1 S.T,
      (frobSq (S.U t ω - S.U (t - 1) ω) + frobSq (S.V t ω - S.V (t - 1) ω))) ≤ 2 ^ 21 * S.B ^ 2 := by
  have hB := S.B_pos
  have hU := raw_side S.P S.F S.XA S.XD S.T (fun ω => S.good S.T ω) S.L_pos.le hB.le S.U0 S.norm_XA
    S.norm_XD (S.a_sq S.T) (S.b_sq S.T) (S.phi0 S.T) (S.ball0 S.T)
  have hV := raw_side S.P S.F S.YA S.YD S.T (fun ω => S.good S.T ω) S.L_pos.le hB.le S.V0 S.norm_YA
    S.norm_YD (S.u_sq S.T) (S.v_sq S.T) (S.phi1 S.T) (S.ball1 S.T)
  have hs := S.R4_stop_le
  have hLB := S.L_le_B
  have h1 := S.one_le_B
  simp only [sum_add_distrib]
  rw [E_add]
  simp only [U, V, L, B, R, T] at *
  nlinarith

end RefinedRun

/-! ## Part 7. The conditional variance bound at a clean node, and one slot -/

section Slot

variable {Ω : Type} [Fintype Ω] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem frobInner_add_right (G A B : Matrix ι κ ℝ) :
    frobInner G (A + B) = frobInner G A + frobInner G B := by
  unfold frobInner; simp only [Matrix.add_apply, mul_add, sum_add_distrib]

theorem frobInner_sub_right (G A B : Matrix ι κ ℝ) :
    frobInner G (A - B) = frobInner G A - frobInner G B := by
  unfold frobInner; simp only [Matrix.sub_apply, mul_sub, sum_sub_distrib]

theorem frobInner_add_left (G H A : Matrix ι κ ℝ) :
    frobInner (G + H) A = frobInner G A + frobInner H A := by
  unfold frobInner; simp only [Matrix.add_apply, add_mul, sum_add_distrib]

theorem frobInner_zero_left (A : Matrix ι κ ℝ) : frobInner 0 A = 0 := by
  unfold frobInner; simp

theorem J_add (η A B : Matrix ι κ ℝ) : J η (A + B) = J η A + J η B := by
  ext i j; simp [J_apply, mul_add]

theorem J_zero (η : Matrix ι κ ℝ) : J η 0 = 0 := by
  ext i j; simp [J_apply]

/-- The algebra of the variance split: with `C = U - g hᵀ`,
`⟪G, x yᵀ⟫ - ⟪G, U⟫ = ⟪G, (x - g)(y - h)ᵀ - C⟫ + ⟪x - g, G h⟫ + ⟪Gᵀ g, y - h⟫`. -/
theorem decomp_inner (G : Matrix ι κ ℝ) (x g : ι → ℝ) (y h : κ → ℝ) (Um : Matrix ι κ ℝ) :
    frobInner G (vecMulVec x y) - frobInner G Um
      = frobInner G (vecMulVec (x - g) (y - h) - (Um - vecMulVec g h))
        + (x - g) ⬝ᵥ (G *ᵥ h) + (Gᵀ *ᵥ g) ⬝ᵥ (y - h) := by
  rw [← frobInner_vecMulVec, mulVec_transpose, ← dotProduct_mulVec, ← frobInner_vecMulVec,
    ← frobInner_sub_right, ← frobInner_add_right, ← frobInner_add_right]
  congr 1
  ext i j
  simp only [vecMulVec_apply, Matrix.sub_apply, Matrix.add_apply, Pi.sub_apply]
  ring

/-- `⟪toLp w, x⟫ = w ⬝ᵥ x`. -/
theorem inner_toLp_left {α : Type} [Fintype α] (w : α → ℝ) (x : EuclideanSpace ℝ α) :
    ⟪(WithLp.toLp 2 w : EuclideanSpace ℝ α), x⟫ = w ⬝ᵥ ⇑x := by
  rw [PiLp.inner_apply, dotProduct]
  refine sum_congr rfl fun k _ => ?_
  simp [mul_comm]

/-- Homogeneity: a bound for unit directions gives `E[⟪w, Z⟫² | π] ≤ c ‖w‖²`. -/
theorem condE_inner_sq_le (P : FinProb Ω) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (π : Ω → ℕ) (Zf : Ω → W) (ω : Ω) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ θ : W, ‖θ‖ = 1 → condE P π (fun ω' => ⟪θ, Zf ω'⟫ ^ 2) ω ≤ c) (w : W) :
    condE P π (fun ω' => ⟪w, Zf ω'⟫ ^ 2) ω ≤ c * ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · subst hw
    simp only [inner_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      norm_zero, mul_zero]
    rw [condE_const]
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    set θ := ‖w‖⁻¹ • w
    have hθ : ‖θ‖ = 1 := norm_smul_inv_norm hw
    have hpt : ∀ ω', ⟪w, Zf ω'⟫ ^ 2 = ‖w‖ ^ 2 * ⟪θ, Zf ω'⟫ ^ 2 := by
      intro ω'
      simp only [θ, real_inner_smul_left]
      field_simp
    simp only [hpt]
    rw [condE_mul_left P (meas_const π _)]
    have := h θ hθ
    nlinarith [sq_nonneg ‖w‖]

/-- Flatten back: the matrix with entries `θ (i, j)`. -/
def ofFrob (θ : EuclideanSpace ℝ (ι × κ)) : Matrix ι κ ℝ := fun i j => θ (i, j)

theorem toFrob_ofFrob (θ : EuclideanSpace ℝ (ι × κ)) : toFrob (ofFrob θ) = θ := by
  ext ij; rfl

/-- Homogeneity, matrix form: `E[⟪G, Q⟫² | π] ≤ c ‖G‖_F²` from the unit-Frobenius bound. -/
theorem condE_frob_sq_le (P : FinProb Ω) (π : Ω → ℕ) (Q : Ω → Matrix ι κ ℝ) (ω : Ω) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ G : Matrix ι κ ℝ, frobSq G = 1 →
      condE P π (fun ω' => frobInner G (Q ω') ^ 2) ω ≤ c) (G : Matrix ι κ ℝ) :
    condE P π (fun ω' => frobInner G (Q ω') ^ 2) ω ≤ c * frobSq G := by
  have key := condE_inner_sq_le P π (fun ω' => toFrob (Q ω')) ω hc (fun θ hθ => by
    have := h (ofFrob θ) (by rw [frobSq_eq_norm_sq, toFrob_ofFrob, hθ, one_pow])
    simpa only [← inner_toFrob, toFrob_ofFrob] using this) (toFrob G)
  simpa only [inner_toFrob, ← frobSq_eq_norm_sq] using key

/-- **Proof of Theorem 1, the variance of the new part.** At a node whose side is clean
(eq. (clean-var) and eq. (clean-tail) at `j = 1`), for every `F_s`-measurable matrix `E`:
`Var(⟪E, A Dᵀ⟫ | F_s) ≤ 3 (16 L² ‖E‖² + 2M (‖E b‖² + ‖Eᵀ a‖²))`. -/
theorem side_var (P : FinProb Ω) (F : Filt Ω) (X : Ω → EuclideanSpace ℝ ι)
    (Y : Ω → EuclideanSpace ℝ κ) (s : ℕ) (ω : Ω) {Lc Mc : ℝ} (hM : 0 ≤ Mc)
    (hvar : ∀ G : Matrix ι κ ℝ, frobSq G = 1 →
      condE P (F.σ s) (fun ω' => (frobInner G (vecMulVec (⇑(X ω') - ⇑(mean P F X s ω'))
        (⇑(Y ω') - ⇑(mean P F Y s ω'))) - frobInner G (cov P F X Y s ω')) ^ 2) ω
        ≤ 16 * Lc ^ 2)
    (htX : ∀ θ : EuclideanSpace ℝ ι, ‖θ‖ = 1 →
      condE P (F.σ s) (fun ω' => ⟪θ, X ω' - mean P F X s ω'⟫ ^ 2) ω ≤ 2 * Mc)
    (htY : ∀ θ : EuclideanSpace ℝ κ, ‖θ‖ = 1 →
      condE P (F.σ s) (fun ω' => ⟪θ, Y ω' - mean P F Y s ω'⟫ ^ 2) ω ≤ 2 * Mc)
    (Em : Ω → Matrix ι κ ℝ) (hE : Meas (F.σ s) Em) :
    condE P (F.σ s) (fun ω' => (frobInner (Em ω') (vecMulVec ⇑(X ω') ⇑(Y ω'))
        - condE P (F.σ s) (fun ω'' => frobInner (Em ω'') (vecMulVec ⇑(X ω'') ⇑(Y ω''))) ω') ^ 2) ω
      ≤ 3 * (16 * Lc ^ 2 * frobSq (Em ω)
        + 2 * Mc * sqNorm (Em ω *ᵥ ⇑(mean P F Y s ω))
        + 2 * Mc * sqNorm ((Em ω)ᵀ *ᵥ ⇑(mean P F X s ω))) := by
  set π := F.σ s
  set g := mean P F X s
  set h := mean P F Y s
  have hgm : Meas π g := condE_meas P π X
  have hhm : Meas π h := condE_meas P π Y
  set G0 := Em ω
  set w2 : ι → ℝ := G0 *ᵥ ⇑(h ω)
  set w3 : κ → ℝ := G0ᵀ *ᵥ ⇑(g ω)
  set y1 : Ω → ℝ := fun ω' => frobInner G0 (vecMulVec (⇑(X ω') - ⇑(g ω')) (⇑(Y ω') - ⇑(h ω'))
    - cov P F X Y s ω')
  set y2 : Ω → ℝ := fun ω' => ⟪(WithLp.toLp 2 w2 : EuclideanSpace ℝ ι), X ω' - g ω'⟫
  set y3 : Ω → ℝ := fun ω' => ⟪(WithLp.toLp 2 w3 : EuclideanSpace ℝ κ), Y ω' - h ω'⟫
  have hcong : ∀ ω' ∈ atom π ω, (frobInner (Em ω') (vecMulVec ⇑(X ω') ⇑(Y ω'))
      - condE P π (fun ω'' => frobInner (Em ω'') (vecMulVec ⇑(X ω'') ⇑(Y ω''))) ω') ^ 2
      = (y1 ω' + y2 ω' + y3 ω') ^ 2 := by
    intro ω' hω'
    have hat : π ω' = π ω := mem_atom.1 hω'
    rw [condE_frobInner P hE]
    have hE' : Em ω' = G0 := hE ω' ω hat
    have hg' : g ω' = g ω := hgm ω' ω hat
    have hh' : h ω' = h ω := hhm ω' ω hat
    have hraw : condE P π (fun ω => vecMulVec ⇑(X ω) ⇑(Y ω)) ω' = raw P F X Y s ω' := rfl
    rw [hE', hraw, decomp_inner G0 (⇑(X ω')) (⇑(g ω)) (⇑(Y ω')) (⇑(h ω)) (raw P F X Y s ω')]
    simp only [y1, y2, y3, inner_toLp_left, w2, w3, cov, hg', hh', WithLp.ofLp_sub]
    rw [show mean P F X s ω' = g ω from hg', show mean P F Y s ω' = h ω from hh',
      dotProduct_comm (G0 *ᵥ ⇑(h ω))]
  rw [condE_congr_atom P hcong]
  have hpt : ∀ ω', (y1 ω' + y2 ω' + y3 ω') ^ 2
      ≤ 3 * y1 ω' ^ 2 + 3 * y2 ω' ^ 2 + 3 * y3 ω' ^ 2 := by
    intro ω'; nlinarith [add_three_sq_le (y1 ω') (y2 ω') (y3 ω')]
  refine (condE_mono P hpt ω).trans ?_
  rw [condE_add, condE_add, condE_mul_left P (meas_const π 3),
    condE_mul_left P (meas_const π 3), condE_mul_left P (meas_const π 3)]
  -- the three conditional second moments
  have h1 : condE P π (fun ω' => y1 ω' ^ 2) ω ≤ 16 * Lc ^ 2 * frobSq G0 := by
    refine condE_frob_sq_le P π _ ω (by positivity) (fun G hG => ?_) G0
    have := hvar G hG
    simpa only [frobInner_sub_right] using this
  have h2 : condE P π (fun ω' => y2 ω' ^ 2) ω ≤ 2 * Mc * sqNorm w2 := by
    have := condE_inner_sq_le P π (fun ω' => X ω' - g ω') ω (by positivity) htX
      (WithLp.toLp 2 w2)
    rwa [← sqNorm_eq] at this
  have h3 : condE P π (fun ω' => y3 ω' ^ 2) ω ≤ 2 * Mc * sqNorm w3 := by
    have := condE_inner_sq_le P π (fun ω' => Y ω' - h ω') ω (by positivity) htY
      (WithLp.toLp 2 w3)
    rwa [← sqNorm_eq] at this
  linarith

/-- **Proof of Theorem 1, one slot.** For a slot `t ≥ 1` in which only the side `(X, Y)` moves
(the other side's matrix `W` is frozen at `W_{t-1}`): if `ΔZ_t` vanishes off `good (t-1)`, then
`E[(ΔZ_t)²] ≤ 2 ε_old + 6 E[I (16L²‖E‖² + 2M(‖E h‖² + ‖Eᵀ g‖²))]` with
`E = J_η(W_{t-1} - W_{t-2})`, where `ε_old` bounds the old-projection term. -/
theorem generic_slot (P : FinProb Ω) (F : Filt Ω) (η : Matrix ι κ ℝ) (Kf : Ω → ℝ)
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → EuclideanSpace ℝ κ) (Wm : ℕ → Ω → Matrix ι κ ℝ)
    (hW : ∀ s, Meas (F.σ s) (Wm s)) (t : ℕ) (ht : 1 ≤ t) (good : Ω → Prop)
    [DecidablePred good] (hgm : Meas (F.σ (t - 1)) good)
    (hfrozen : ∀ ω, ¬ good ω → condE P (F.σ t) Kf ω = condE P (F.σ (t - 1)) Kf ω)
    (hZt : ∀ ω, condE P (F.σ t) Kf ω = frobInner (J η (Wm (t - 1) ω)) (raw P F X Y t ω))
    (hZt1 : ∀ ω, condE P (F.σ (t - 1)) Kf ω
      = frobInner (J η (Wm (t - 1) ω)) (raw P F X Y (t - 1) ω))
    {εo Lc Mc : ℝ} (hM : 0 ≤ Mc)
    (hold : E P (fun ω => (if good ω then (1 : ℝ) else 0) *
      (frobInner (J η (Wm (t - 2) ω)) (vecMulVec ⇑(X ω) ⇑(Y ω))
        - condE P (F.σ (t - 1)) (fun ω => frobInner (J η (Wm (t - 2) ω))
            (vecMulVec ⇑(X ω) ⇑(Y ω))) ω) ^ 2) ≤ εo)
    (hvar : ∀ ω, good ω → ∀ G : Matrix ι κ ℝ, frobSq G = 1 →
      condE P (F.σ (t - 1)) (fun ω' => (frobInner G
        (vecMulVec (⇑(X ω') - ⇑(mean P F X (t - 1) ω')) (⇑(Y ω') - ⇑(mean P F Y (t - 1) ω')))
          - frobInner G (cov P F X Y (t - 1) ω')) ^ 2) ω ≤ 16 * Lc ^ 2)
    (htX : ∀ ω, good ω → ∀ θ : EuclideanSpace ℝ ι, ‖θ‖ = 1 →
      condE P (F.σ (t - 1)) (fun ω' => ⟪θ, X ω' - mean P F X (t - 1) ω'⟫ ^ 2) ω ≤ 2 * Mc)
    (htY : ∀ ω, good ω → ∀ θ : EuclideanSpace ℝ κ, ‖θ‖ = 1 →
      condE P (F.σ (t - 1)) (fun ω' => ⟪θ, Y ω' - mean P F Y (t - 1) ω'⟫ ^ 2) ω ≤ 2 * Mc) :
    E P (fun ω => (condE P (F.σ t) Kf ω - condE P (F.σ (t - 1)) Kf ω) ^ 2)
      ≤ 2 * εo + 6 * E P (fun ω => (if good ω then (1 : ℝ) else 0) *
        (16 * Lc ^ 2 * frobSq (J η (Wm (t - 1) ω - Wm (t - 2) ω))
          + 2 * Mc * sqNorm (J η (Wm (t - 1) ω - Wm (t - 2) ω) *ᵥ ⇑(mean P F Y (t - 1) ω))
          + 2 * Mc * sqNorm ((J η (Wm (t - 1) ω - Wm (t - 2) ω))ᵀ *ᵥ
              ⇑(mean P F X (t - 1) ω)))) := by
  set π := F.σ (t - 1)
  set π' := F.σ t
  have hr : Refines π' π := F.refines_of_le (Nat.sub_le t 1)
  set w : Ω → ℝ := fun ω => if good ω then (1 : ℝ) else 0
  have hw : Meas π w := fun ω ω' h => by
    show (if good ω then (1 : ℝ) else 0) = if good ω' then 1 else 0
    simp only [hgm ω ω' h]
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω => by simp only [w]; split_ifs <;> norm_num
  set Em : Ω → Matrix ι κ ℝ := fun ω => J η (Wm (t - 1) ω - Wm (t - 2) ω)
  have hEm : Meas π Em := fun ω ω' h => by
    show J η (Wm (t - 1) ω - Wm (t - 2) ω) = J η (Wm (t - 1) ω' - Wm (t - 2) ω')
    rw [hW (t - 1) ω ω' h, (hW (t - 2)).of_le (by omega : t - 2 ≤ t - 1) ω ω' h]
  set Xf : Ω → ℝ := fun ω => frobInner (J η (Wm (t - 1) ω)) (vecMulVec ⇑(X ω) ⇑(Y ω))
  set Of : Ω → ℝ := fun ω => frobInner (J η (Wm (t - 2) ω)) (vecMulVec ⇑(X ω) ⇑(Y ω))
  set Nf : Ω → ℝ := fun ω => frobInner (Em ω) (vecMulVec ⇑(X ω) ⇑(Y ω))
  have hJm : Meas π (fun ω => J η (Wm (t - 1) ω)) := (hW (t - 1)).comp (J η)
  have hXt : ∀ ω, condE P π' Xf ω = condE P π' Kf ω := fun ω => by
    rw [hZt, condE_frobInner P (hJm.mono hr)]; rfl
  have hXt1 : ∀ ω, condE P π Xf ω = condE P π Kf ω := fun ω => by
    rw [hZt1, condE_frobInner P hJm]; rfl
  have hsplit : ∀ ω, Xf ω = Of ω + Nf ω := fun ω => by
    simp only [Xf, Of, Nf, Em, ← frobInner_add_left, ← J_add, add_sub_cancel]
  have hcsplit : ∀ ω, condE P π Xf ω = condE P π Of ω + condE P π Nf ω := fun ω => by
    rw [show Xf = fun ω => Of ω + Nf ω from funext hsplit, condE_add]
  -- step 1: frozen off `good`, then conditional Jensen
  have hstep1 : E P (fun ω => (condE P π' Kf ω - condE P π Kf ω) ^ 2)
      = E P (fun ω => w ω * (condE P π' Xf ω - condE P π Xf ω) ^ 2) := by
    congr 1; funext ω
    rw [hXt, hXt1]
    by_cases hg : good ω
    · simp [w, hg]
    · simp [w, hg, hfrozen ω hg]
  have hstep2 := E_incr_sq_le P hr hw hw0 Xf
  -- step 2: split old and new
  have hstep3 : E P (fun ω => w ω * (Xf ω - condE P π Xf ω) ^ 2)
      ≤ 2 * E P (fun ω => w ω * (Of ω - condE P π Of ω) ^ 2)
        + 2 * E P (fun ω => w ω * (Nf ω - condE P π Nf ω) ^ 2) := by
    rw [← E_mul_left, ← E_mul_left, ← E_add]
    refine E_mono P fun ω => ?_
    rw [hsplit ω, hcsplit ω]
    have := hw0 ω
    nlinarith [sq_nonneg ((Of ω - condE P π Of ω) - (Nf ω - condE P π Nf ω)),
      mul_nonneg this (sq_nonneg ((Of ω - condE P π Of ω) - (Nf ω - condE P π Nf ω)))]
  -- step 3: the new part through cleanliness
  have hstep4 : E P (fun ω => w ω * (Nf ω - condE P π Nf ω) ^ 2)
      ≤ 3 * E P (fun ω => w ω * (16 * Lc ^ 2 * frobSq (Em ω)
          + 2 * Mc * sqNorm (Em ω *ᵥ ⇑(mean P F Y (t - 1) ω))
          + 2 * Mc * sqNorm ((Em ω)ᵀ *ᵥ ⇑(mean P F X (t - 1) ω)))) := by
    rw [← E_mul_condE P hw, ← E_mul_left]
    refine E_mono P fun ω => ?_
    by_cases hg : good ω
    · have := side_var P F X Y (t - 1) ω hM (hvar ω hg) (htX ω hg) (htY ω hg) Em hEm
      simp only [w, hg, ite_true, one_mul]
      linarith
    · simp [w, hg]
  have hold' : E P (fun ω => w ω * (Of ω - condE P π Of ω) ^ 2) ≤ εo := hold
  calc E P (fun ω => (condE P π' Kf ω - condE P π Kf ω) ^ 2)
      ≤ E P (fun ω => w ω * (Xf ω - condE P π Xf ω) ^ 2) := hstep1 ▸ hstep2
    _ ≤ _ := hstep3
    _ ≤ _ := by linarith

end Slot

theorem sum_range_le_Icc (T : ℕ) (f : ℕ → ℝ) (h0 : f 0 = 0) (hf : ∀ s, 0 ≤ f s) :
    ∑ s ∈ range T, f s ≤ ∑ s ∈ Icc 1 T, f s := by
  rw [sum_Icc_one]
  have h1 : ∑ s ∈ range T, f s ≤ ∑ s ∈ range (T + 1), f s := by
    rw [sum_range_succ]; linarith [hf T]
  rw [sum_range_succ', h0, add_zero] at h1
  exact h1

/-! ## Part 8. Eq. (Z-var) -/

namespace RefinedRun

variable {Ω : Type} [Fintype Ω] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] (S : RefinedRun Ω ι κ)

theorem U_meas (s : ℕ) : Meas (S.F.σ s) (S.U s) := condE_meas S.P _ _
theorem V_meas (s : ℕ) : Meas (S.F.σ s) (S.V s) := condE_meas S.P _ _

theorem Vmat_C1 (t : ℕ) (ω : Ω) : Vmat S.C1 S.u S.v t ω = S.V t ω := by
  simp [Vmat, C1, cov]

theorem Vmat_C0 (t : ℕ) (ω : Ω) : Vmat S.C0 S.a S.b t ω = S.U t ω := by
  simp [Vmat, C0, cov]

theorem two_le_p : 2 ≤ S.p := by have := S.one_le_r; simp only [p, pP]; omega

theorem one_le_ell : 1 ≤ S.ell := by have := S.two_le_ell; omega

theorem hT_param : ((2 : ℝ) ^ S.ell) ^ ((2 * (S.p : ℝ))⁻¹) ≤ 2 := by
  have hn : 2 * S.p ≠ 0 := by have := S.two_le_p; omega
  have h1 : (2 : ℝ) ^ S.ell ≤ (2 : ℝ) ^ (2 * S.p) :=
    pow_le_pow_right₀ (by norm_num) (by simp only [p, pP, r]; omega)
  calc ((2 : ℝ) ^ S.ell) ^ ((2 * (S.p : ℝ))⁻¹)
      ≤ ((2 : ℝ) ^ (2 * S.p)) ^ ((2 * (S.p : ℝ))⁻¹) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = 2 := by
      have := Real.pow_rpow_inv_natCast (x := (2 : ℝ)) (by norm_num) hn
      push_cast at this; exact this

theorem hR_param : S.R ^ ((S.p : ℝ)⁻¹) ≤ 2 := by
  have hn : S.p ≠ 0 := by have := S.two_le_p; omega
  have h1 : S.R ≤ (2 : ℝ) ^ S.p :=
    pow_le_pow_right₀ (by norm_num) (by simp only [p, pP]; omega)
  calc S.R ^ ((S.p : ℝ)⁻¹) ≤ ((2 : ℝ) ^ S.p) ^ ((S.p : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by simp only [R, Rp]; positivity) h1 (by positivity)
    _ = 2 := Real.pow_rpow_inv_natCast (by norm_num) hn

theorem halt_bv (t : ℕ) (ω : Ω) : S.b (t + 1) ω = S.b t ω ∨ S.v (t + 1) ω = S.v t ω := by
  rcases Nat.even_or_odd (t + 1) with h | h
  · exact Or.inl (S.bob_slot (t + 1) ω h).2.1
  · exact Or.inr (S.alice_slot (t + 1) ω h).2.1

theorem halt_au (t : ℕ) (ω : Ω) : S.a (t + 1) ω = S.a t ω ∨ S.u (t + 1) ω = S.u t ω := by
  rcases Nat.even_or_odd (t + 1) with h | h
  · exact Or.inl (S.bob_slot (t + 1) ω h).1
  · exact Or.inr (S.alice_slot (t + 1) ω h).1

theorem b_sq8 (t : ℕ) (ω : Ω) : ‖S.b t ω‖ ^ 2 ≤ 8 * S.B := by
  have := S.b_sq t ω; have := S.B_pos; simp only [b, B] at *; linarith

theorem v_sq8 (t : ℕ) (ω : Ω) : ‖S.v t ω‖ ^ 2 ≤ 8 * S.B := by
  have := S.v_sq t ω; have := S.B_pos; simp only [v, B] at *; linarith

/-- (C-energy) restricted to a sub-predicate of `good`, for `C₀` and for `C₁`. -/
theorem c_energy_sub (Q : ℕ → Ω → Prop) [∀ t ω, Decidable (Q t ω)] (hQ : ∀ t ω, Q t ω → S.good t ω) :
    E S.P (fun ω => ∑ t ∈ Icc 1 S.T,
      if Q t ω then frobSq (S.C0 t ω - S.C0 (t - 1) ω) else 0) ≤ 64 * (8 * S.M) * S.B ∧
    E S.P (fun ω => ∑ t ∈ Icc 1 S.T,
      if Q t ω then frobSq (S.C1 t ω - S.C1 (t - 1) ω) else 0) ≤ 64 * (8 * S.M) * S.B := by
  have h := S.c_energy
  rw [← L_eq] at *
  constructor
  · refine le_trans (E_mono S.P fun ω => sum_le_sum fun t _ => ?_) h
    by_cases hq : Q t ω
    · simp only [hq, hQ t ω hq, ite_true]
      linarith [frobSq_nonneg (S.C1 t ω - S.C1 (t - 1) ω)]
    · simp only [hq, ite_false]
      split_ifs
      · exact add_nonneg (frobSq_nonneg _) (frobSq_nonneg _)
      · exact le_rfl
  · refine le_trans (E_mono S.P fun ω => sum_le_sum fun t _ => ?_) h
    by_cases hq : Q t ω
    · simp only [hq, hQ t ω hq, ite_true]
      linarith [frobSq_nonneg (S.C0 t ω - S.C0 (t - 1) ω)]
    · simp only [hq, ite_false]
      split_ifs
      · exact add_nonneg (frobSq_nonneg _) (frobSq_nonneg _)
      · exact le_rfl

abbrev CB (S : RefinedRun Ω ι κ) : ℝ := 2 ^ 15 * S.p ^ 2 * S.B * P0 S.ell S.p S.M S.B

variable [Nonempty ι] [Nonempty κ]

/-- Lemma 6.1, good Bob slots, `‖E_t b_t‖²`. -/
theorem contract_1 : E S.P (fun ω => ∑ t ∈ Icc 1 S.T, if S.good t ω ∧ Even t then
    sqNorm (J S.η (S.V t ω - S.V (t - 1) ω) *ᵥ ⇑(S.b t ω)) else 0) ≤ S.CB := by
  have := Discharged.contract_bob S.P S.F S.sign_η S.XD S.YD S.YA S.b S.v S.u
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) S.b0 S.v0 S.u0 (S.b_sq8) (S.v_sq8) (S.u_sq)
    S.halt_bv S.two_le_p S.M_pos.le S.one_le_ell S.hT_param S.tail_b S.tail_v S.card_ι
    S.hR_param S.C1 (fun t ω => S.good t ω ∧ Even t)
    (fun t ω h => (S.bob_slot t ω h.2).2.1)
    (S.c_energy_sub _ (fun t ω h => h.1)).2
  simpa only [Vmat_C1] using this

/-- Lemma 6.1, good Bob slots, `‖E_tᵀ a_t‖²`. -/
theorem contract_2 : E S.P (fun ω => ∑ t ∈ Icc 1 S.T, if S.good t ω ∧ Even t then
    sqNorm ((J S.η (S.V t ω - S.V (t - 1) ω))ᵀ *ᵥ ⇑(S.a t ω)) else 0) ≤ S.CB := by
  have := Discharged.contract_bob_transpose S.P S.F S.sign_η S.XA S.YA S.YD S.a S.u S.v
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) S.a0 S.u0 S.v0 (S.a_sq) (S.u_sq) (S.v_sq8)
    S.halt_au S.two_le_p S.M_pos.le S.one_le_ell S.hT_param S.tail_a S.tail_u S.card_κ
    S.hR_param S.C1 (fun t ω => S.good t ω ∧ Even t)
    (fun t ω h => (S.bob_slot t ω h.2).1)
    (S.c_energy_sub _ (fun t ω h => h.1)).2
  simpa only [Vmat_C1] using this

/-- Lemma 6.1 with the players swapped (good Alice slots), `‖E_t v_t‖²`, `E_t = J_η(ΔU_t)`. -/
theorem contract_3 : E S.P (fun ω => ∑ t ∈ Icc 1 S.T, if S.good t ω ∧ Odd t then
    sqNorm (J S.η (S.U t ω - S.U (t - 1) ω) *ᵥ ⇑(S.v t ω)) else 0) ≤ S.CB := by
  have := Discharged.contract_bob S.P S.F S.sign_η S.YD S.XD S.XA S.v S.b S.a
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) S.v0 S.b0 S.a0 (S.v_sq8) (S.b_sq8) (S.a_sq)
    (fun t ω => (S.halt_bv t ω).symm) S.two_le_p S.M_pos.le S.one_le_ell S.hT_param S.tail_v
    S.tail_b S.card_ι S.hR_param S.C0 (fun t ω => S.good t ω ∧ Odd t)
    (fun t ω h => (S.alice_slot t ω h.2).2.1)
    (S.c_energy_sub _ (fun t ω h => h.1)).1
  simpa only [Vmat_C0] using this

/-- Lemma 6.1 with the players swapped (good Alice slots), `‖E_tᵀ u_t‖²`. -/
theorem contract_4 : E S.P (fun ω => ∑ t ∈ Icc 1 S.T, if S.good t ω ∧ Odd t then
    sqNorm ((J S.η (S.U t ω - S.U (t - 1) ω))ᵀ *ᵥ ⇑(S.u t ω)) else 0) ≤ S.CB := by
  have := Discharged.contract_bob_transpose S.P S.F S.sign_η S.YA S.XA S.XD S.u S.a S.b
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) S.u0 S.a0 S.b0 (S.u_sq) (S.a_sq) (S.b_sq8)
    (fun t ω => (S.halt_au t ω).symm) S.two_le_p S.M_pos.le S.one_le_ell S.hT_param S.tail_u
    S.tail_a S.card_κ S.hR_param S.C0 (fun t ω => S.good t ω ∧ Odd t)
    (fun t ω h => (S.alice_slot t ω h.2).1)
    (S.c_energy_sub _ (fun t ω h => h.1)).1
  simpa only [Vmat_C0] using this

omit [Nonempty ι] [Nonempty κ] in
theorem Z_zero (ω : Ω) : S.Z 0 ω = 0 := by
  simp only [Z]
  rw [S.z_mart 0 ω, S.U0 ω]
  exact frobInner_zero_left _

omit [Nonempty ι] [Nonempty κ] in
theorem frozen_K {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (hg : ¬ S.good (t - 1) ω) :
    condE S.P (S.F.σ t) S.K ω = condE S.P (S.F.σ (t - 1)) S.K ω := by
  have := S.condE_frozen hg S.K
  rwa [Nat.sub_add_cancel ht] at this

omit [Nonempty ι] [Nonempty κ] in
/-- One Alice slot (odd `t`): the proof of Theorem 1 up to the contraction terms. -/
theorem z_slot_alice (t : ℕ) (ht : 1 ≤ t) (hT : t ≤ S.T) (hodd : Odd t) :
    E S.P (fun ω => (S.Z t ω - S.Z (t - 1) ω) ^ 2) ≤ 2 * (2 / S.R ^ 2)
      + 6 * E S.P (fun ω => S.I (t - 1) ω *
        (16 * S.L ^ 2 * frobSq (J S.η (S.V (t - 1) ω - S.V (t - 2) ω))
          + 2 * S.M * sqNorm (J S.η (S.V (t - 1) ω - S.V (t - 2) ω) *ᵥ ⇑(S.b (t - 1) ω))
          + 2 * S.M * sqNorm ((J S.η (S.V (t - 1) ω - S.V (t - 2) ω))ᵀ *ᵥ ⇑(S.a (t - 1) ω)))) := by
  have hR : 0 < S.R ^ 2 := by have := S.one_le_R; positivity
  refine generic_slot S.P S.F S.η S.K S.XA S.XD S.V S.V_meas t ht (fun ω => S.good (t - 1) ω)
    (S.good_meas (t - 1)) (fun ω hg => S.frozen_K ht ω hg) (fun ω => ?_) (fun ω => ?_)
    S.M_pos.le ?_ (fun ω hg => S.var_X (t - 1) ω hg) (fun ω hg => S.tail1_XA (t - 1) ω hg)
    (fun ω hg => S.tail1_XD (t - 1) ω hg)
  · show condE S.P (S.F.σ t) S.K ω = _
    rw [S.z_mart t ω, (S.alice_slot t ω hodd).2.2, frobInner_comm]
  · show condE S.P (S.F.σ (t - 1)) S.K ω = _
    rw [S.z_mart (t - 1) ω, frobInner_comm]
  · -- the old projection
    rcases Nat.lt_or_ge t 3 with h3 | h3
    · have ht1 : t = 1 := by rcases hodd with ⟨k, hk⟩; omega
      subst ht1
      have hO0 : ∀ ω, frobInner (J S.η (S.V (1 - 2) ω)) (vecMulVec ⇑(S.XA ω) ⇑(S.XD ω)) = 0 :=
        fun ω => by rw [show S.V (1 - 2) ω = 0 from S.V0 ω, J_zero, frobInner_zero_left]
      simp only [hO0, condE_const, sub_zero]
      have hz : (fun ω => (if S.good (1 - 1) ω then (1 : ℝ) else 0) * (0 : ℝ) ^ 2) = fun _ => 0 := by
        funext ω; ring
      rw [hz, E_zero]; positivity
    · obtain ⟨ph, hph, hrep⟩ := S.report_A t h3 hT hodd
      have hodd2 : Odd (t - 2) := by
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k - 1, by omega⟩
      have h23 : t - 2 - 1 = t - 3 := by omega
      have hV : ∀ ω, S.V (t - 2) ω = S.V (t - 3) ω := fun ω => by
        have := (S.alice_slot (t - 2) ω hodd2).2.2
        rw [h23] at this
        exact this
      have hO : ∀ ω, frobInner (J S.η (S.V (t - 2) ω)) (vecMulVec ⇑(S.XA ω) ⇑(S.XD ω))
          = frobInner (vecMulVec ⇑(S.XA ω) ⇑(S.XD ω)) (J S.η (S.V (t - 3) ω)) := fun ω => by
        rw [hV ω, frobInner_comm]
      have key := E_var_le S.P (S.I_meas (t - 1)) (S.I_nonneg (t - 1)) hph
        (fun ω => frobInner (vecMulVec ⇑(S.XA ω) ⇑(S.XD ω)) (J S.η (S.V (t - 3) ω)))
      simp only [hO]
      exact key.trans hrep

omit [Nonempty ι] [Nonempty κ] in
/-- One Bob slot (even `t ≥ 2`). -/
theorem z_slot_bob (t : ℕ) (ht : 1 ≤ t) (hT : t ≤ S.T) (hev : Even t) :
    E S.P (fun ω => (S.Z t ω - S.Z (t - 1) ω) ^ 2) ≤ 2 * (2 / S.R ^ 2)
      + 6 * E S.P (fun ω => S.I (t - 1) ω *
        (16 * S.L ^ 2 * frobSq (J S.η (S.U (t - 1) ω - S.U (t - 2) ω))
          + 2 * S.M * sqNorm (J S.η (S.U (t - 1) ω - S.U (t - 2) ω) *ᵥ ⇑(S.v (t - 1) ω))
          + 2 * S.M * sqNorm ((J S.η (S.U (t - 1) ω - S.U (t - 2) ω))ᵀ *ᵥ ⇑(S.u (t - 1) ω)))) := by
  have hR : 0 < S.R ^ 2 := by have := S.one_le_R; positivity
  refine generic_slot S.P S.F S.η S.K S.YA S.YD S.U S.U_meas t ht (fun ω => S.good (t - 1) ω)
    (S.good_meas (t - 1)) (fun ω hg => S.frozen_K ht ω hg) (fun ω => ?_) (fun ω => ?_)
    S.M_pos.le ?_ (fun ω hg => S.var_Y (t - 1) ω hg) (fun ω hg => S.tail1_YA (t - 1) ω hg)
    (fun ω hg => S.tail1_YD (t - 1) ω hg)
  · show condE S.P (S.F.σ t) S.K ω = _
    rw [S.z_mart t ω, (S.bob_slot t ω hev).2.2, frobInner_J]
  · show condE S.P (S.F.σ (t - 1)) S.K ω = _
    rw [S.z_mart (t - 1) ω, frobInner_J]
  · rcases Nat.lt_or_ge t 3 with h3 | h3
    · have ht2 : t = 2 := by rcases hev with ⟨k, hk⟩; omega
      subst ht2
      have hO0 : ∀ ω, frobInner (J S.η (S.U (2 - 2) ω)) (vecMulVec ⇑(S.YA ω) ⇑(S.YD ω)) = 0 :=
        fun ω => by rw [show S.U (2 - 2) ω = 0 from S.U0 ω, J_zero, frobInner_zero_left]
      simp only [hO0, condE_const, sub_zero]
      have hz : (fun ω => (if S.good (2 - 1) ω then (1 : ℝ) else 0) * (0 : ℝ) ^ 2) = fun _ => 0 := by
        funext ω; ring
      rw [hz, E_zero]; positivity
    · obtain ⟨ph, hph, hrep⟩ := S.report_B t h3 hT hev
      have hev2 : Even (t - 2) := by
        obtain ⟨k, hk⟩ := hev
        exact ⟨k - 1, by omega⟩
      have h23 : t - 2 - 1 = t - 3 := by omega
      have hU : ∀ ω, S.U (t - 2) ω = S.U (t - 3) ω := fun ω => by
        have := (S.bob_slot (t - 2) ω hev2).2.2
        rw [h23] at this
        exact this
      have hO : ∀ ω, frobInner (J S.η (S.U (t - 2) ω)) (vecMulVec ⇑(S.YA ω) ⇑(S.YD ω))
          = frobInner (S.U (t - 3) ω) (J S.η (vecMulVec ⇑(S.YA ω) ⇑(S.YD ω))) := fun ω => by
        rw [hU ω, frobInner_J]
      have key := E_var_le S.P (S.I_meas (t - 1)) (S.I_nonneg (t - 1)) hph
        (fun ω => frobInner (S.U (t - 3) ω) (J S.η (vecMulVec ⇑(S.YA ω) ⇑(S.YD ω))))
      simp only [hO]
      exact key.trans hrep

omit [Nonempty ι] [Nonempty κ] in
theorem sqNorm_nonneg' {n : Type} [Fintype n] (x : n → ℝ) : 0 ≤ sqNorm x :=
  sum_nonneg fun i _ => sq_nonneg _

/-- The per-slot weight: raw increments and the contraction terms of the slot's mover. -/
abbrev Wt (s : ℕ) (ω : Ω) : ℝ :=
  16 * S.L ^ 2 * (frobSq (S.U s ω - S.U (s - 1) ω) + frobSq (S.V s ω - S.V (s - 1) ω))
  + 2 * S.M * ((if Even s then sqNorm (J S.η (S.V s ω - S.V (s - 1) ω) *ᵥ ⇑(S.b s ω))
        + sqNorm ((J S.η (S.V s ω - S.V (s - 1) ω))ᵀ *ᵥ ⇑(S.a s ω)) else 0)
      + (if Odd s then sqNorm (J S.η (S.U s ω - S.U (s - 1) ω) *ᵥ ⇑(S.v s ω))
        + sqNorm ((J S.η (S.U s ω - S.U (s - 1) ω))ᵀ *ᵥ ⇑(S.u s ω)) else 0))

omit [Nonempty ι] [Nonempty κ] in
theorem Wt_nonneg (s : ℕ) (ω : Ω) : 0 ≤ S.Wt s ω := by
  have hM := S.M_pos
  have h1 := frobSq_nonneg (S.U s ω - S.U (s - 1) ω)
  have h2 := frobSq_nonneg (S.V s ω - S.V (s - 1) ω)
  have h3 : 0 ≤ (if Even s then sqNorm (J S.η (S.V s ω - S.V (s - 1) ω) *ᵥ ⇑(S.b s ω))
        + sqNorm ((J S.η (S.V s ω - S.V (s - 1) ω))ᵀ *ᵥ ⇑(S.a s ω)) else 0) := by
    split_ifs
    · exact add_nonneg (sqNorm_nonneg' _) (sqNorm_nonneg' _)
    · exact le_rfl
  have h4 : 0 ≤ (if Odd s then sqNorm (J S.η (S.U s ω - S.U (s - 1) ω) *ᵥ ⇑(S.v s ω))
        + sqNorm ((J S.η (S.U s ω - S.U (s - 1) ω))ᵀ *ᵥ ⇑(S.u s ω)) else 0) := by
    split_ifs
    · exact add_nonneg (sqNorm_nonneg' _) (sqNorm_nonneg' _)
    · exact le_rfl
  simp only [Wt]
  positivity

omit [Nonempty ι] [Nonempty κ] in
theorem Wt_zero (ω : Ω) : S.Wt 0 ω = 0 := by
  simp [Wt, J_zero, frobSq, sqNorm]

omit [Nonempty ι] [Nonempty κ] in
/-- One slot, either player. -/
theorem z_slot (t : ℕ) (ht : t ∈ Icc 1 S.T) :
    E S.P (fun ω => (S.Z t ω - S.Z (t - 1) ω) ^ 2)
      ≤ 4 / S.R ^ 2 + 6 * E S.P (fun ω => S.I (t - 1) ω * S.Wt (t - 1) ω) := by
  obtain ⟨ht1, htT⟩ := mem_Icc.1 ht
  have hM := S.M_pos
  have h22 : t - 2 = t - 1 - 1 := by omega
  rcases Nat.even_or_odd t with hev | hodd
  · have h := S.z_slot_bob t ht1 htT hev
    rw [h22] at h
    have hodd' : Odd (t - 1) := by obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
    have hne : ¬ Even (t - 1) := Nat.not_even_iff_odd.2 hodd'
    have hle : E S.P (fun ω => S.I (t - 1) ω *
        (16 * S.L ^ 2 * frobSq (J S.η (S.U (t - 1) ω - S.U (t - 1 - 1) ω))
          + 2 * S.M * sqNorm (J S.η (S.U (t - 1) ω - S.U (t - 1 - 1) ω) *ᵥ ⇑(S.v (t - 1) ω))
          + 2 * S.M * sqNorm ((J S.η (S.U (t - 1) ω - S.U (t - 1 - 1) ω))ᵀ *ᵥ ⇑(S.u (t - 1) ω))))
        ≤ E S.P (fun ω => S.I (t - 1) ω * S.Wt (t - 1) ω) := by
      refine E_mono S.P fun ω => mul_le_mul_of_nonneg_left ?_ (S.I_nonneg _ ω)
      simp only [Wt, hne, hodd', ite_true, ite_false, frobSq_J S.sign_η, zero_add]
      have := frobSq_nonneg (S.V (t - 1) ω - S.V (t - 1 - 1) ω)
      nlinarith
    have h2R : 2 * (2 / S.R ^ 2) = 4 / S.R ^ 2 := by ring
    linarith
  · have h := S.z_slot_alice t ht1 htT hodd
    rw [h22] at h
    have hev' : Even (t - 1) := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
    have hno : ¬ Odd (t - 1) := Nat.not_odd_iff_even.2 hev'
    have hle : E S.P (fun ω => S.I (t - 1) ω *
        (16 * S.L ^ 2 * frobSq (J S.η (S.V (t - 1) ω - S.V (t - 1 - 1) ω))
          + 2 * S.M * sqNorm (J S.η (S.V (t - 1) ω - S.V (t - 1 - 1) ω) *ᵥ ⇑(S.b (t - 1) ω))
          + 2 * S.M * sqNorm ((J S.η (S.V (t - 1) ω - S.V (t - 1 - 1) ω))ᵀ *ᵥ ⇑(S.a (t - 1) ω))))
        ≤ E S.P (fun ω => S.I (t - 1) ω * S.Wt (t - 1) ω) := by
      refine E_mono S.P fun ω => mul_le_mul_of_nonneg_left ?_ (S.I_nonneg _ ω)
      simp only [Wt, hno, hev', ite_true, ite_false, frobSq_J S.sign_η, add_zero]
      have := frobSq_nonneg (S.U (t - 1) ω - S.U (t - 1 - 1) ω)
      nlinarith
    have h2R : 2 * (2 / S.R ^ 2) = 4 / S.R ^ 2 := by ring
    linarith

omit [Nonempty ι] [Nonempty κ] in
/-- Orthogonality of the increments of `Z`, with `Z_0 = 0`. -/
theorem E_Z_sq : E S.P (fun ω => S.Z S.T ω ^ 2)
    = ∑ t ∈ Icc 1 S.T, E S.P (fun ω => (S.Z t ω - S.Z (t - 1) ω) ^ 2) := by
  have hm : IsMart S.P S.F S.Z := isMart_of_condE (fun _ => rfl)
  have h := hm.E_norm_sq_sub S.T
  simp only [Real.norm_eq_abs, sq_abs, S.Z_zero, sub_zero] at h
  rw [h, sum_Icc_one]
  simp only [Nat.add_sub_cancel]

/-- **Eq. (Z-var), first inequality.**
`E[Z_T²] ≤ 4T/R² + 96 L² · 2^21 B² + 12 M · 2^17 p² B P_0`. -/
theorem z_var_raw : E S.P (fun ω => S.Z S.T ω ^ 2)
    ≤ 4 * S.T / S.R ^ 2 + 96 * S.L ^ 2 * (2 ^ 21 * S.B ^ 2) + 12 * S.M * (4 * S.CB) := by
  have hM := S.M_pos
  rw [S.E_Z_sq]
  -- per-slot bound and reindexing
  have h1 : ∑ t ∈ Icc 1 S.T, E S.P (fun ω => (S.Z t ω - S.Z (t - 1) ω) ^ 2)
      ≤ ∑ t ∈ Icc 1 S.T, (4 / S.R ^ 2 + 6 * E S.P (fun ω => S.I (t - 1) ω * S.Wt (t - 1) ω)) :=
    sum_le_sum fun t ht => S.z_slot t ht
  have h2 : ∑ t ∈ Icc 1 S.T, (4 / S.R ^ 2 + 6 * E S.P (fun ω => S.I (t - 1) ω * S.Wt (t - 1) ω))
      = 4 * S.T / S.R ^ 2 + 6 * E S.P (fun ω => ∑ s ∈ range S.T, S.I s ω * S.Wt s ω) := by
    rw [sum_add_distrib, sum_const, Nat.card_Icc, ← mul_sum, E_sum, sum_Icc_one]
    simp only [nsmul_eq_mul, add_tsub_cancel_right]
    ring
  -- from `range T` to `Icc 1 T`
  have h3 : E S.P (fun ω => ∑ s ∈ range S.T, S.I s ω * S.Wt s ω)
      ≤ E S.P (fun ω => ∑ s ∈ Icc 1 S.T, S.I s ω * S.Wt s ω) :=
    E_mono S.P fun ω => sum_range_le_Icc S.T (fun s => S.I s ω * S.Wt s ω)
      (by simp only [S.Wt_zero, mul_zero]) (fun s => mul_nonneg (S.I_nonneg s ω) (S.Wt_nonneg s ω))
  -- split into raw energy and the four contraction sums
  set F1 : Ω → ℝ := fun ω => ∑ s ∈ Icc 1 S.T,
    (frobSq (S.U s ω - S.U (s - 1) ω) + frobSq (S.V s ω - S.V (s - 1) ω))
  set F2 : Ω → ℝ := fun ω => ∑ s ∈ Icc 1 S.T, if S.good s ω ∧ Even s then
    sqNorm (J S.η (S.V s ω - S.V (s - 1) ω) *ᵥ ⇑(S.b s ω)) else 0
  set F3 : Ω → ℝ := fun ω => ∑ s ∈ Icc 1 S.T, if S.good s ω ∧ Even s then
    sqNorm ((J S.η (S.V s ω - S.V (s - 1) ω))ᵀ *ᵥ ⇑(S.a s ω)) else 0
  set F4 : Ω → ℝ := fun ω => ∑ s ∈ Icc 1 S.T, if S.good s ω ∧ Odd s then
    sqNorm (J S.η (S.U s ω - S.U (s - 1) ω) *ᵥ ⇑(S.v s ω)) else 0
  set F5 : Ω → ℝ := fun ω => ∑ s ∈ Icc 1 S.T, if S.good s ω ∧ Odd s then
    sqNorm ((J S.η (S.U s ω - S.U (s - 1) ω))ᵀ *ᵥ ⇑(S.u s ω)) else 0
  have h4 : E S.P (fun ω => ∑ s ∈ Icc 1 S.T, S.I s ω * S.Wt s ω)
      ≤ E S.P (fun ω => 16 * S.L ^ 2 * F1 ω + 2 * S.M * (F2 ω + F3 ω + F4 ω + F5 ω)) := by
    refine E_mono S.P fun ω => ?_
    simp only [F1, F2, F3, F4, F5, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have he1 := frobSq_nonneg (S.U s ω - S.U (s - 1) ω)
    have he2 := frobSq_nonneg (S.V s ω - S.V (s - 1) ω)
    by_cases hg : S.good s ω
    · rcases Nat.even_or_odd s with hev | hodd
      · have hno : ¬ Odd s := Nat.not_odd_iff_even.2 hev
        simp only [I, Wt, hg, hev, hno, true_and, ite_true, ite_false, one_mul]
        linarith
      · have hne : ¬ Even s := Nat.not_even_iff_odd.2 hodd
        simp only [I, Wt, hg, hne, hodd, true_and, ite_true, ite_false, one_mul]
        linarith
    · simp only [I, hg, false_and, ite_false, zero_mul]
      have : 0 ≤ S.L ^ 2 := sq_nonneg _
      nlinarith
  have h5 : E S.P (fun ω => 16 * S.L ^ 2 * F1 ω + 2 * S.M * (F2 ω + F3 ω + F4 ω + F5 ω))
      = 16 * S.L ^ 2 * E S.P F1 + 2 * S.M * (E S.P F2 + E S.P F3 + E S.P F4 + E S.P F5) := by
    rw [E_add, E_mul_left, E_mul_left, E_add, E_add, E_add]
  have hF1 : E S.P F1 ≤ 2 ^ 21 * S.B ^ 2 := S.raw_energy
  have hF2 : E S.P F2 ≤ S.CB := S.contract_1
  have hF3 : E S.P F3 ≤ S.CB := S.contract_2
  have hF4 : E S.P F4 ≤ S.CB := S.contract_3
  have hF5 : E S.P F5 ≤ S.CB := S.contract_4
  have hL2 : 0 ≤ S.L ^ 2 := sq_nonneg _
  have hfin : E S.P (fun ω => ∑ s ∈ range S.T, S.I s ω * S.Wt s ω)
      ≤ 16 * S.L ^ 2 * (2 ^ 21 * S.B ^ 2) + 2 * S.M * (4 * S.CB) := by
    refine h3.trans (h4.trans (h5 ▸ ?_))
    nlinarith
  calc ∑ t ∈ Icc 1 S.T, E S.P (fun ω => (S.Z t ω - S.Z (t - 1) ω) ^ 2)
      ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := by nlinarith

omit [Nonempty ι] [Nonempty κ] in
theorem T_le_R : (S.T : ℝ) ≤ S.R := by
  simp only [T, R, Rp, r]; push_cast
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **Eq. (Z-var).** `E[Z_T²] ≤ 2^42 p⁴ ℓ² M² B²`. -/
theorem z_var : E S.P (fun ω => S.Z S.T ω ^ 2)
    ≤ 2 ^ 42 * (S.p : ℝ) ^ 4 * (S.ell : ℝ) ^ 2 * S.M ^ 2 * S.B ^ 2 := by
  have h := S.z_var_raw
  have hR1 := S.one_le_R
  have hTR := S.T_le_R
  have hT0 : (0 : ℝ) ≤ S.T := by positivity
  have hTR2 : 4 * (S.T : ℝ) / S.R ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hM1 : 1 ≤ S.M := MP_ge_one S.r S.one_le_r
  have hB1 := S.one_le_B
  have hp1 : (1 : ℝ) ≤ S.p := by exact_mod_cast (show 1 ≤ S.p by have := S.two_le_p; omega)
  have hl1 : (1 : ℝ) ≤ S.ell := by exact_mod_cast S.one_le_ell
  set X : ℝ := S.M ^ 2 * S.B ^ 2
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ hB1)
  have hY : X ≤ (S.p : ℝ) ^ 4 * (S.ell : ℝ) ^ 2 * X := by
    have : (1 : ℝ) ≤ (S.p : ℝ) ^ 4 * (S.ell : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) (one_le_pow₀ hl1)
    nlinarith
  have hL : S.L = 8 * S.M := rfl
  have e2 : 96 * S.L ^ 2 * (2 ^ 21 * S.B ^ 2) = 3 * 2 ^ 32 * X := by rw [hL]; ring
  have e3 : 12 * S.M * (4 * S.CB) = 3 * 2 ^ 35 * ((S.p : ℝ) ^ 4 * (S.ell : ℝ) ^ 2 * X) := by
    simp only [CB, P0, X]; ring
  have e4 : 2 ^ 42 * (S.p : ℝ) ^ 4 * (S.ell : ℝ) ^ 2 * S.M ^ 2 * S.B ^ 2
      = 2 ^ 42 * ((S.p : ℝ) ^ 4 * (S.ell : ℝ) ^ 2 * X) := by simp only [X]; ring
  rw [e2, e3] at h
  rw [e4]
  nlinarith

/-- `E|Z_T| ≤ 2^21 p² ℓ M B` (square root of eq. (Z-var)). -/
theorem E_abs_Z : E S.P (fun ω => |S.Z S.T ω|)
    ≤ 2 ^ 21 * (S.p : ℝ) ^ 2 * (S.ell : ℝ) * S.M * S.B := by
  have hc : 0 ≤ 2 ^ 21 * (S.p : ℝ) ^ 2 * (S.ell : ℝ) * S.M * S.B := by
    have := S.M_pos; have := S.B_pos; positivity
  refine (E_abs_le_mom S.P (by norm_num : 1 ≤ 2) _).trans ?_
  rw [mom_le_iff S.P (by norm_num) _ hc]
  simp only [sq_abs]
  refine S.z_var.trans (le_of_eq ?_)
  ring

end RefinedRun

/-! ## Part 9. The constant chain at `k = 2` -/

namespace RefinedRun

variable {Ω : Type} [Fintype Ω] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] (S : RefinedRun Ω ι κ)

theorem abs_K_le (ω : Ω) : |S.K ω| ≤ S.R ^ 4 := by
  have hR := S.one_le_R
  have h1 := abs_frobInner_le (vecMulVec ⇑(S.XA ω) ⇑(S.XD ω))
    (J S.η (vecMulVec ⇑(S.YA ω) ⇑(S.YD ω)))
  rw [frobSq_J S.sign_η, frobSq_vecMulVec, frobSq_vecMulVec, sqNorm_eq, sqNorm_eq, sqNorm_eq,
    sqNorm_eq] at h1
  have b1 := pow_le_pow_left₀ (norm_nonneg _) (S.norm_XA ω) 2
  have b2 := pow_le_pow_left₀ (norm_nonneg _) (S.norm_XD ω) 2
  have b3 := pow_le_pow_left₀ (norm_nonneg _) (S.norm_YA ω) 2
  have b4 := pow_le_pow_left₀ (norm_nonneg _) (S.norm_YD ω) 2
  have hprod : ‖S.XA ω‖ ^ 2 * ‖S.XD ω‖ ^ 2 * (‖S.YA ω‖ ^ 2 * ‖S.YD ω‖ ^ 2) ≤ (S.R ^ 4) ^ 2 := by
    have := mul_le_mul (mul_le_mul b1 b2 (by positivity) (by positivity))
      (mul_le_mul b3 b4 (by positivity) (by positivity)) (by positivity) (by positivity)
    simp only [R] at *
    nlinarith
  have hK2 : |S.K ω| ^ 2 ≤ (S.R ^ 4) ^ 2 := by rw [sq_abs]; exact h1.trans hprod
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 hK2

/-- **Eq. (output-err)** for the run: `|E[C K]| ≤ E|Z_T| + 1`, from `Cleanup.output_err_one`. -/
theorem output_err_run : |E S.P (fun ω => S.Cout ω * S.K ω)|
    ≤ E S.P (fun ω => |S.Z S.T ω|) + 1 := by
  have hd : 2 * (S.d : ℝ) ≤ Rp S.r := by
    have h1 : (2 * S.d : ℝ) ≤ (S.T : ℝ) := by exact_mod_cast S.two_d_le_T
    exact h1.trans S.T_le_R
  exact output_err_one S.P (S.F.σ S.T) S.Cout S.Cref S.K S.Cout_le S.Cref_le S.Cref_meas
    S.abs_K_le (fun ω => ¬ S.good S.T ω) S.mis S.diff S.stop_prob S.mis_prob
    (output_param S.d S.r S.one_le_r hd)

/-- The parameter identity at `k = 2`: `s² · 2^21 p² ℓ M B = 2^99 d ℓ⁹` with `s = 256`. -/
theorem params_k2 : (256 : ℝ) ^ 2 * (2 ^ 21 * (S.p : ℝ) ^ 2 * (S.ell : ℝ) * S.M * S.B)
    = 2 ^ 99 * (S.d : ℝ) * (S.ell : ℝ) ^ 9 := by
  simp only [p, pP, M, MP, B, BP, r]
  push_cast
  ring

/-- **Theorem 1 at `k = 2`, restricted sum, paper form.** If the restricted signed sum equals
`s² E[C K]` with `s = 256` (Section 2, `s = 256 (2B)^{(k-2)/2}`), then
`|sum| ≤ s² (2^21 p² ℓ M B + 1)`. -/
theorem restricted_sum_le_paper (Ssum : ℝ)
    (hS : Ssum = 256 ^ 2 * E S.P (fun ω => S.Cout ω * S.K ω)) :
    |Ssum| ≤ 256 ^ 2 * (2 ^ 21 * (S.p : ℝ) ^ 2 * (S.ell : ℝ) * S.M * S.B + 1) := by
  rw [hS, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 256 ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hK : ∀ ω, S.K ω = 0 := fun ω => by simp [K, frobInner]
    simp only [hK, mul_zero]
    rw [E_zero, abs_zero]
    have := S.M_pos; have := S.B_pos; positivity
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hK : ∀ ω, S.K ω = 0 := fun ω => by simp [K, frobInner]
    simp only [hK, mul_zero]
    rw [E_zero, abs_zero]
    have := S.M_pos; have := S.B_pos; positivity
  have := S.E_abs_Z
  linarith [S.output_err_run]

/-- **Theorem 1 at `k = 2`, restricted sum.** `|sum| ≤ 2^101 d ℓ⁹`. -/
theorem restricted_sum_le (Ssum : ℝ)
    (hS : Ssum = 256 ^ 2 * E S.P (fun ω => S.Cout ω * S.K ω)) :
    |Ssum| ≤ 2 ^ 101 * (S.d : ℝ) * (S.ell : ℝ) ^ 9 := by
  have h := S.restricted_sum_le_paper Ssum hS
  rw [mul_add, S.params_k2] at h
  have hd : (1 : ℝ) ≤ S.d := by exact_mod_cast S.one_le_d
  have hl : (1 : ℝ) ≤ (S.ell : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast S.one_le_ell)
  have : (1 : ℝ) ≤ (S.d : ℝ) * (S.ell : ℝ) ^ 9 := one_le_mul_of_one_le_of_one_le hd hl
  nlinarith

/-- **Eq. (level2).** With the partition step of Section 2 (`L_{1,2}(h) ≤ 4 |sum|`, to be
supplied with the signed-sum identity by the protocol layer): `L_{1,2}(h) ≤ 2^103 d ℓ⁹`. -/
theorem level_two (L12 Ssum : ℝ) (hpart : L12 ≤ 4 * |Ssum|)
    (hS : Ssum = 256 ^ 2 * E S.P (fun ω => S.Cout ω * S.K ω)) :
    L12 ≤ 2 ^ 103 * (S.d : ℝ) * (S.ell : ℝ) ^ 9 := by
  have := S.restricted_sum_le Ssum hS
  nlinarith

end RefinedRun

end XorFG.Assembly

#print axioms XorFG.Assembly.side_var
#print axioms XorFG.Assembly.generic_slot
#print axioms XorFG.Assembly.RefinedRun.c_energy
#print axioms XorFG.Assembly.RefinedRun.raw_energy
#print axioms XorFG.Assembly.RefinedRun.contract_1
#print axioms XorFG.Assembly.RefinedRun.contract_2
#print axioms XorFG.Assembly.RefinedRun.contract_3
#print axioms XorFG.Assembly.RefinedRun.contract_4
#print axioms XorFG.Assembly.RefinedRun.z_slot
#print axioms XorFG.Assembly.RefinedRun.z_var_raw
#print axioms XorFG.Assembly.RefinedRun.z_var
#print axioms XorFG.Assembly.RefinedRun.output_err_run
#print axioms XorFG.Assembly.RefinedRun.restricted_sum_le_paper
#print axioms XorFG.Assembly.RefinedRun.restricted_sum_le
#print axioms XorFG.Assembly.RefinedRun.level_two
