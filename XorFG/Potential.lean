import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Clipped convex potential: algebraic core of Lemma 3.2 (Correia, "Fourier growth of XOR fibers")

Section 3.2 of the preprint defines, for a matrix `C₀`,
`Φ(C₀) = max_{‖G‖_op ≤ L} (2⟪G, C₀⟫ - ‖G‖²)` (Frobenius inner product and norm),
and uses: `Φ ≥ 0`; `Φ(C₀) = ‖C₀‖²` with maximizer `G₀ = C₀` when `‖C₀‖_op ≤ L`; the Bregman
remainder `Φ(C₀') - Φ(C₀) - 2⟪G₀, C₀' - C₀⟫` is `≥ 0` and equals `‖C₀' - C₀‖²` when both matrices
are in the ball; the drift absorption `2|⟪G₀, m wᵀ⟫|/L ≤ ‖m‖² + ‖w‖²`; and the drift identity
`E[ΔC₀] = -E[m wᵀ]`.

## Choices made

* Part 1 is stated for an arbitrary real inner product space `X` and an arbitrary set `K ⊆ X`.
  The potential is the supremum `clippedPot K C = ⨆ G : K, (2⟪G, C⟫ - ‖G‖²)`.
  No boundedness hypothesis is needed: `2⟪G, C⟫ - ‖G‖² = ‖C‖² - ‖G - C‖² ≤ ‖C‖²` for all `G`.
  Nonnegativity needs `0 ∈ K`.
* A maximizer is a hypothesis `IsPotMaximizer K C G₀` (`G₀ ∈ K` and `Φ(C) = 2⟪G₀,C⟫ - ‖G₀‖²`).
  Existence is proved for compact nonempty `K`, uniqueness for convex `K`.
* Part 2 specialises to `X = EuclideanSpace ℝ (p × q)` via `toFrob`, whose inner product is the
  Frobenius inner product, with `K = opBall L` the image of the spectral-norm ball
  (Mathlib's `Matrix.Norms.L2Operator` norm). There `opBall L` is compact and convex.
* Part 3 (drift identity) is purely algebraic. The weighted-average form holds for arbitrary
  real weights; nonnegativity and normalisation of the weights are not needed for it.
* Part 4 assembles Parts 1–3 into the one-pair drift inequality
  `E[ΔF] ≥ E[‖m‖² + ‖w‖² + D/L]`, which only uses nonnegative weights.
-/

noncomputable section

open scoped RealInnerProductSpace
open Finset Matrix

namespace XorFG.Potential

/-! ## Part 1. The abstract clipped potential -/

section Abstract

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The objective `2⟪G, C⟫ - ‖G‖²`. -/
def potObj (C G : X) : ℝ := 2 * ⟪G, C⟫ - ‖G‖ ^ 2

/-- Completing the square: `2⟪G, C⟫ - ‖G‖² = ‖C‖² - ‖G - C‖²`. -/
theorem potObj_eq (C G : X) : potObj C G = ‖C‖ ^ 2 - ‖G - C‖ ^ 2 := by
  unfold potObj; rw [norm_sub_sq_real]; ring

theorem potObj_le (C G : X) : potObj C G ≤ ‖C‖ ^ 2 := by
  rw [potObj_eq]; linarith [sq_nonneg ‖G - C‖]

@[simp] theorem potObj_zero (C : X) : potObj C 0 = 0 := by simp [potObj]

theorem potObj_self (C : X) : potObj C C = ‖C‖ ^ 2 := by simp [potObj_eq]

/-- The clipped potential `Φ_K(C) = sup_{G ∈ K} (2⟪G, C⟫ - ‖G‖²)`. -/
def clippedPot (K : Set X) (C : X) : ℝ := ⨆ G : K, potObj C (G : X)

theorem bddAbove_potObj (K : Set X) (C : X) :
    BddAbove (Set.range fun G : K => potObj C (G : X)) :=
  ⟨‖C‖ ^ 2, by rintro _ ⟨G, rfl⟩; exact potObj_le C G⟩

theorem potObj_le_clippedPot {K : Set X} {G : X} (hG : G ∈ K) (C : X) :
    potObj C G ≤ clippedPot K C :=
  le_ciSup (f := fun G : K => potObj C (G : X)) (bddAbove_potObj K C) ⟨G, hG⟩

theorem clippedPot_le_norm_sq {K : Set X} (hK : K.Nonempty) (C : X) :
    clippedPot K C ≤ ‖C‖ ^ 2 := by
  have : Nonempty K := hK.to_subtype
  exact ciSup_le fun G => potObj_le C G

/-- `Φ_K(C) ≥ 0` when `0 ∈ K` (test `G = 0`). -/
theorem clippedPot_nonneg {K : Set X} (h0 : (0 : X) ∈ K) (C : X) : 0 ≤ clippedPot K C := by
  simpa using potObj_le_clippedPot h0 C

/-- `Φ_K(C) = ‖C‖²` when `C ∈ K`. -/
theorem clippedPot_of_mem {K : Set X} {C : X} (hC : C ∈ K) : clippedPot K C = ‖C‖ ^ 2 :=
  le_antisymm (clippedPot_le_norm_sq ⟨C, hC⟩ C)
    (by simpa [potObj_self] using potObj_le_clippedPot hC C)

/-- `G₀` attains the supremum defining `Φ_K(C)`. -/
def IsPotMaximizer (K : Set X) (C G₀ : X) : Prop :=
  G₀ ∈ K ∧ clippedPot K C = potObj C G₀

theorem isPotMaximizer_iff {K : Set X} {C G₀ : X} (hG₀ : G₀ ∈ K) :
    IsPotMaximizer K C G₀ ↔ ∀ G ∈ K, potObj C G ≤ potObj C G₀ := by
  constructor
  · rintro ⟨-, h⟩ G hG
    rw [← h]; exact potObj_le_clippedPot hG C
  · intro h
    refine ⟨hG₀, le_antisymm ?_ (potObj_le_clippedPot hG₀ C)⟩
    have : Nonempty K := ⟨⟨G₀, hG₀⟩⟩
    exact ciSup_le fun G => h G G.2

/-- If `C ∈ K` then `C` is a maximizer. -/
theorem isPotMaximizer_self {K : Set X} {C : X} (hC : C ∈ K) : IsPotMaximizer K C C :=
  ⟨hC, by rw [clippedPot_of_mem hC, potObj_self]⟩

/-- If `C ∈ K` then `C` is the only maximizer. -/
theorem IsPotMaximizer.eq_of_mem {K : Set X} {C G₀ : X} (h : IsPotMaximizer K C G₀)
    (hC : C ∈ K) : G₀ = C := by
  have h1 := h.2
  rw [clippedPot_of_mem hC, potObj_eq] at h1
  have h2 : ‖G₀ - C‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))

/-- Existence of a maximizer for compact nonempty `K`. -/
theorem exists_isPotMaximizer {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) (C : X) :
    ∃ G₀, IsPotMaximizer K C G₀ := by
  have hcont : Continuous fun G : X => potObj C G := by unfold potObj; fun_prop
  obtain ⟨G₀, hG₀, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  exact ⟨G₀, (isPotMaximizer_iff hG₀).2 fun G hG => isMaxOn_iff.mp hmax G hG⟩

/-- Uniqueness of the maximizer for convex `K` (strict concavity). -/
theorem IsPotMaximizer.unique {K : Set X} (hK : Convex ℝ K) {C G₁ G₂ : X}
    (h₁ : IsPotMaximizer K C G₁) (h₂ : IsPotMaximizer K C G₂) : G₁ = G₂ := by
  have hM : (1 / 2 : ℝ) • G₁ + (1 / 2 : ℝ) • G₂ ∈ K :=
    hK h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hle := potObj_le_clippedPot hM C
  have e1 := h₁.2
  have e2 := h₂.2
  rw [potObj_eq] at hle e1 e2
  have hmid : (1 / 2 : ℝ) • G₁ + (1 / 2 : ℝ) • G₂ - C = (1 / 2 : ℝ) • ((G₁ - C) + (G₂ - C)) := by
    module
  rw [hmid, norm_smul, mul_pow] at hle
  have hpar := parallelogram_law_with_norm ℝ (G₁ - C) (G₂ - C)
  have hdiff : (G₁ - C) - (G₂ - C) = G₁ - G₂ := by abel
  rw [hdiff] at hpar
  have hhalf : ‖(1 / 2 : ℝ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [hhalf] at hle
  have h3 : ‖G₁ - G₂‖ ^ 2 ≤ 0 := by nlinarith
  have h4 : ‖G₁ - G₂‖ = 0 := by nlinarith [norm_nonneg (G₁ - G₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h4)

/-- The Bregman remainder `Φ(C') - Φ(C) - 2⟪G₀, C' - C⟫`. -/
def bregman (K : Set X) (C C' G₀ : X) : ℝ :=
  clippedPot K C' - clippedPot K C - 2 * ⟪G₀, C' - C⟫

/-- The Bregman remainder is nonnegative when `G₀` attains `Φ(C)` (test `G₀` in `Φ(C')`). -/
theorem bregman_nonneg {K : Set X} {C G₀ : X} (h : IsPotMaximizer K C G₀) (C' : X) :
    0 ≤ bregman K C C' G₀ := by
  have h1 := potObj_le_clippedPot h.1 C'
  unfold bregman
  rw [h.2]
  unfold potObj at *
  rw [inner_sub_right]
  linarith

/-- The Bregman remainder equals `‖C' - C‖²` when `C, C' ∈ K`. -/
theorem bregman_eq_of_mem {K : Set X} {C C' G₀ : X} (h : IsPotMaximizer K C G₀)
    (hC : C ∈ K) (hC' : C' ∈ K) : bregman K C C' G₀ = ‖C' - C‖ ^ 2 := by
  obtain rfl := h.eq_of_mem hC
  unfold bregman
  rw [clippedPot_of_mem hC, clippedPot_of_mem hC', norm_sub_sq_real, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm]
  ring

end Abstract

/-! ## Part 2. Drift absorption -/

section Absorption

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]

/-- Core inequality: if `‖y‖ ≤ L ‖w‖` and `L > 0` then `2|⟪x, y⟫|/L ≤ ‖x‖² + ‖w‖²`. -/
theorem two_abs_inner_div_le (x y : E) (w : F) {L : ℝ} (hL : 0 < L) (hy : ‖y‖ ≤ L * ‖w‖) :
    2 * |⟪x, y⟫| / L ≤ ‖x‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [div_le_iff₀ hL]
  have h1 := abs_real_inner_le_norm x y
  have h2 : ‖x‖ * ‖y‖ ≤ ‖x‖ * (L * ‖w‖) := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  nlinarith [mul_nonneg hL.le (sq_nonneg (‖x‖ - ‖w‖))]

/-- Abstract drift absorption: for a bounded operator `G : F → E` with `‖G‖ ≤ L`,
`2|⟪m, G w⟫|/L ≤ ‖m‖² + ‖w‖²`. -/
theorem drift_absorption_clm [InnerProductSpace ℝ F] (G : F →L[ℝ] E) {L : ℝ} (hL : 0 < L)
    (hG : ‖G‖ ≤ L) (m : E) (w : F) :
    2 * |⟪m, G w⟫| / L ≤ ‖m‖ ^ 2 + ‖w‖ ^ 2 :=
  two_abs_inner_div_le m (G w) w hL
    ((G.le_opNorm w).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _)))

end Absorption

section Matrices

set_option linter.unusedSectionVars false

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]

/-- Frobenius inner product `⟪A, B⟫_F = Σ_{i,j} A_{ij} B_{ij}`. -/
def frobInner (A B : Matrix p q ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- `⟪G, m wᵀ⟫_F = ⟪m, G w⟫`. -/
theorem frobInner_vecMulVec (G : Matrix p q ℝ) (m : p → ℝ) (w : q → ℝ) :
    frobInner G (vecMulVec m w) = m ⬝ᵥ (G *ᵥ w) := by
  simp only [frobInner, vecMulVec_apply, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Flattening a matrix into `EuclideanSpace ℝ (p × q)`; its inner product is Frobenius. -/
def toFrob (A : Matrix p q ℝ) : EuclideanSpace ℝ (p × q) :=
  WithLp.toLp 2 (fun ij : p × q => A ij.1 ij.2)

theorem toFrob_apply (A : Matrix p q ℝ) (ij : p × q) : toFrob A ij = A ij.1 ij.2 := rfl

theorem inner_toFrob (A B : Matrix p q ℝ) : ⟪toFrob A, toFrob B⟫ = frobInner A B := by
  rw [toFrob, toFrob, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial, frobInner, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem norm_toFrob_sq (A : Matrix p q ℝ) : ‖toFrob A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toFrob, frobInner]
  simp only [sq]

theorem toFrob_zero : toFrob (0 : Matrix p q ℝ) = 0 := rfl

theorem toFrob_add (A B : Matrix p q ℝ) : toFrob (A + B) = toFrob A + toFrob B := rfl

theorem toFrob_sub (A B : Matrix p q ℝ) : toFrob (A - B) = toFrob A - toFrob B := rfl

theorem toFrob_smul (c : ℝ) (A : Matrix p q ℝ) : toFrob (c • A) = c • toFrob A := rfl

/-- `toFrob` as a linear map. -/
def toFrobₗ : Matrix p q ℝ →ₗ[ℝ] EuclideanSpace ℝ (p × q) :=
  { toFun := toFrob, map_add' := toFrob_add, map_smul' := toFrob_smul }

theorem toFrobₗ_apply (A : Matrix p q ℝ) : toFrobₗ A = toFrob A := rfl

theorem toFrob_injective : Function.Injective (toFrob : Matrix p q ℝ → _) := by
  intro A B h
  ext i j
  have := congrArg (fun x : EuclideanSpace ℝ (p × q) => x (i, j)) h
  simpa [toFrob_apply] using this

open scoped Matrix.Norms.L2Operator

/-- The spectral-norm ball `{‖G‖_op ≤ L}`, flattened into Frobenius space. -/
def opBall (p q : Type*) [Fintype p] [Fintype q] [DecidableEq q] (L : ℝ) : Set (EuclideanSpace ℝ (p × q)) :=
  toFrob '' {G : Matrix p q ℝ | ‖G‖ ≤ L}

theorem toFrob_mem_opBall {L : ℝ} {C : Matrix p q ℝ} (hC : ‖C‖ ≤ L) :
    toFrob C ∈ opBall p q L := ⟨C, hC, rfl⟩

theorem zero_mem_opBall {L : ℝ} (hL : 0 ≤ L) : (0 : EuclideanSpace ℝ (p × q)) ∈ opBall p q L :=
  ⟨0, by simpa using hL, toFrob_zero⟩

theorem mem_opBall_iff {L : ℝ} {C : Matrix p q ℝ} : toFrob C ∈ opBall p q L ↔ ‖C‖ ≤ L := by
  constructor
  · rintro ⟨G, hG, hGC⟩
    rwa [← toFrob_injective hGC]
  · exact toFrob_mem_opBall

theorem convex_opBall (L : ℝ) : Convex ℝ (opBall p q L) := by
  have hc : Convex ℝ {G : Matrix p q ℝ | ‖G‖ ≤ L} := by
    simpa [Metric.closedBall, dist_zero_right] using convex_closedBall (0 : Matrix p q ℝ) L
  exact hc.linear_image toFrobₗ

theorem isCompact_opBall (L : ℝ) : IsCompact (opBall p q L) := by
  have hc : IsCompact {G : Matrix p q ℝ | ‖G‖ ≤ L} := by
    simpa [Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : Matrix p q ℝ) L
  have hcont : Continuous (toFrob : Matrix p q ℝ → EuclideanSpace ℝ (p × q)) := by
    unfold toFrob
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1))
  exact hc.image hcont

/-- The paper's `Φ(C₀) = max_{‖G‖_op ≤ L} (2⟪G, C₀⟫_F - ‖G‖_F²)`. -/
def matPot (L : ℝ) (C : Matrix p q ℝ) : ℝ := clippedPot (opBall p q L) (toFrob C)

theorem matPot_nonneg {L : ℝ} (hL : 0 ≤ L) (C : Matrix p q ℝ) : 0 ≤ matPot L C :=
  clippedPot_nonneg (zero_mem_opBall hL) _

theorem matPot_of_opNorm_le {L : ℝ} {C : Matrix p q ℝ} (hC : ‖C‖ ≤ L) :
    matPot L C = ∑ i, ∑ j, C i j ^ 2 := by
  rw [matPot, clippedPot_of_mem (toFrob_mem_opBall hC), norm_toFrob_sq]

/-- The maximizer `G₀` exists, is unique, and is a matrix of operator norm `≤ L`. -/
theorem matPot_exists_unique_maximizer {L : ℝ} (hL : 0 ≤ L) (C : Matrix p q ℝ) :
    ∃ G₀ : Matrix p q ℝ, ‖G₀‖ ≤ L ∧ IsPotMaximizer (opBall p q L) (toFrob C) (toFrob G₀) ∧
      ∀ G : EuclideanSpace ℝ (p × q), IsPotMaximizer (opBall p q L) (toFrob C) G →
        G = toFrob G₀ := by
  obtain ⟨G, hG⟩ := exists_isPotMaximizer (isCompact_opBall L) ⟨0, zero_mem_opBall hL⟩
    (toFrob C)
  obtain ⟨G₀, hG₀, rfl⟩ := hG.1
  exact ⟨G₀, hG₀, hG, fun G' hG' => hG'.unique (convex_opBall L) hG⟩

/-- Matrix Bregman remainder `Φ(C') - Φ(C) - 2⟪G₀, C' - C⟫_F ≥ 0`. -/
theorem matBregman_nonneg {L : ℝ} {C G₀ : Matrix p q ℝ}
    (h : IsPotMaximizer (opBall p q L) (toFrob C) (toFrob G₀)) (C' : Matrix p q ℝ) :
    0 ≤ matPot L C' - matPot L C - 2 * frobInner G₀ (C' - C) := by
  have := bregman_nonneg h (toFrob C')
  rwa [bregman, ← toFrob_sub, inner_toFrob] at this

/-- Matrix Bregman remainder equals `‖C' - C‖_F²` when both are in the operator-norm ball. -/
theorem matBregman_eq {L : ℝ} {C C' G₀ : Matrix p q ℝ}
    (h : IsPotMaximizer (opBall p q L) (toFrob C) (toFrob G₀)) (hC : ‖C‖ ≤ L) (hC' : ‖C'‖ ≤ L) :
    matPot L C' - matPot L C - 2 * frobInner G₀ (C' - C) = ∑ i, ∑ j, (C' - C) i j ^ 2 := by
  have := bregman_eq_of_mem h (toFrob_mem_opBall hC) (toFrob_mem_opBall hC')
  rwa [bregman, ← toFrob_sub, inner_toFrob, norm_toFrob_sq] at this

/-- Item 2, matrix form: if `‖G‖_op ≤ L` and `L > 0` then
`2|⟪G, m wᵀ⟫_F|/L ≤ ‖m‖² + ‖w‖²`. -/
theorem matrix_drift_absorption (G : Matrix p q ℝ) {L : ℝ} (hL : 0 < L) (hG : ‖G‖ ≤ L)
    (m : p → ℝ) (w : q → ℝ) :
    2 * |frobInner G (vecMulVec m w)| / L ≤ ∑ i, m i ^ 2 + ∑ j, w j ^ 2 := by
  have hdot : frobInner G (vecMulVec m w)
      = ⟪(WithLp.toLp 2 m : EuclideanSpace ℝ p), WithLp.toLp 2 (G *ᵥ w)⟫ := by
    rw [frobInner_vecMulVec, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have key := two_abs_inner_div_le (WithLp.toLp 2 m : EuclideanSpace ℝ p)
    (WithLp.toLp 2 (G *ᵥ w) : EuclideanSpace ℝ p) (WithLp.toLp 2 w : EuclideanSpace ℝ q) hL
    ((G.l2_opNorm_mulVec w).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _)))
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at key
  rw [hdot]
  simpa using key

end Matrices

/-! ## Part 3. The drift identity -/

section DriftIdentity

set_option linter.unusedSectionVars false

variable {p q : Type*} {α : Type*} [CommRing α]

/-- Item 3: with `U = C₀ + a bᵀ`, `U' = C₀' + a' b'ᵀ`, `a' = a + m`, `b' = b + w`,
`ΔC₀ = (U' - U) - (a wᵀ + m bᵀ + m wᵀ)`. -/
theorem drift_identity (C₀ C₀' : Matrix p q α) (a m : p → α) (b w : q → α) :
    C₀' - C₀ = ((C₀' + vecMulVec (a + m) (b + w)) - (C₀ + vecMulVec a b))
      - (vecMulVec a w + vecMulVec m b + vecMulVec m w) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.add_apply]
  ring

variable [Fintype p] [Fintype q]

/-- Item 3, averaged form. Children `ω ∈ s` carry `C₀' ω`, `a' ω = a + m ω`, `b' ω = b + w ω`
and weights `ρ ω`. If `Σ ρ (U' - U) = 0`, `Σ ρ m = 0` and `Σ ρ w = 0`, then
`Σ ρ ΔC₀ = - Σ ρ m wᵀ`. No sign or normalisation condition on `ρ` is used. -/
theorem expected_drift {Ω : Type*} (s : Finset Ω) (ρ : Ω → ℝ) (C₀ : Matrix p q ℝ)
    (a : p → ℝ) (b : q → ℝ) (C₀' : Ω → Matrix p q ℝ) (a' : Ω → p → ℝ) (b' : Ω → q → ℝ)
    (hU : ∑ ω ∈ s, ρ ω • ((C₀' ω + vecMulVec (a' ω) (b' ω)) - (C₀ + vecMulVec a b)) = 0)
    (hm : ∑ ω ∈ s, ρ ω • (a' ω - a) = 0) (hw : ∑ ω ∈ s, ρ ω • (b' ω - b) = 0) :
    ∑ ω ∈ s, ρ ω • (C₀' ω - C₀) = -∑ ω ∈ s, ρ ω • vecMulVec (a' ω - a) (b' ω - b) := by
  ext i j
  have h1 := congrFun (congrFun hU i) j
  have h2 := congrFun hm i
  have h3 := congrFun hw j
  simp only [Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, Pi.smul_apply,
    Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.zero_apply, Pi.zero_apply] at h1 h2 h3
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
    vecMulVec_apply, Pi.sub_apply, smul_eq_mul]
  have hpt : ∀ ω ∈ s, ρ ω * (C₀' ω i j - C₀ i j)
      = ρ ω * (C₀' ω i j + a' ω i * b' ω j - (C₀ i j + a i * b j))
        - a i * (ρ ω * (b' ω j - b j)) - b j * (ρ ω * (a' ω i - a i))
        - ρ ω * ((a' ω i - a i) * (b' ω j - b j)) := fun ω _ => by ring
  rw [sum_congr rfl hpt, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, h1, h2, h3]
  ring

end DriftIdentity

/-! ## Part 4. One-pair drift of the combined potential (eq. (F-drift), second claim) -/

section PairDrift

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The one-pair part of `F`: `Φ(C)/L + 2‖a‖² + 2‖b‖²`. -/
def pairPot (K : Set X) (L : ℝ) (C : X) (a : Y) (b : Z) : ℝ :=
  clippedPot K C / L + 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2

/-- Abstract form of the second claim of (F-drift) for one pair `(C₀, a, b)`.
`R ω ∈ X` plays the role of `m wᵀ`. Hypotheses: nonnegative weights, `Σ ρ ΔC₀ = -Σ ρ R`
(Part 3), `Σ ρ m = Σ ρ w = 0`, and the pointwise absorption `2|⟪G₀, R⟫|/L ≤ ‖m‖² + ‖w‖²`
(Part 2). Conclusion: `Σ ρ ΔF ≥ Σ ρ (‖m‖² + ‖w‖² + D/L)` with `D` the Bregman remainder. -/
theorem pair_drift {Ω : Type*} (s : Finset Ω) (ρ : Ω → ℝ) (hρ : ∀ ω ∈ s, 0 ≤ ρ ω)
    (K : Set X) {L : ℝ} (hL : 0 < L) (C₀ G₀ : X) (a : Y) (b : Z)
    (C₀' : Ω → X) (m : Ω → Y) (w : Ω → Z) (R : Ω → X)
    (hC : ∑ ω ∈ s, ρ ω • (C₀' ω - C₀) = -∑ ω ∈ s, ρ ω • R ω)
    (hm : ∑ ω ∈ s, ρ ω • m ω = 0) (hw : ∑ ω ∈ s, ρ ω • w ω = 0)
    (habs : ∀ ω ∈ s, 2 * |⟪G₀, R ω⟫| / L ≤ ‖m ω‖ ^ 2 + ‖w ω‖ ^ 2) :
    ∑ ω ∈ s, ρ ω * (‖m ω‖ ^ 2 + ‖w ω‖ ^ 2 + bregman K C₀ (C₀' ω) G₀ / L)
      ≤ ∑ ω ∈ s, ρ ω * (pairPot K L (C₀' ω) (a + m ω) (b + w ω) - pairPot K L C₀ a b) := by
  -- scalar consequences of the vector hypotheses
  have hG : ∑ ω ∈ s, ρ ω * ⟪G₀, C₀' ω - C₀⟫ = -∑ ω ∈ s, ρ ω * ⟪G₀, R ω⟫ := by
    have := congrArg (fun x => ⟪G₀, x⟫) hC
    simpa [inner_sum, inner_neg_right, real_inner_smul_right] using this
  have ha : ∑ ω ∈ s, ρ ω * ⟪a, m ω⟫ = 0 := by
    have := congrArg (fun x => ⟪a, x⟫) hm
    simpa [inner_sum, real_inner_smul_right] using this
  have hb : ∑ ω ∈ s, ρ ω * ⟪b, w ω⟫ = 0 := by
    have := congrArg (fun x => ⟪b, x⟫) hw
    simpa [inner_sum, real_inner_smul_right] using this
  -- pointwise absorption in one-sided form
  have habs' : ∀ ω ∈ s, 0 ≤ ρ ω * (‖m ω‖ ^ 2 + ‖w ω‖ ^ 2 - 2 / L * ⟪G₀, R ω⟫) := by
    intro ω hω
    refine mul_nonneg (hρ ω hω) ?_
    have h1 := habs ω hω
    rw [div_le_iff₀ hL] at h1
    have h2 : 2 / L * ⟪G₀, R ω⟫ ≤ ‖m ω‖ ^ 2 + ‖w ω‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      nlinarith [le_abs_self ⟪G₀, R ω⟫]
    linarith
  have hsum := sum_nonneg habs'
  -- pointwise expansion of ΔF
  have hexp : ∀ ω ∈ s,
      ρ ω * (pairPot K L (C₀' ω) (a + m ω) (b + w ω) - pairPot K L C₀ a b)
        - ρ ω * (‖m ω‖ ^ 2 + ‖w ω‖ ^ 2 + bregman K C₀ (C₀' ω) G₀ / L)
      = ρ ω * (‖m ω‖ ^ 2 + ‖w ω‖ ^ 2 - 2 / L * ⟪G₀, R ω⟫)
        + 2 / L * (ρ ω * ⟪G₀, C₀' ω - C₀⟫ + ρ ω * ⟪G₀, R ω⟫)
        + 4 * (ρ ω * ⟪a, m ω⟫) + 4 * (ρ ω * ⟪b, w ω⟫) := by
    intro ω _
    simp only [pairPot, bregman, norm_add_sq_real]
    field_simp
    ring
  have htot : ∑ ω ∈ s, ρ ω * (pairPot K L (C₀' ω) (a + m ω) (b + w ω) - pairPot K L C₀ a b)
      - ∑ ω ∈ s, ρ ω * (‖m ω‖ ^ 2 + ‖w ω‖ ^ 2 + bregman K C₀ (C₀' ω) G₀ / L)
      = ∑ ω ∈ s, ρ ω * (‖m ω‖ ^ 2 + ‖w ω‖ ^ 2 - 2 / L * ⟪G₀, R ω⟫)
        + 2 / L * (∑ ω ∈ s, ρ ω * ⟪G₀, C₀' ω - C₀⟫ + ∑ ω ∈ s, ρ ω * ⟪G₀, R ω⟫)
        + 4 * ∑ ω ∈ s, ρ ω * ⟪a, m ω⟫ + 4 * ∑ ω ∈ s, ρ ω * ⟪b, w ω⟫ := by
    rw [← sum_sub_distrib, sum_congr rfl hexp, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib]
  rw [hG, ha, hb] at htot
  linarith

end PairDrift

/-! ## Part 5. The one-pair drift for matrices (Parts 1–4 combined) -/

section MatrixPairDrift

set_option linter.unusedSectionVars false

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]

open scoped Matrix.Norms.L2Operator

/-- Lemma 3.2, eq. (F-drift), for one pair `(C₀, a, b)` with the operator-norm-clipped potential.
Children `ω ∈ s` with weights `ρ ω ≥ 0` carry `C₀' ω`, `a' ω`, `b' ω`. If the weighted averages
of `U' - U`, `m = a' - a`, `w = b' - b` vanish and `G₀` attains `Φ(C₀)`, then
`E[Φ(C₀')/L + 2‖a'‖² + 2‖b'‖² - (Φ(C₀)/L + 2‖a‖² + 2‖b‖²)] ≥ E[‖m‖² + ‖w‖² + D/L]`. -/
theorem matrix_pair_drift {Ω : Type*} (s : Finset Ω) (ρ : Ω → ℝ) (hρ : ∀ ω ∈ s, 0 ≤ ρ ω)
    {L : ℝ} (hL : 0 < L) (C₀ G₀ : Matrix p q ℝ)
    (hG₀ : IsPotMaximizer (opBall p q L) (toFrob C₀) (toFrob G₀))
    (a : p → ℝ) (b : q → ℝ) (C₀' : Ω → Matrix p q ℝ) (a' : Ω → p → ℝ) (b' : Ω → q → ℝ)
    (hU : ∑ ω ∈ s, ρ ω • ((C₀' ω + vecMulVec (a' ω) (b' ω)) - (C₀ + vecMulVec a b)) = 0)
    (hm : ∑ ω ∈ s, ρ ω • (a' ω - a) = 0) (hw : ∑ ω ∈ s, ρ ω • (b' ω - b) = 0) :
    ∑ ω ∈ s, ρ ω * (‖(WithLp.toLp 2 (a' ω - a) : EuclideanSpace ℝ p)‖ ^ 2
        + ‖(WithLp.toLp 2 (b' ω - b) : EuclideanSpace ℝ q)‖ ^ 2
        + bregman (opBall p q L) (toFrob C₀) (toFrob (C₀' ω)) (toFrob G₀) / L)
      ≤ ∑ ω ∈ s, ρ ω * (pairPot (opBall p q L) L (toFrob (C₀' ω))
            (WithLp.toLp 2 (a' ω) : EuclideanSpace ℝ p) (WithLp.toLp 2 (b' ω) : EuclideanSpace ℝ q)
          - pairPot (opBall p q L) L (toFrob C₀)
            (WithLp.toLp 2 a : EuclideanSpace ℝ p) (WithLp.toLp 2 b : EuclideanSpace ℝ q)) := by
  have hd := expected_drift s ρ C₀ a b C₀' a' b' hU hm hw
  have hC : ∑ ω ∈ s, ρ ω • (toFrob (C₀' ω) - toFrob C₀)
      = -∑ ω ∈ s, ρ ω • toFrob (vecMulVec (a' ω - a) (b' ω - b)) := by
    have := congrArg toFrobₗ hd
    simpa [map_sum, map_neg, map_smul, toFrobₗ_apply, toFrob_sub] using this
  have hm' : ∑ ω ∈ s, ρ ω • (WithLp.toLp 2 (a' ω - a) : EuclideanSpace ℝ p) = 0 := by
    have := congrArg (WithLp.linearEquiv 2 ℝ (p → ℝ)).symm hm
    simpa [map_sum, map_smul] using this
  have hw' : ∑ ω ∈ s, ρ ω • (WithLp.toLp 2 (b' ω - b) : EuclideanSpace ℝ q) = 0 := by
    have := congrArg (WithLp.linearEquiv 2 ℝ (q → ℝ)).symm hw
    simpa [map_sum, map_smul] using this
  have hGL : ‖G₀‖ ≤ L := mem_opBall_iff.mp hG₀.1
  have habs : ∀ ω ∈ s, 2 * |⟪toFrob G₀, toFrob (vecMulVec (a' ω - a) (b' ω - b))⟫| / L
      ≤ ‖(WithLp.toLp 2 (a' ω - a) : EuclideanSpace ℝ p)‖ ^ 2
        + ‖(WithLp.toLp 2 (b' ω - b) : EuclideanSpace ℝ q)‖ ^ 2 := by
    intro ω _
    rw [inner_toFrob, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa using matrix_drift_absorption G₀ hL hGL (a' ω - a) (b' ω - b)
  have key := pair_drift s ρ hρ (opBall p q L) hL (toFrob C₀) (toFrob G₀)
    (WithLp.toLp 2 a : EuclideanSpace ℝ p) (WithLp.toLp 2 b : EuclideanSpace ℝ q)
    (fun ω => toFrob (C₀' ω)) (fun ω => WithLp.toLp 2 (a' ω - a))
    (fun ω => WithLp.toLp 2 (b' ω - b)) (fun ω => toFrob (vecMulVec (a' ω - a) (b' ω - b)))
    hC hm' hw' habs
  have e1 : ∀ ω, (WithLp.toLp 2 a : EuclideanSpace ℝ p) + WithLp.toLp 2 (a' ω - a)
      = WithLp.toLp 2 (a' ω) := fun ω => by rw [← WithLp.toLp_add, add_sub_cancel]
  have e2 : ∀ ω, (WithLp.toLp 2 b : EuclideanSpace ℝ q) + WithLp.toLp 2 (b' ω - b)
      = WithLp.toLp 2 (b' ω) := fun ω => by rw [← WithLp.toLp_add, add_sub_cancel]
  simp only [e1, e2] at key
  exact key

end MatrixPairDrift

end XorFG.Potential

#print axioms XorFG.Potential.clippedPot_nonneg
#print axioms XorFG.Potential.clippedPot_of_mem
#print axioms XorFG.Potential.isPotMaximizer_self
#print axioms XorFG.Potential.IsPotMaximizer.eq_of_mem
#print axioms XorFG.Potential.exists_isPotMaximizer
#print axioms XorFG.Potential.IsPotMaximizer.unique
#print axioms XorFG.Potential.bregman_nonneg
#print axioms XorFG.Potential.bregman_eq_of_mem
#print axioms XorFG.Potential.drift_absorption_clm
#print axioms XorFG.Potential.frobInner_vecMulVec
#print axioms XorFG.Potential.inner_toFrob
#print axioms XorFG.Potential.isCompact_opBall
#print axioms XorFG.Potential.convex_opBall
#print axioms XorFG.Potential.matPot_nonneg
#print axioms XorFG.Potential.matPot_of_opNorm_le
#print axioms XorFG.Potential.matPot_exists_unique_maximizer
#print axioms XorFG.Potential.matBregman_nonneg
#print axioms XorFG.Potential.matBregman_eq
#print axioms XorFG.Potential.matrix_drift_absorption
#print axioms XorFG.Potential.drift_identity
#print axioms XorFG.Potential.expected_drift
#print axioms XorFG.Potential.pair_drift
#print axioms XorFG.Potential.matrix_pair_drift
