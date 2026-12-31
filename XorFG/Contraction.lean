import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Contraction energy: algebraic core of Lemma 6.1 (Correia, "Fourier growth of XOR fibers")

This file certifies the finite-dimensional algebra used in the proof of Lemma 6.1
(`lem:contract`), namely

* the decomposition `ΔV = ΔC₁ + u' wᵀ + m vᵀ` of the change of `V = C₁ + u vᵀ`, and its transpose
  `ΔVᵀ = ΔC₁ᵀ + v' mᵀ + w uᵀ`;
* the sign-pattern map `J_η(F) = η ⊙ F` is a Frobenius isometry for a ±1 matrix `η`, and
  `‖J_η(F) b‖ ≤ ‖F‖_F ‖b‖` (this only needs `|η i j| ≤ 1`);
* the row formula `(E b)_i = (J_η(ΔC₁) b)_i + u'_i ⟪w, D_i b⟫ + m_i ⟪v, D_i b⟫`, where
  `D_i = diag(η i ·)`;
* the pointwise bound
  `‖E b‖² ≤ 3 (‖b‖² ‖ΔC₁‖_F² + Σ_i u'_i² ⟪w, D_i b⟫² + Σ_i m_i² ⟪v, D_i b⟫²)`
  together with its transpose counterpart for `‖Eᵀ a‖²`;
* `(x + y + z)² ≤ 3 (x² + y² + z²)`.

All squared Euclidean and Frobenius norms are written as explicit sums of squares, so no
choice of norm instance on `Matrix` is involved.
-/

open Matrix Finset
open scoped Matrix

namespace XorFG.Contraction

set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Item 6: `(x + y + z)² ≤ 3 (x² + y² + z²)`. -/
theorem add_three_sq_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

/-- Squared Frobenius norm `‖F‖_F² = Σ_{i,j} F_{ij}²`. -/
def frobSq (F : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, F i j ^ 2

/-- Squared Euclidean norm `‖x‖² = Σ_i x_i²`. -/
def sqNorm {n : Type*} [Fintype n] (x : n → ℝ) : ℝ := ∑ i, x i ^ 2

/-- A sign matrix: every entry is `+1` or `-1`. -/
def IsSignMatrix (η : Matrix ι κ ℝ) : Prop := ∀ i j, η i j = 1 ∨ η i j = -1

theorem IsSignMatrix.sq_eq_one {η : Matrix ι κ ℝ} (hη : IsSignMatrix η) (i : ι) (j : κ) :
    η i j ^ 2 = 1 := by
  rcases hη i j with h | h <;> simp [h]

theorem IsSignMatrix.transpose {η : Matrix ι κ ℝ} (hη : IsSignMatrix η) : IsSignMatrix ηᵀ :=
  fun j i => hη i j

/-- The sign-pattern map `J_η(F) = η ⊙ F` (Hadamard product). -/
def J (η F : Matrix ι κ ℝ) : Matrix ι κ ℝ := η ⊙ F

theorem J_apply (η F : Matrix ι κ ℝ) (i : ι) (j : κ) : J η F i j = η i j * F i j := rfl

theorem J_transpose (η F : Matrix ι κ ℝ) : (J η F)ᵀ = J ηᵀ Fᵀ := transpose_hadamard η F

/-- `J_η` is a Frobenius isometry when `η` is a sign matrix. -/
theorem frobSq_J {η : Matrix ι κ ℝ} (hη : IsSignMatrix η) (F : Matrix ι κ ℝ) :
    frobSq (J η F) = frobSq F := by
  unfold frobSq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [J_apply, mul_pow, hη.sq_eq_one, one_mul]

/-- Row-wise Cauchy–Schwarz: `‖F b‖² ≤ ‖F‖_F² ‖b‖²`. -/
theorem sqNorm_mulVec_le (F : Matrix ι κ ℝ) (b : κ → ℝ) :
    sqNorm (F *ᵥ b) ≤ frobSq F * sqNorm b := by
  unfold sqNorm frobSq
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  simpa [mulVec, dotProduct] using sum_mul_sq_le_sq_mul_sq univ (fun j => F i j) b

/-- `‖J_η(F) b‖² ≤ ‖F‖_F² ‖b‖²`, assuming only `|η i j| ≤ 1`. -/
theorem sqNorm_J_mulVec_le {η : Matrix ι κ ℝ} (hη : ∀ i j, |η i j| ≤ 1)
    (F : Matrix ι κ ℝ) (b : κ → ℝ) :
    sqNorm (J η F *ᵥ b) ≤ frobSq F * sqNorm b := by
  refine (sqNorm_mulVec_le _ b).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · unfold frobSq
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [J_apply, mul_pow]
    have h1 : η i j ^ 2 ≤ 1 := by
      have := hη i j
      nlinarith [abs_nonneg (η i j), sq_abs (η i j)]
    nlinarith [sq_nonneg (F i j)]
  · exact sum_nonneg fun j _ => sq_nonneg (b j)

/-- The sign-matrix case: `‖J_η(F) b‖² ≤ ‖F‖_F² ‖b‖²`. -/
theorem IsSignMatrix.sqNorm_J_mulVec_le {η : Matrix ι κ ℝ} (hη : IsSignMatrix η)
    (F : Matrix ι κ ℝ) (b : κ → ℝ) :
    sqNorm (J η F *ᵥ b) ≤ frobSq F * sqNorm b :=
  XorFG.Contraction.sqNorm_J_mulVec_le
    (fun i j => by rcases hη i j with h | h <;> simp [h]) F b

/-- Item 4: `V' - V = (C₁' - C₁) + u' wᵀ + m vᵀ` with `m = u' - u`, `w = v' - v`. -/
theorem decomp (C₁ C₁' : Matrix ι κ ℝ) (u u' : ι → ℝ) (v v' : κ → ℝ) :
    (C₁' + vecMulVec u' v') - (C₁ + vecMulVec u v)
      = (C₁' - C₁) + vecMulVec u' (v' - v) + vecMulVec (u' - u) v := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.sub_apply]
  ring

/-- Item 4, transpose version: `(V' - V)ᵀ = (C₁' - C₁)ᵀ + v' mᵀ + w uᵀ`. -/
theorem decomp_transpose (C₁ C₁' : Matrix ι κ ℝ) (u u' : ι → ℝ) (v v' : κ → ℝ) :
    ((C₁' + vecMulVec u' v') - (C₁ + vecMulVec u v))ᵀ
      = (C₁' - C₁)ᵀ + vecMulVec v' (u' - u) + vecMulVec (v' - v) u := by
  ext j i
  simp only [transpose_apply, Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.sub_apply]
  ring

/-- `D_i = diag(η i ·)`, the diagonal sign matrix given by row `i` of `η`. -/
def rowDiag [DecidableEq κ] (η : Matrix ι κ ℝ) (i : ι) : Matrix κ κ ℝ := diagonal (η i)

theorem dot_rowDiag [DecidableEq κ] (η : Matrix ι κ ℝ) (i : ι) (x b : κ → ℝ) :
    x ⬝ᵥ (rowDiag η i *ᵥ b) = ∑ j, x j * η i j * b j := by
  simp only [rowDiag, mulVec_diagonal, dotProduct]
  refine sum_congr rfl fun j _ => by ring

/-- Row formula: `(E b)_i = (J_η(ΔC₁) b)_i + u'_i ⟪w, D_i b⟫ + m_i ⟪v, D_i b⟫`. -/
theorem E_mulVec_apply [DecidableEq κ] (η C₁ C₁' : Matrix ι κ ℝ) (u u' : ι → ℝ)
    (v v' : κ → ℝ) (b : κ → ℝ) (i : ι) :
    (J η ((C₁' + vecMulVec u' v') - (C₁ + vecMulVec u v)) *ᵥ b) i
      = (J η (C₁' - C₁) *ᵥ b) i + u' i * ((v' - v) ⬝ᵥ (rowDiag η i *ᵥ b))
          + (u' - u) i * (v ⬝ᵥ (rowDiag η i *ᵥ b)) := by
  rw [decomp, dot_rowDiag, dot_rowDiag]
  simp only [mulVec, dotProduct, J_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, Pi.sub_apply,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => by ring

/-- Item 5: the pointwise contraction bound
`‖E b‖² ≤ 3 (‖b‖² ‖ΔC₁‖_F² + Σ_i u'_i² ⟪w, D_i b⟫² + Σ_i m_i² ⟪v, D_i b⟫²)`
with `E = J_η(V' - V)`, `V = C₁ + u vᵀ`, `V' = C₁' + u' v'ᵀ`, `m = u' - u`, `w = v' - v`. -/
theorem contraction_pointwise [DecidableEq κ] {η : Matrix ι κ ℝ} (hη : IsSignMatrix η)
    (C₁ C₁' : Matrix ι κ ℝ) (u u' : ι → ℝ) (v v' : κ → ℝ) (b : κ → ℝ) :
    sqNorm (J η ((C₁' + vecMulVec u' v') - (C₁ + vecMulVec u v)) *ᵥ b)
      ≤ 3 * (sqNorm b * frobSq (C₁' - C₁)
          + ∑ i, u' i ^ 2 * ((v' - v) ⬝ᵥ (rowDiag η i *ᵥ b)) ^ 2
          + ∑ i, (u' - u) i ^ 2 * (v ⬝ᵥ (rowDiag η i *ᵥ b)) ^ 2) := by
  have h1 := hη.sqNorm_J_mulVec_le (C₁' - C₁) b
  have h2 : sqNorm (J η ((C₁' + vecMulVec u' v') - (C₁ + vecMulVec u v)) *ᵥ b)
      ≤ 3 * (sqNorm (J η (C₁' - C₁) *ᵥ b)
          + ∑ i, u' i ^ 2 * ((v' - v) ⬝ᵥ (rowDiag η i *ᵥ b)) ^ 2
          + ∑ i, (u' - u) i ^ 2 * (v ⬝ᵥ (rowDiag η i *ᵥ b)) ^ 2) := by
    unfold sqNorm
    simp only [mul_add, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [E_mulVec_apply, ← mul_pow, ← mul_pow, ← mul_add, ← mul_add]
    exact add_three_sq_le _ _ _
  calc _ ≤ _ := h2
    _ ≤ _ := by
      have : sqNorm (J η (C₁' - C₁) *ᵥ b) ≤ sqNorm b * frobSq (C₁' - C₁) := by
        rw [mul_comm]; exact h1
      linarith

/-- Item 5, transpose orientation: with `D'_j = diag(η · j)` (column `j` of `η`),
`‖Eᵀ a‖² ≤ 3 (‖a‖² ‖ΔC₁‖_F² + Σ_j v'_j² ⟪m, D'_j a⟫² + Σ_j w_j² ⟪u, D'_j a⟫²)`. -/
theorem contraction_pointwise_transpose [DecidableEq ι] {η : Matrix ι κ ℝ}
    (hη : IsSignMatrix η) (C₁ C₁' : Matrix ι κ ℝ) (u u' : ι → ℝ) (v v' : κ → ℝ) (a : ι → ℝ) :
    sqNorm ((J η ((C₁' + vecMulVec u' v') - (C₁ + vecMulVec u v)))ᵀ *ᵥ a)
      ≤ 3 * (sqNorm a * frobSq (C₁' - C₁)
          + ∑ j, v' j ^ 2 * ((u' - u) ⬝ᵥ (rowDiag ηᵀ j *ᵥ a)) ^ 2
          + ∑ j, (v' - v) j ^ 2 * (u ⬝ᵥ (rowDiag ηᵀ j *ᵥ a)) ^ 2) := by
  have hT : (J η ((C₁' + vecMulVec u' v') - (C₁ + vecMulVec u v)))ᵀ
      = J ηᵀ ((C₁'ᵀ + vecMulVec v' u') - (C₁ᵀ + vecMulVec v u)) := by
    rw [J_transpose, transpose_sub, transpose_add, transpose_add, transpose_vecMulVec,
      transpose_vecMulVec]
  have hF : frobSq (C₁' - C₁) = frobSq (C₁'ᵀ - C₁ᵀ) := by
    unfold frobSq; rw [sum_comm]; rfl
  rw [hT, hF]
  exact contraction_pointwise hη.transpose C₁ᵀ C₁'ᵀ v v' u u' a

end XorFG.Contraction

#print axioms XorFG.Contraction.add_three_sq_le
#print axioms XorFG.Contraction.frobSq_J
#print axioms XorFG.Contraction.sqNorm_J_mulVec_le
#print axioms XorFG.Contraction.IsSignMatrix.sqNorm_J_mulVec_le
#print axioms XorFG.Contraction.decomp
#print axioms XorFG.Contraction.decomp_transpose
#print axioms XorFG.Contraction.E_mulVec_apply
#print axioms XorFG.Contraction.contraction_pointwise
#print axioms XorFG.Contraction.contraction_pointwise_transpose
