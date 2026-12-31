import Mathlib

/-!
# Interface for Corollary 2 (Forr ∘ XOR lower bound)

Variables are indexed by `Var m = Cube' m ⊕ Cube' m` (the `u` block and the `v` block),
`N = 2^m`. A multilinear polynomial is given by its coefficients `c : Finset (Var m) → ℝ`.

`XorFG.Gauss` proves `gauss_step` from `Bounded`, `CrossHess`, `Promise` (Section 8, Gaussian
interpolation). `XorFG.Restrict` proves these three properties for the multilinear extension of
the XOR fiber of a randomized protocol solving the promise problem with error ≤ 1/3, with
`A = 2^103 d ℓ^9` (Theorem 1 on restrictions).
-/

namespace XorFG.CorHyp
open Finset

/-- Index set of the Hadamard matrix: `Fin m → Bool`, of size `N = 2^m`. -/
abbrev Cube' (m : ℕ) := Fin m → Bool

abbrev Var (m : ℕ) := Cube' m ⊕ Cube' m

/-- Normalized Hadamard matrix `H₀(a,b) = (-1)^{⟨a,b⟩} / √N`. -/
noncomputable def had (m : ℕ) (a b : Cube' m) : ℝ :=
  (∏ k : Fin m, (if a k && b k then (-1 : ℝ) else 1)) / Real.sqrt (2 ^ m)

/-- Forrelation `Forr(u, v) = N⁻¹ ⟨H₀ u, v⟩` of a point `w` (real coordinates). -/
noncomputable def forr (m : ℕ) (w : Var m → ℝ) : ℝ :=
  (2 ^ m : ℝ)⁻¹ * ∑ a : Cube' m, ∑ b : Cube' m, had m a b * w (Sum.inl b) * w (Sum.inr a)

/-- Multilinear extension `f(w) = Σ_S c_S Π_{i∈S} w_i`. -/
def mlExt {m : ℕ} (c : Finset (Var m) → ℝ) (w : Var m → ℝ) : ℝ :=
  ∑ S : Finset (Var m), c S * ∏ i ∈ S, w i

/-- Mixed second partial `∂_i ∂_j f(w)` for `i ≠ j`. -/
def d2 {m : ℕ} (c : Finset (Var m) → ℝ) (i j : Var m) (w : Var m → ℝ) : ℝ :=
  ∑ S : Finset (Var m), if i ∈ S ∧ j ∈ S then c S * ∏ k ∈ (S.erase i).erase j, w k else 0

/-- Sign points: every coordinate is `±1`. -/
def IsSign {m : ℕ} (w : Var m → ℝ) : Prop := ∀ i, w i = 1 ∨ w i = -1

/-- `|f| ≤ 1` on `[-1,1]^{2N}`. -/
def Bounded {m : ℕ} (c : Finset (Var m) → ℝ) : Prop :=
  ∀ w : Var m → ℝ, (∀ i, |w i| ≤ 1) → |mlExt c w| ≤ 1

/-- eq (hessian), cross block: `Σ_{a,b} |∂_{u_a} ∂_{v_b} f(w)| ≤ 4A` on `‖w‖_∞ ≤ 1/2`,
and `|∂_{u_a} ∂_{v_b} f| ≤ 1` on `[-1,1]^{2N}`. -/
def CrossHess {m : ℕ} (c : Finset (Var m) → ℝ) (A : ℝ) : Prop :=
  (∀ w : Var m → ℝ, (∀ i, |w i| ≤ 1 / 2) →
    ∑ a : Cube' m, ∑ b : Cube' m, |d2 c (Sum.inl a) (Sum.inr b) w| ≤ 4 * A) ∧
  (∀ w : Var m → ℝ, (∀ i, |w i| ≤ 1) → ∀ a b : Cube' m, |d2 c (Sum.inl a) (Sum.inr b) w| ≤ 1)

/-- Promise with gap `t`: `f ≥ 1/3` at sign points with `Forr ≥ t/2`, `f ≤ -1/3` at sign points
with `Forr ≤ t/4`. -/
def Promise {m : ℕ} (c : Finset (Var m) → ℝ) (t : ℝ) : Prop :=
  ∀ w : Var m → ℝ, IsSign w →
    (t / 2 ≤ forr m w → 1 / 3 ≤ mlExt c w) ∧ (forr m w ≤ t / 4 → mlExt c w ≤ -1 / 3)

/-- The analytic step of Section 8: the Gaussian interpolation bound. -/
def GaussStep : Prop :=
  ∀ (m : ℕ) (c : Finset (Var m) → ℝ) (A : ℝ), 40 ≤ m → Bounded c → CrossHess c A →
    Promise c (1 / (100 * Real.log (2 ^ m))) →
    50 * Real.sqrt (2 ^ m) * Real.log (2 ^ m) < 4 * A + 1

end XorFG.CorHyp
