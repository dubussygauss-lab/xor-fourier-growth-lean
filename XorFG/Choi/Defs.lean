import XorFG.Protocol
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Order.Partition.Finpartition
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Interface for the formalization of Choi, Theorem 1 (GSTW Conjecture 1.8)

Definitions only. Every later file imports this one and states its theorems against these names.
-/

noncomputable section

open Finset

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

variable {n : ℕ}

/-! ## 1. Fractional rectangle partitions, eq. (2) -/

/-- Indicator of the rectangle `A × B`. -/
def rind (A B : Finset (Cube n)) (ω : Omega n) : ℝ := if ω.1 ∈ A ∧ ω.2 ∈ B then 1 else 0

/-- A fractional rectangle partition (eq. (2)): nonempty rectangles `A j × B j`, weights `w j ≥ 0`,
labels `a j ∈ [-1, 1]`, pointwise normalization `∑ w 1_R = 1`. Rectangles may overlap. -/
structure FracPart (n : ℕ) (ι : Type) [Fintype ι] where
  A : ι → Finset (Cube n)
  B : ι → Finset (Cube n)
  w : ι → ℝ
  a : ι → ℝ
  A_ne : ∀ j, (A j).Nonempty
  B_ne : ∀ j, (B j).Nonempty
  w_nonneg : ∀ j, 0 ≤ w j
  a_abs : ∀ j, |a j| ≤ 1
  cover : ∀ ω : Omega n, ∑ j, w j * rind (A j) (B j) ω = 1

namespace FracPart

variable {ι : Type} [Fintype ι] (P : FracPart n ι)

/-- The represented function `f = ∑ w a 1_R` (second identity in eq. (2)). -/
def fn (ω : Omega n) : ℝ := ∑ j, P.w j * P.a j * rind (P.A j) (P.B j) ω

/-- `W = ∑ w`. -/
def W : ℝ := ∑ j, P.w j

/-- `c = 1 + ln W`. -/
def c : ℝ := 1 + Real.log P.W

/-- Law of the selected rectangle, `w |R| / 4^n` (Section 5, first line). -/
def rho (j : ι) : ℝ := P.w j * (((P.A j).card : ℝ) * (P.B j).card) / (4 : ℝ) ^ n

/-- `ℓ = 1 + L`, `L` the log inverse uniform mass of the rectangle (Section 5). -/
def ell (j : ι) : ℝ := 1 + info (P.A j) + info (P.B j)

end FracPart

/-! ## 2. Generating series, Wick polynomials, cleanliness, eqs. (9), (10) -/

/-- Squarefree exponent `z^I`. -/
def sqf (I : Finset (Fin n)) : Fin n →₀ ℕ := ∑ i ∈ I, Finsupp.single i 1

/-- `E_μ χ_I` for `μ` uniform on `S`. -/
def mo (S : Finset (Cube n)) (I : Finset (Fin n)) : ℝ := avgOn S (chi I)

/-- `T(z) = E_μ ∏_i (1 + x_i z_i)` as a polynomial. -/
def Tpoly (S : Finset (Cube n)) : MvPolynomial (Fin n) ℝ :=
  ∑ I : Finset (Fin n), MvPolynomial.monomial (sqf I) (mo S I)

/-- `T` as a power series (so that `T⁻¹` exists when `T(0) = 1`). -/
def Tser (S : Finset (Cube n)) : MvPowerSeries (Fin n) ℝ := (Tpoly S : MvPowerSeries (Fin n) ℝ)

/-- Squarefree coefficients of `1/T`. -/
def cinv (S : Finset (Cube n)) (K : Finset (Fin n)) : ℝ :=
  MvPowerSeries.coeff (sqf K) (Tser S)⁻¹

/-- Wick polynomial `W_I = [z^I] F_u(z) / T(z)` as a multilinear function of a real vector `u`
(the paper's `f(u)` with "the current centering held fixed"). -/
def wickR (S : Finset (Cube n)) (I : Finset (Fin n)) (u : Fin n → ℝ) : ℝ :=
  ∑ J ∈ I.powerset, (∏ j ∈ J, u j) * cinv S (I \ J)

/-- Sign vector of a cube point. -/
def sv (x : Cube n) : Fin n → ℝ := fun i => sgn (x i)

/-- `W_I(x)` on the cube. -/
def wick (S : Finset (Cube n)) (I : Finset (Fin n)) (x : Cube n) : ℝ := wickR S I (sv x)

/-- Euclidean (Frobenius) norm of a finitely indexed array. -/
def frob {β : Type*} [Fintype β] (M : β → ℝ) : ℝ := Real.sqrt (∑ t, M t ^ 2)

/-- Arrays on ordered `j`-tuples of sites. -/
abbrev Tens (n j : ℕ) := (Fin j → Fin n) → ℝ

/-- `⟨M, W_j(x)⟩`, with `W_j` zero-padded on tuples with a repetition. -/
def wickPair (S : Finset (Cube n)) {j : ℕ} (M : Tens n j) (x : Cube n) : ℝ :=
  ∑ t : Fin j → Fin n, if Function.Injective t then M t * wick S (univ.image t) x else 0

/-- Eq. (10) at order `j`: `‖⟨M, W_j(X)⟩‖_{L²(μ)} ≤ Q^j ‖M‖_F` for every `M`. -/
def CleanAt (S : Finset (Cube n)) (j : ℕ) (Q : ℝ) : Prop :=
  ∀ M : Tens n j, Real.sqrt (avgOn S (fun x => wickPair S M x ^ 2)) ≤ Q ^ j * frob M

/-- Eq. (10) through order `h`. -/
def CleanTo (S : Finset (Cube n)) (h : ℕ) (Q : ℝ) : Prop := ∀ j, j ≤ h → CleanAt S j Q

/-- The paper's `Q = 300000 h`. -/
def Qpar (h : ℕ) : ℝ := 300000 * h

/-! ## 3. Output of the refinement lemma, eq. (11) -/

/-- A partition of `A` into cells clean through order `h` with the tail bound (11):
the uniform mass of cells with `L* > 4(l + u)` is at most `e^{-u}`. -/
structure SideRef (A : Finset (Cube n)) (h : ℕ) (Q : ℝ) where
  P : Finpartition A
  clean : ∀ c ∈ P.parts, CleanTo c h Q
  tail : ∀ u : ℝ, 0 ≤ u →
    ∑ c ∈ P.parts.filter (fun c => 4 * (info A + u) < info c), (c.card : ℝ)
      ≤ Real.exp (-u) * A.card

/-- A fractional partition with positive weights whose rectangle sides are clean through order `h`
(the refined family of Section 5). -/
structure CleanFrac (n : ℕ) (κ : Type) [Fintype κ] (h : ℕ) (Q : ℝ) extends FracPart n κ where
  w_pos : ∀ c, 0 < w c
  cleanA : ∀ c, CleanTo (A c) h Q
  cleanB : ∀ c, CleanTo (B c) h Q

/-! ## 4. Cumulant tensors with repeated indices, eqs. (14), (21) -/

open MvPowerSeries in
/-- Iterated partial derivative along a list of sites. -/
def dList : List (Fin n) → MvPowerSeries (Fin n) ℝ → MvPowerSeries (Fin n) ℝ
  | [], F => F
  | i :: t, F => pderiv i (dList t F)

open MvPowerSeries in
/-- `Λ_i = ∂_i T / T = ∂_i ln T`. -/
def lam (S : Finset (Cube n)) (i : Fin n) : MvPowerSeries (Fin n) ℝ :=
  pderiv i (Tser S) * (Tser S)⁻¹

open MvPowerSeries in
/-- `K(i₁, …, i_s) = ∂_{i₁} ⋯ ∂_{i_s} ln T |_{z=0}` (eq. (14)); repetitions allowed; `K() = 0`. -/
def cum (S : Finset (Cube n)) : List (Fin n) → ℝ
  | [] => 0
  | i :: t => constantCoeff (dList t (lam S i))

/-- The order-`s` cumulant tensor on all ordered tuples (repetitions included). -/
def Kten (S : Finset (Cube n)) (s : ℕ) : (Fin s → Fin n) → ℝ := fun t => cum S (List.ofFn t)

/-- The cumulant on an arbitrary finite slot type (value independent of the order, by symmetry). -/
def cumT (S : Finset (Cube n)) {σ : Type*} [Fintype σ] (u : σ → Fin n) : ℝ :=
  cum S ((univ : Finset σ).toList.map u)

/-- Formal moment on positions: the conditional moment if no label repeats, zero otherwise
(the functional `E` of Section 5.1 on a monomial in one word). -/
def fmomOn (S : Finset (Cube n)) {γ : Type*} [Fintype γ] [DecidableEq γ] (t : γ → Fin n) : ℝ :=
  if Function.Injective t then mo S (univ.image t) else 0

/-- Bilinear-form bound for the flattening of a tensor with row slots `U` and column slots `Uᶜ`.
For `U = ∅` or `U = univ` it is the Frobenius bound. -/
def FlatLe {σ : Type*} [Fintype σ] [DecidableEq σ] (T : (σ → Fin n) → ℝ) (U : Finset σ) (D : ℝ) :
    Prop :=
  ∀ (u : (U → Fin n) → ℝ) (v : ((Uᶜ : Finset σ) → Fin n) → ℝ),
    |∑ t : σ → Fin n, T t * u (fun a => t a) * v (fun a => t a)| ≤ D * frob u * frob v

/-! ## 5. Tests, sections, scores, Section 5.2 -/

/-- `k` disjoint nonempty blocks of sites. -/
structure Blocks (n k : ℕ) where
  blk : Fin k → Finset (Fin n)
  ne : ∀ a, (blk a).Nonempty
  disj : ∀ a b, a ≠ b → Disjoint (blk a) (blk b)

/-- Index tuples of a section with active blocks `S` and fixed indices `fix` elsewhere. -/
def secTuples {k : ℕ} (Bk : Blocks n k) (S : Finset (Fin k)) (fix : Fin k → Fin n) :
    Finset (Fin k → Fin n) :=
  Fintype.piFinset (fun a => if a ∈ S then Bk.blk a else {fix a})

/-- Section score `Z_S = E[P_S | A × B]`; the array `e` is evaluated on full index tuples. -/
def secScore (A B : Finset (Cube n)) {k : ℕ} (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    (S : Finset (Fin k)) (fix : Fin k → Fin n) : ℝ :=
  ∑ i ∈ secTuples Bk S fix, e i * (mo A (S.image i) * mo B (S.image i))

/-- All sections of order `r` (fixed values on active blocks are ignored, so this overcounts). -/
def secs {k : ℕ} (Bk : Blocks n k) (r : ℕ) : Finset (Finset (Fin k) × (Fin k → Fin n)) :=
  (univ.filter (fun S : Finset (Fin k) => S.card = r)) ×ˢ Fintype.piFinset Bk.blk

/-- `M_r` on a cell: the largest absolute section score of order `r`. -/
def Msec (A B : Finset (Cube n)) {k : ℕ} (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ) (r : ℕ) : ℝ :=
  (((secs Bk r).sup fun σ => ‖secScore A B Bk e σ.1 σ.2‖₊ : NNReal) : ℝ)

/-! ## 6. Pairs of partitions and marked contractions, Section 5.2 and Lemma 5 -/

/-- Position graph of two partitions of `univ : Finset γ`: two positions are adjacent if they lie
in a common block of `π` or of `σ`. Its components are the components of the paper's bipartite
multigraph, read on the edges. -/
def posGraph {γ : Type*} [Fintype γ] [DecidableEq γ] (π σ : Finpartition (univ : Finset γ)) :
    SimpleGraph γ :=
  SimpleGraph.fromRel fun q q' => π.part q = π.part q' ∨ σ.part q = σ.part q'

/-- Every component contains positions of at least two colours (copies). -/
def FullyMarked {γ : Type*} [Fintype γ] [DecidableEq γ] {p : ℕ} (col : γ → Fin p)
    (π σ : Finpartition (univ : Finset γ)) : Prop :=
  ∀ q, ∃ q', (posGraph π σ).Reachable q q' ∧ col q' ≠ col q

/-- Every block of `π` and of `σ` lies inside one colour class (no position is marked). -/
def CopyLocal {γ : Type*} [Fintype γ] [DecidableEq γ] {p : ℕ} (col : γ → Fin p)
    (π σ : Finpartition (univ : Finset γ)) : Prop :=
  (∀ B ∈ π.parts, ∀ q ∈ B, ∀ q' ∈ B, col q = col q') ∧
  (∀ C ∈ σ.parts, ∀ q ∈ C, ∀ q' ∈ C, col q = col q')

/-- The contraction of Lemma 5: sum over labels of the colour functions times the block tensors
of the two partitions (first word on `π`, second word on `σ`). -/
def pairContr {γ : Type*} [Fintype γ] [DecidableEq γ] {p : ℕ}
    (π σ : Finpartition (univ : Finset γ))
    (κA κB : (B : Finset γ) → (B → Fin n) → ℝ) (φ : Fin p → (γ → Fin n) → ℝ) : ℝ :=
  ∑ t : γ → Fin n, (∏ b, φ b t) * (∏ B ∈ π.parts, κA B (fun q => t q)) *
    (∏ C ∈ σ.parts, κB C (fun q => t q))

/-! ## 7. Constants of Section 6 -/

/-- `Λ = ln(2n)`. -/
def Lam (n : ℕ) : ℝ := Real.log (2 * n)

/-- `R = ⌈8 k² Λ⌉`. -/
def Rpar (n k : ℕ) : ℕ := ⌈8 * (k : ℝ) ^ 2 * Lam n⌉₊

/-- `h = 2R`, the refinement order. -/
def hpar (n k : ℕ) : ℕ := 2 * Rpar n k

/-- `p_r = 2 ⌊R / r⌋`. -/
def ppar (n k r : ℕ) : ℕ := 2 * (Rpar n k / r)

/-- `D = 64 h⁷ Q`, so that `(64 s⁷ Q)^s ≤ D^s` for `s ≤ h`. -/
def Dpar (h : ℕ) : ℝ := 64 * (h : ℝ) ^ 7 * Qpar h

/-- The absolute constant of the formal statement (the proof needs about `11.5`). -/
def Cchoi : ℝ := 2 ^ 10


end XorFG.Choi
