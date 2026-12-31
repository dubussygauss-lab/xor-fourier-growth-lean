import XorFG.Prob

/-!
# Named hypotheses for the classical martingale inequalities (tier 2 interface)

These are `Prop`s, never axioms. Later files either prove them (`XorFG/BDG.lean`)
or take them as explicit arguments. They quantify over every finite probability space,
so that conditional versions can be obtained by restricting to an atom.
-/

namespace XorFG.Hyp
open XorFG.Prob Finset

/-- Doob's `L^z` maximal inequality, `‖X_*‖_z ≤ z/(z-1) ‖ ‖X_T‖ ‖_z`, for finite martingales
with values in a real inner product space. -/
def Doob : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (P : FinProb Ω) (F : Filt Ω)
    (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (X : ℕ → Ω → W) (T z : ℕ), 2 ≤ z → IsMartUpTo P F T X →
    mom P z (maxFun X T) ≤ (z : ℝ) / (z - 1) * mom P z (fun ω => ‖X T ω‖)

/-- First BDG inequality of Lemma 5.1: `‖Q_N‖_j ≤ 8 j ‖N_*^2‖_j` for vector martingales
started at `0`. -/
def BDGvec : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (P : FinProb Ω) (F : Filt Ω)
    (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (X : ℕ → Ω → W) (T j : ℕ), 2 ≤ j → IsMartUpTo P F T X → (∀ ω, X 0 ω = 0) →
    mom P j (sqFun X T) ≤ 8 * j * mom P j (fun ω => maxFun X T ω ^ 2)

/-- Second BDG inequality of Lemma 5.1: `‖N_*^2‖_j ≤ 16 j^2 ‖Q_N‖_j` for scalar martingales
started at `0`. -/
def BDGscalar : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (P : FinProb Ω) (F : Filt Ω)
    (X : ℕ → Ω → ℝ) (T j : ℕ), 2 ≤ j → IsMartUpTo P F T X → (∀ ω, X 0 ω = 0) →
    mom P j (fun ω => maxFun X T ω ^ 2) ≤ 16 * j ^ 2 * mom P j (sqFun X T)

end XorFG.Hyp
