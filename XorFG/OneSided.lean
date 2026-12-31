import XorFG.Assembly
import XorFG.Protocol

/-!
# One-sided cleanliness on rectangle atoms (Correia, Definition 4.1 and Sections 3-4)

`Cleanup.LinClean` stated on the full atom of `Ω = Cube n × Cube n` quantifies over events that
depend on both inputs, which is stronger than the paper's Definition 4.1 (events on one player's
side only). This file states Definition 4.1 on one side of a rectangle atom (the uniform law on
`sideA` or `sideB`), reduces every conditional moment field of `Assembly.RefinedRun` on a
rectangle atom to that one-sided law, and derives the fields from the one-sided notions.

See `NOTES_OneSided.md`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix
open scoped RealInnerProductSpace Matrix

namespace XorFG.OneSided
open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
  XorFG.Contraction
open scoped Matrix.Norms.L2Operator

/-! ## Part 1. The uniform law on a finite set -/

section Unif

variable {α : Type} [DecidableEq α]

/-- The uniform law on a nonempty finite set `S`, as a `FinProb` on the subtype. -/
def unifOn (S : Finset α) (hS : S.Nonempty) : FinProb {x // x ∈ S} where
  μ _ := (S.card : ℝ)⁻¹
  pos _ := by have : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
              positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    field_simp

theorem E_unifOn {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Finset α) (hS : S.Nonempty)
    (f : α → V) : E (unifOn S hS) (fun x => f x.1) = vavg S f := by
  simp only [E, unifOn, vavg, Finset.smul_sum]
  exact Finset.sum_coe_sort S (fun x => (S.card : ℝ)⁻¹ • f x)

theorem vavg_real_eq_avgOn (S : Finset α) (f : α → ℝ) : vavg S f = avgOn S f := by
  simp only [vavg, avgOn, smul_eq_mul]
  ring

end Unif

/-! ## Part 2. Coordinates of expectations -/

section Coord

variable {Ω : Type} [Fintype Ω] (P : FinProb Ω)
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem E_euclid_apply (f : Ω → EuclideanSpace ℝ ι) (i : ι) :
    E P f i = E P (fun ω => f ω i) := by
  simp [E, WithLp.ofLp_sum]

theorem E_mat_apply (f : Ω → Matrix ι κ ℝ) (i : ι) (j : κ) :
    E P f i j = E P (fun ω => f ω i j) := by
  simp [E, Matrix.sum_apply]

theorem E_frobInner (G : Matrix ι κ ℝ) (f : Ω → Matrix ι κ ℝ) :
    E P (fun ω => frobInner G (f ω)) = frobInner G (E P f) := by
  unfold frobInner
  rw [E_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [E_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [E_mul_left, E_mat_apply]

theorem norm_E_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (f : Ω → W) {c : ℝ}
    (h : ∀ ω, ‖f ω‖ ≤ c) : ‖E P f‖ ≤ c := by
  have h1 := norm_E_pow_le P f 1
  simp only [pow_one] at h1
  exact h1.trans (E_le_const P h)

end Coord


/-! ## Part 3. Sides of a rectangle atom and the reduction of conditional moments -/

section Side

variable {n : ℕ}

/-- A player's side: the projection of `Ω = Cube n × Cube n` to that player's input, the side
of an atom, and the reduction `E[f(input) | atom] = average of f over the side` on rectangle
atoms. -/
structure Side (n : ℕ) where
  pr : Omega n → Cube n
  side : (Omega n → ℕ) → Omega n → Finset (Cube n)
  ne : ∀ π ω, (side π ω).Nonempty
  red : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (π : Omega n → ℕ), IsRect π →
    ∀ (f : Cube n → V) (ω : Omega n), condE (unif2 n) π (fun ω => f (pr ω)) ω = vavg (side π ω) f
  mem : ∀ π ω, pr ω ∈ side π ω

/-- Alice's side: `x = ω.1`, `sideA`. -/
def Side.A : Side n :=
  ⟨Prod.fst, sideA, sideA_nonempty, fun π hπ f ω => condE_rect_fst hπ f ω, fst_mem_sideA⟩

/-- Bob's side: `y = ω.2`, `sideB`. -/
def Side.B : Side n :=
  ⟨Prod.snd, sideB, sideB_nonempty, fun π hπ f ω => condE_rect_snd hπ f ω, snd_mem_sideB⟩

/-- The uniform law on the side of the atom of `ω` (the paper's "independent uniform marginal
law" of that player on a product rectangle). -/
def Side.Q (s : Side n) (π : Omega n → ℕ) (ω : Omega n) : FinProb {x // x ∈ s.side π ω} :=
  unifOn (s.side π ω) (s.ne π ω)

/-- **Reduction.** On a rectangle atom, the conditional expectation of `Φ(input, c)` with
`c` measurable for the atom partition (hence constant on the atom) is the expectation under the
one-sided uniform law. -/
theorem Side.condE_eq (s : Side n) {π : Omega n → ℕ} (hπ : IsRect π) {β V : Type}
    [AddCommGroup V] [Module ℝ V] (Φ : Cube n → β → V) (c : Omega n → β) (hc : Meas π c)
    (ω : Omega n) :
    condE (unif2 n) π (fun ω' => Φ (s.pr ω') (c ω')) ω
      = E (s.Q π ω) (fun x => Φ x.1 (c ω)) := by
  rw [Assembly.condE_congr_atom (unif2 n) (g := fun ω' => Φ (s.pr ω') (c ω))
    (fun ω' hω' => by rw [hc ω' ω ((mem_atom).1 hω')])]
  rw [s.red π hπ (fun x => Φ x (c ω)) ω, Side.Q]
  exact (E_unifOn _ _ (fun x => Φ x (c ω))).symm

/-- The same for a function of the input alone. -/
theorem Side.condE_eq' (s : Side n) {π : Omega n → ℕ} (hπ : IsRect π) {V : Type}
    [AddCommGroup V] [Module ℝ V] (f : Cube n → V) (ω : Omega n) :
    condE (unif2 n) π (fun ω' => f (s.pr ω')) ω = E (s.Q π ω) (fun x => f x.1) := by
  rw [s.red π hπ f ω, Side.Q]
  exact (E_unifOn _ _ f).symm

theorem Side.E_Q (s : Side n) (π : Omega n → ℕ) (ω : Omega n) {V : Type*} [AddCommGroup V]
    [Module ℝ V] (f : Cube n → V) : E (s.Q π ω) (fun x => f x.1) = vavg (s.side π ω) f :=
  E_unifOn _ _ f

/-- Conditional moments reduce in the same way. -/
theorem Side.condMom_eq (s : Side n) {π : Omega n → ℕ} (hπ : IsRect π) {β : Type}
    (Φ : Cube n → β → ℝ) (c : Omega n → β) (hc : Meas π c) (j : ℕ) (ω : Omega n) :
    condMom (unif2 n) π j (fun ω' => Φ (s.pr ω') (c ω')) ω
      = mom (s.Q π ω) j (fun x => Φ x.1 (c ω)) := by
  unfold condMom mom
  rw [s.condE_eq hπ (fun x b => |Φ x b| ^ j) c hc ω]

end Side

/-! ## Part 4. The combined vector `(A, D)` and Definition 4.1 on one side -/

section Pair

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The combined vector `(A, D)` in `EuclideanSpace ℝ (ι ⊕ κ)`. -/
def pairVec (a : EuclideanSpace ℝ ι) (d : EuclideanSpace ℝ κ) : EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim ⇑a ⇑d)

@[simp] theorem pairVec_inl (a : EuclideanSpace ℝ ι) (d : EuclideanSpace ℝ κ) (i : ι) :
    pairVec a d (Sum.inl i) = a i := rfl

@[simp] theorem pairVec_inr (a : EuclideanSpace ℝ ι) (d : EuclideanSpace ℝ κ) (j : κ) :
    pairVec a d (Sum.inr j) = d j := rfl

theorem norm_pairVec_sq (a : EuclideanSpace ℝ ι) (d : EuclideanSpace ℝ κ) :
    ‖pairVec a d‖ ^ 2 = ‖a‖ ^ 2 + ‖d‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  rfl

/-- The `A`-block of the combined space. -/
def blockA : EuclideanSpace ℝ (ι ⊕ κ) →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun v := WithLp.toLp 2 (fun i => v (Sum.inl i))
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

/-- The `D`-block of the combined space. -/
def blockD : EuclideanSpace ℝ (ι ⊕ κ) →ₗ[ℝ] EuclideanSpace ℝ κ where
  toFun v := WithLp.toLp 2 (fun j => v (Sum.inr j))
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

@[simp] theorem blockA_pairVec (a : EuclideanSpace ℝ ι) (d : EuclideanSpace ℝ κ) :
    (blockA : EuclideanSpace ℝ (ι ⊕ κ) →ₗ[ℝ] EuclideanSpace ℝ ι) (pairVec a d) = a := by
  ext i; rfl

@[simp] theorem blockD_pairVec (a : EuclideanSpace ℝ ι) (d : EuclideanSpace ℝ κ) :
    (blockD : EuclideanSpace ℝ (ι ⊕ κ) →ₗ[ℝ] EuclideanSpace ℝ κ) (pairVec a d) = d := by
  ext i; rfl

theorem norm_blockA_le (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    ‖(blockA : EuclideanSpace ℝ (ι ⊕ κ) →ₗ[ℝ] EuclideanSpace ℝ ι) v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have : 0 ≤ ∑ j : κ, ‖v (Sum.inr j)‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  simp only [blockA, LinearMap.coe_mk, AddHom.coe_mk]
  linarith

theorem norm_blockD_le (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    ‖(blockD : EuclideanSpace ℝ (ι ⊕ κ) →ₗ[ℝ] EuclideanSpace ℝ κ) v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have : 0 ≤ ∑ i : ι, ‖v (Sum.inl i)‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  simp only [blockD, LinearMap.coe_mk, AddHom.coe_mk]
  linarith

/-- The standard orthonormal basis of the combined space, whose `A`- and `D`-coordinates
(`Cleanup.coordA`, `Cleanup.coordD`) are the two blocks. -/
abbrev bPair : OrthonormalBasis (ι ⊕ κ) ℝ (EuclideanSpace ℝ (ι ⊕ κ)) :=
  EuclideanSpace.basisFun (ι ⊕ κ) ℝ

theorem coordA_bPair (v : EuclideanSpace ℝ (ι ⊕ κ)) (i : ι) :
    coordA (bPair (ι := ι) (κ := κ)) v i = v (Sum.inl i) := by
  simp [coordA, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

theorem coordD_bPair (v : EuclideanSpace ℝ (ι ⊕ κ)) (j : κ) :
    coordD (bPair (ι := ι) (κ := κ)) v j = v (Sum.inr j) := by
  simp [coordD, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

variable {n : ℕ}

/-- **Definition 4.1, linear cleanliness of one side.** On the uniform law of the finite set
`S` (a player's side of a transcript atom), every event `E ⊆ S` of conditional probability
`ρ ∈ [δ, 1/2]` has conditional mean of `(A - a, D - b)` of squared norm at most `M`. -/
def LinCleanSide (S : Finset (Cube n)) (hS : S.Nonempty) (fA : Cube n → EuclideanSpace ℝ ι)
    (fD : Cube n → EuclideanSpace ℝ κ) (M δ : ℝ) : Prop :=
  LinClean (unifOn S hS) (fun x => pairVec (fA x.1) (fD x.1)) M δ

/-- **Definition 4.1, cleanliness of one side**: linear cleanliness and eq. (clean-var)
`Var⟪G, (A - a)(D - b)ᵀ⟫ ≤ 16 L²` for every unit Frobenius `G`, both under the uniform law of
the side. -/
def CleanSide (S : Finset (Cube n)) (hS : S.Nonempty) (fA : Cube n → EuclideanSpace ℝ ι)
    (fD : Cube n → EuclideanSpace ℝ κ) (M L δ : ℝ) : Prop :=
  Clean (unifOn S hS) bPair (fun x => pairVec (fA x.1) (fD x.1)) M L δ

/-- Linear cleanliness of side `s` of the `F_t`-atom of `ω`. -/
def LinCleanOn (s : Side n) (F : Filt (Omega n)) (fA : Cube n → EuclideanSpace ℝ ι)
    (fD : Cube n → EuclideanSpace ℝ κ) (M δ : ℝ) (t : ℕ) (ω : Omega n) : Prop :=
  LinCleanSide (s.side (F.σ t) ω) (s.ne _ ω) fA fD M δ

/-- Cleanliness of side `s` of the `F_t`-atom of `ω`. -/
def CleanOn (s : Side n) (F : Filt (Omega n)) (fA : Cube n → EuclideanSpace ℝ ι)
    (fD : Cube n → EuclideanSpace ℝ κ) (M L δ : ℝ) (t : ℕ) (ω : Omega n) : Prop :=
  CleanSide (s.side (F.σ t) ω) (s.ne _ ω) fA fD M L δ

/-- Alice's side is linearly clean (Definition 4.1, events depending on `x` only). -/
abbrev LinCleanA (F : Filt (Omega n)) (fA : Cube n → EuclideanSpace ℝ ι)
    (fD : Cube n → EuclideanSpace ℝ κ) (M δ : ℝ) (t : ℕ) (ω : Omega n) : Prop :=
  LinCleanOn Side.A F fA fD M δ t ω

/-- Bob's side is linearly clean (events depending on `y` only). -/
abbrev LinCleanB (F : Filt (Omega n)) (gA : Cube n → EuclideanSpace ℝ ι)
    (gD : Cube n → EuclideanSpace ℝ κ) (M δ : ℝ) (t : ℕ) (ω : Omega n) : Prop :=
  LinCleanOn Side.B F gA gD M δ t ω

/-- Alice's side is clean. -/
abbrev CleanA (F : Filt (Omega n)) (fA : Cube n → EuclideanSpace ℝ ι)
    (fD : Cube n → EuclideanSpace ℝ κ) (M L δ : ℝ) (t : ℕ) (ω : Omega n) : Prop :=
  CleanOn Side.A F fA fD M L δ t ω

/-- Bob's side is clean. -/
abbrev CleanB (F : Filt (Omega n)) (gA : Cube n → EuclideanSpace ℝ ι)
    (gD : Cube n → EuclideanSpace ℝ κ) (M L δ : ℝ) (t : ℕ) (ω : Omega n) : Prop :=
  CleanOn Side.B F gA gD M L δ t ω

end Pair

/-! ## Part 5. Cleanup's estimates on a one-sided law -/

theorem Rp_pos (r : ℕ) : 0 < Rp r := by unfold Rp; positivity

section Core

variable {α : Type} [Fintype α] (Q : FinProb α)
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- `‖Y - E Y‖ ≤ 4R` from `‖Y‖ ≤ 2R`. -/
theorem centred_le (Y : α → W) {R : ℝ} (hY : ∀ x, ‖Y x‖ ≤ 2 * R) (x : α) :
    ‖Y x - E Q Y‖ ≤ 4 * R := by
  have h1 := norm_E_le Q Y hY
  calc ‖Y x - E Q Y‖ ≤ ‖Y x‖ + ‖E Q Y‖ := norm_sub_le _ _
    _ ≤ 2 * R + 2 * R := add_le_add (hY x) h1
    _ = 4 * R := by ring

/-- Eq. (clean-tail) on a one-sided law at the parameters of eq. (params): for `‖θ‖ ≤ 1`
and `1 ≤ j ≤ 2p`, `‖⟪θ, Y - E Y⟫²‖_j ≤ 2M`. -/
theorem core_tail (Y : α → W) {r : ℕ} (hr : 1 ≤ r) (hlin : LinClean Q Y (MP r) (δP r))
    (hY : ∀ x, ‖Y x‖ ≤ 2 * Rp r) {θ : W} (hθ : ‖θ‖ ≤ 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ 2 * pP r) :
    mom Q j (fun x => ⟪θ, Y x - E Q Y⟫ ^ 2) ≤ 2 * MP r :=
  (clean_tail_paper Q r hr hlin hθ (centred_le Q Y hY)).2 j hj1 hj

/-- The `j = 1` case as a plain expectation. -/
theorem core_tail_one (Y : α → W) {r : ℕ} (hr : 1 ≤ r) (hlin : LinClean Q Y (MP r) (δP r))
    (hY : ∀ x, ‖Y x‖ ≤ 2 * Rp r) {θ : W} (hθ : ‖θ‖ ≤ 1) :
    E Q (fun x => ⟪θ, Y x - E Q Y⟫ ^ 2) ≤ 2 * MP r := by
  have h := core_tail Q Y hr hlin hY hθ le_rfl (by unfold pP; omega)
  rw [mom_one] at h
  refine le_trans (E_mono Q fun x => ?_) h
  exact le_abs_self _

/-- A block of a linearly clean pair is linearly clean. -/
theorem linClean_block {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X : α → V) {M δ : ℝ} (h : LinClean Q X M δ) (T : V →ₗ[ℝ] W) (hT : ∀ v, ‖T v‖ ≤ ‖v‖)
    (Y : α → W) (hY : ∀ x, T (X x) = Y x) : LinClean Q Y M δ := by
  have := LinClean.map Q h T hT
  have e : (fun x => T (X x)) = Y := funext hY
  rwa [e] at this

end Core

/-! ## Part 6. Fields `tail1_*`, `tail_*`, `ball*`, `var_*` from one-sided cleanliness -/

section Fields

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The mean martingale on a rectangle filtration is the one-sided average. -/
theorem mean_side (s : Side n) {F : Filt (Omega n)} (hF : RectFilt F) {W : Type}
    [AddCommGroup W] [Module ℝ W] (f : Cube n → W) (X : Omega n → W)
    (hX : ∀ ω, X ω = f (s.pr ω)) (t : ℕ) (ω : Omega n) :
    Assembly.mean (unif2 n) F X t ω = E (s.Q (F.σ t) ω) (fun x => f x.1) := by
  have e : X = fun ω => f (s.pr ω) := funext hX
  subst e
  exact s.condE_eq' (hF t) f ω

/-- After a stop the mean martingale is frozen on the atom (from `stop_frozen`, `good_mono`,
`good_meas`). This is the first disjunct of `Interval.CleanTail`. -/
theorem frozen_of_not_good {Ω : Type} [Fintype Ω] (P : FinProb Ω) (F : Filt Ω) {W : Type}
    [AddCommGroup W] [Module ℝ W] (X : Ω → W) (good : ℕ → Ω → Prop)
    (good_meas : ∀ t, Meas (F.σ t) (good t)) (good_mono : ∀ t ω, good (t + 1) ω → good t ω)
    (stop_frozen : ∀ t ω, ¬ good t ω → atom (F.σ (t + 1)) ω = atom (F.σ t) ω)
    {l : ℕ} {ω : Ω} (hng : ¬ good l ω) :
    ∀ ω' ∈ atom (F.σ l) ω, ∀ t, l ≤ t → Assembly.mean P F X t ω' = Assembly.mean P F X l ω' := by
  intro ω' hω' t hlt
  have hng' : ¬ good l ω' := by
    have := good_meas l ω' ω ((mem_atom).1 hω')
    rwa [this]
  have key : ∀ m, ¬ good (l + m) ω' ∧ atom (F.σ (l + m)) ω' = atom (F.σ l) ω' := by
    intro m
    induction m with
    | zero => exact ⟨hng', rfl⟩
    | succ m ih =>
      exact ⟨fun h => ih.1 (good_mono _ _ h), (stop_frozen _ _ ih.1).trans ih.2⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlt
  exact Assembly.condE_eq_of_atom_eq P (key m).2 X

variable (s : Side n) {F : Filt (Omega n)} (hF : RectFilt F)
  (fA : Cube n → EuclideanSpace ℝ ι) (fD : Cube n → EuclideanSpace ℝ κ)

include hF in
/-- **Field `tail1_*`** (eq. (clean-tail) at `j = 1`) for one block of one side: at every good
endpoint, if that side is linearly clean (Definition 4.1), then
`E[⟪θ, X - g_t⟫² | F_t] ≤ 2M` for unit `θ`. The block is `T(A, D) = f` for a contraction `T`
(`blockA` or `blockD`). -/
theorem tail1_block {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : EuclideanSpace ℝ (ι ⊕ κ) →ₗ[ℝ] W) (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (f : Cube n → W)
    (hTf : ∀ x, T (pairVec (fA x) (fD x)) = f x) (X : Omega n → W)
    (hX : ∀ ω, X ω = f (s.pr ω)) {ell : ℕ} (hell : 1 ≤ ell)
    (hn : ∀ x, ‖f x‖ ≤ Rp (2 * ell)) (good : ℕ → Omega n → Prop)
    (hclean : ∀ t ω, good t ω → LinCleanOn s F fA fD (MP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ t ω, good t ω → ∀ θ : W, ‖θ‖ = 1 →
      condE (unif2 n) (F.σ t) (fun ω' => ⟪θ, X ω' - Assembly.mean (unif2 n) F X t ω'⟫ ^ 2) ω
        ≤ 2 * MP (2 * ell) := by
  intro t ω hg θ hθ
  have hr : 1 ≤ 2 * ell := by omega
  have hm := mean_side s hF f X hX t ω
  have e : X = fun ω => f (s.pr ω) := funext hX
  subst e
  rw [s.condE_eq (hF t) (fun x c => ⟪θ, f x - c⟫ ^ 2) (Assembly.mean (unif2 n) F _ t)
    (condE_meas _ _ _) ω, hm]
  have hc : LinClean (s.Q (F.σ t) ω) (fun x => pairVec (fA x.1) (fD x.1)) (MP (2 * ell))
      (δP (2 * ell)) := hclean t ω hg
  have hlin : LinClean (s.Q (F.σ t) ω) (fun x => f x.1) (MP (2 * ell)) (δP (2 * ell)) :=
    linClean_block (s.Q (F.σ t) ω) (fun x => pairVec (fA x.1) (fD x.1)) hc T hT
      (fun x => f x.1) fun x => hTf x.1
  have hR : ∀ x : {x // x ∈ s.side (F.σ t) ω}, ‖f x.1‖ ≤ 2 * Rp (2 * ell) :=
    fun x => (hn x.1).trans (by have := Rp_pos (2 * ell); linarith)
  exact core_tail_one (s.Q (F.σ t) ω) (fun x => f x.1) hr hlin hR hθ.le

include hF in
/-- **Field `tail_*`** (eq. (clean-tail) at `j = 2p`, in the form `Interval.CleanTail` used by
Lemma 5.1) for one block of one side. At a good endpoint `l` the side is linearly clean and the
`F_l`-measurable direction `θ` is constant on the atom, so the conditional moment is the
one-sided moment of `clean_tail`. At a stopped endpoint the mean is frozen on the atom
(`stop_frozen`), the first disjunct. -/
theorem tail_block {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : EuclideanSpace ℝ (ι ⊕ κ) →ₗ[ℝ] W) (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (f : Cube n → W)
    (hTf : ∀ x, T (pairVec (fA x) (fD x)) = f x) (X : Omega n → W)
    (hX : ∀ ω, X ω = f (s.pr ω)) {ell : ℕ} (hell : 1 ≤ ell)
    (hn : ∀ x, ‖f x‖ ≤ Rp (2 * ell)) (good : ℕ → Omega n → Prop)
    (good_meas : ∀ t, Meas (F.σ t) (good t)) (good_mono : ∀ t ω, good (t + 1) ω → good t ω)
    (stop_frozen : ∀ t ω, ¬ good t ω → atom (F.σ (t + 1)) ω = atom (F.σ t) ω)
    (hclean : ∀ t ω, good t ω → LinCleanOn s F fA fD (MP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ l < 2 ^ ell, Interval.CleanTail (unif2 n) F X (Assembly.mean (unif2 n) F X)
      (2 * pP (2 * ell)) (MP (2 * ell)) l := by
  intro l _ ω
  by_cases hg : good l ω
  · right
    intro θ hθm hθ
    have hr : 1 ≤ 2 * ell := by omega
    have hm := mean_side s hF f X hX l ω
    have e : X = fun ω => f (s.pr ω) := funext hX
    subst e
    have hcm : Meas (F.σ l) (fun ω' => (θ ω', Assembly.mean (unif2 n) F
        (fun ω => f (s.pr ω)) l ω')) := fun ω₁ ω₂ h =>
      Prod.ext (hθm ω₁ ω₂ h) (condE_meas _ _ _ ω₁ ω₂ h)
    rw [s.condMom_eq (hF l) (fun x c => ⟪c.1, f x - c.2⟫ ^ 2) _ hcm, hm]
    have hc : LinClean (s.Q (F.σ l) ω) (fun x => pairVec (fA x.1) (fD x.1)) (MP (2 * ell))
        (δP (2 * ell)) := hclean l ω hg
    have hlin : LinClean (s.Q (F.σ l) ω) (fun x => f x.1) (MP (2 * ell)) (δP (2 * ell)) :=
      linClean_block (s.Q (F.σ l) ω) (fun x => pairVec (fA x.1) (fD x.1)) hc T hT
        (fun x => f x.1) fun x => hTf x.1
    have hR : ∀ x : {x // x ∈ s.side (F.σ l) ω}, ‖f x.1‖ ≤ 2 * Rp (2 * ell) :=
      fun x => (hn x.1).trans (by have := Rp_pos (2 * ell); linarith)
    exact core_tail (s.Q (F.σ l) ω) (fun x => f x.1) hr hlin hR (hθ ω).le
      (by unfold pP; omega) le_rfl
  · left
    exact frozen_of_not_good (unif2 n) F X good good_meas good_mono stop_frozen hg

/-- The pair `(c₁, c₂) ↦ E[(A - c₁)(D - c₂)ᵀ]` integrand. -/
def covInt (c : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) (x : Cube n) : Matrix ι κ ℝ :=
  vecMulVec (⇑(fA x) - ⇑c.1) (⇑(fD x) - ⇑c.2)

include hF in
/-- On a rectangle atom, `C_t = cov_t` is the cross-covariance of the one-sided law. -/
theorem cov_side (XA : Omega n → EuclideanSpace ℝ ι) (XD : Omega n → EuclideanSpace ℝ κ)
    (hXA : ∀ ω, XA ω = fA (s.pr ω)) (hXD : ∀ ω, XD ω = fD (s.pr ω)) (t : ℕ) (ω : Omega n) :
    Assembly.cov (unif2 n) F XA XD t ω = E (s.Q (F.σ t) ω) (fun x => vecMulVec
      (⇑(fA x.1) - ⇑(E (s.Q (F.σ t) ω) (fun x => fA x.1)))
      (⇑(fD x.1) - ⇑(E (s.Q (F.σ t) ω) (fun x => fD x.1)))) := by
  have hma := mean_side s hF fA XA hXA t ω
  have hmd := mean_side s hF fD XD hXD t ω
  have e1 : XA = fun ω => fA (s.pr ω) := funext hXA
  have e2 : XD = fun ω => fD (s.pr ω) := funext hXD
  subst e1 e2
  rw [Assembly.cov_eq_condE]
  have hcm : Meas (F.σ t) (fun ω' => (Assembly.mean (unif2 n) F (fun ω => fA (s.pr ω)) t ω',
      Assembly.mean (unif2 n) F (fun ω => fD (s.pr ω)) t ω')) := fun ω₁ ω₂ h =>
    Prod.ext (condE_meas _ _ _ ω₁ ω₂ h) (condE_meas _ _ _ ω₁ ω₂ h)
  have h := s.condE_eq (hF t) (fun x c => covInt fA fD c x) _ hcm ω
  simp only [covInt] at h
  rw [h, hma, hmd]

/-- The one-sided cross-covariance is `Cleanup.covOn` of the pair on the event `True`. -/
theorem covE_eq_covOn {α : Type} [Fintype α] (Q : FinProb α) (gA : α → EuclideanSpace ℝ ι)
    (gD : α → EuclideanSpace ℝ κ) :
    E Q (fun x => vecMulVec (⇑(gA x) - ⇑(E Q gA)) (⇑(gD x) - ⇑(E Q gD)))
      = covOn Q bPair (fun _ => True) (fun x => pairVec (gA x) (gD x)) := by
  ext i j
  rw [E_mat_apply]
  simp only [covOn, Matrix.of_apply, cmean_true, coordA_bPair, coordD_bPair, vecMulVec_apply,
    Pi.sub_apply, PiLp.sub_apply, E_euclid_apply, pairVec_inl, pairVec_inr]

theorem norm_pairVec_le {R : ℝ} {a : EuclideanSpace ℝ ι} {d : EuclideanSpace ℝ κ}
    (ha : ‖a‖ ≤ R) (hd : ‖d‖ ≤ R) : ‖pairVec a d‖ ≤ 2 * R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans ha
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_pairVec_sq]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  nlinarith

include hF in
/-- **Fields `ball0`, `ball1`**: at a good endpoint where the side is linearly clean,
`‖C_t‖_op ≤ 2M ≤ L` (Section 4, "the combined covariance has operator norm at most `2M`",
`Cleanup.parent_cov_opNorm` on the one-sided law). -/
theorem ball_side (XA : Omega n → EuclideanSpace ℝ ι) (XD : Omega n → EuclideanSpace ℝ κ)
    (hXA : ∀ ω, XA ω = fA (s.pr ω)) (hXD : ∀ ω, XD ω = fD (s.pr ω)) {ell : ℕ} (hell : 1 ≤ ell)
    (hnA : ∀ x, ‖fA x‖ ≤ Rp (2 * ell)) (hnD : ∀ x, ‖fD x‖ ≤ Rp (2 * ell))
    (good : ℕ → Omega n → Prop)
    (hclean : ∀ t ω, good t ω → LinCleanOn s F fA fD (MP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ t ω, good t ω → ‖Assembly.cov (unif2 n) F XA XD t ω‖ ≤ LP (2 * ell) := by
  intro t ω hg
  have hr : 1 ≤ 2 * ell := by omega
  rw [cov_side s hF fA fD XA XD hXA hXD t ω,
    covE_eq_covOn (s.Q (F.σ t) ω) (fun x => fA x.1) (fun x => fD x.1)]
  have hc : LinClean (s.Q (F.σ t) ω) (fun x => pairVec (fA x.1) (fD x.1)) (MP (2 * ell))
      (δP (2 * ell)) := hclean t ω hg
  have hP : ∀ x : {x // x ∈ s.side (F.σ t) ω}, ‖pairVec (fA x.1) (fD x.1)‖ ≤ 2 * Rp (2 * ell) :=
    fun x => norm_pairVec_le (hnA x.1) (hnD x.1)
  have hK := centred_le (s.Q (F.σ t) ω) _ hP
  have htail : ∀ θ : EuclideanSpace ℝ (ι ⊕ κ), ‖θ‖ ≤ 1 →
      Pr (s.Q (F.σ t) ω) (fun x => √(MP (2 * ell)) < |proj (s.Q (F.σ t) ω)
        (fun x => pairVec (fA x.1) (fD x.1)) θ x|) ≤ 2 * δP (2 * ell) :=
    fun θ hθ => hc.tail (s.Q (F.σ t) ω) (p := pP (2 * ell)) hK (MP_ge_one _ hr) (K_ge_one _)
      (δP_pos _) (by unfold pP; omega) (tiny_one _ hr) θ hθ
  have h := parent_cov_opNorm (s.Q (F.σ t) ω) bPair hK
    (le_trans zero_le_one (MP_ge_one _ hr)) (δP_pos _) (δP_le_one _) htail
    (child_param_sqrt _ hr)
  have := MP_ge_one _ hr
  unfold LP
  linarith

include hF in
/-- **Fields `var_X`, `var_Y`** (eq. (clean-var), Definition 4.1): at a good endpoint where the
side is clean, `Var(⟪G, (A - a)(D - b)ᵀ⟫ | F_t) ≤ 16 L²` for unit Frobenius `G`. -/
theorem var_side (XA : Omega n → EuclideanSpace ℝ ι) (XD : Omega n → EuclideanSpace ℝ κ)
    (hXA : ∀ ω, XA ω = fA (s.pr ω)) (hXD : ∀ ω, XD ω = fD (s.pr ω)) {ell : ℕ}
    (good : ℕ → Omega n → Prop)
    (hclean : ∀ t ω, good t ω →
      CleanOn s F fA fD (MP (2 * ell)) (LP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ t ω, good t ω → ∀ G : Matrix ι κ ℝ, frobSq G = 1 →
      condE (unif2 n) (F.σ t) (fun ω' => (frobInner G (vecMulVec
          (⇑(XA ω') - ⇑(Assembly.mean (unif2 n) F XA t ω'))
          (⇑(XD ω') - ⇑(Assembly.mean (unif2 n) F XD t ω')))
          - frobInner G (Assembly.cov (unif2 n) F XA XD t ω')) ^ 2) ω
        ≤ 16 * LP (2 * ell) ^ 2 := by
  intro t ω hg G hG
  have hcov := cov_side s hF fA fD XA XD hXA hXD t ω
  have hma := mean_side s hF fA XA hXA t ω
  have hmd := mean_side s hF fD XD hXD t ω
  have hcl : CleanSide (s.side (F.σ t) ω) (s.ne _ ω) fA fD (MP (2 * ell)) (LP (2 * ell))
      (δP (2 * ell)) := hclean t ω hg
  have e1 : XA = fun ω => fA (s.pr ω) := funext hXA
  have e2 : XD = fun ω => fD (s.pr ω) := funext hXD
  subst e1 e2
  have hcm : Meas (F.σ t) (fun ω' => ((Assembly.mean (unif2 n) F (fun ω => fA (s.pr ω)) t ω',
      Assembly.mean (unif2 n) F (fun ω => fD (s.pr ω)) t ω'),
      Assembly.cov (unif2 n) F (fun ω => fA (s.pr ω)) (fun ω => fD (s.pr ω)) t ω')) :=
    fun ω₁ ω₂ h => by
      refine Prod.ext (Prod.ext (condE_meas _ _ _ ω₁ ω₂ h) (condE_meas _ _ _ ω₁ ω₂ h)) ?_
      simp only
      rw [Assembly.cov_eq_condE (unif2 n) F _ _ t ω₁, Assembly.cov_eq_condE (unif2 n) F _ _ t ω₂]
      exact condE_meas _ _ _ ω₁ ω₂ h
  have h := s.condE_eq (hF t)
    (fun x c => (frobInner G (covInt fA fD c.1 x) - frobInner G c.2) ^ 2) _ hcm ω
  simp only [covInt] at h
  rw [h, hma, hmd, hcov]
  set Q := s.Q (F.σ t) ω
  have hY : Ycov Q G (fun x => coordA bPair (pairVec (fA x.1) (fD x.1)))
      (fun x => coordD bPair (pairVec (fA x.1) (fD x.1)))
      = fun x => frobInner G (vecMulVec (⇑(fA x.1) - ⇑(E Q (fun x => fA x.1)))
          (⇑(fD x.1) - ⇑(E Q (fun x => fD x.1)))) := by
    funext x
    unfold Ycov meanV
    congr 1
    ext i j
    simp [vecMulVec_apply, coordA_bPair, coordD_bPair, E_euclid_apply]
  have hv : E Q (fun x => (Ycov Q G (fun x => coordA bPair (pairVec (fA x.1) (fD x.1)))
      (fun x => coordD bPair (pairVec (fA x.1) (fD x.1))) x
      - E Q (Ycov Q G (fun x => coordA bPair (pairVec (fA x.1) (fD x.1)))
      (fun x => coordD bPair (pairVec (fA x.1) (fD x.1))))) ^ 2) ≤ 16 * LP (2 * ell) ^ 2 :=
    hcl.2 G hG
  rw [hY, E_frobInner] at hv
  exact hv

end Fields

/-! ## Part 7. Fields `a_sq … v_sq`, `phi0`, `phi1` from Lemma 3.1 and eq. (phi-bound) -/

section Hyper

variable {n : ℕ} (s : Side n) {F : Filt (Omega n)} (hF : RectFilt F)

theorem Bpar_cast (d r : ℕ) : ((Bpar d r : ℕ) : ℝ) = BP d r := by
  unfold Bpar BP; push_cast; ring

theorem LP_ge_one (r : ℕ) (hr : 1 ≤ r) : 1 ≤ LP r := by
  have := MP_ge_one r hr; unfold LP; linarith

/-- `J = J_A + J_B ≤ 4B` gives `J_A ≤ 4B` and `J_B ≤ 4B` (information is nonnegative). -/
theorem info_le_of_sum {SA SB : Finset (Cube n)} (hA : SA.Nonempty) (hB : SB.Nonempty) {B : ℝ}
    (h : info SA + info SB ≤ 4 * B) : info SA ≤ 4 * B ∧ info SB ≤ 4 * B :=
  ⟨by linarith [info_nonneg hB], by linarith [info_nonneg hA]⟩

include hF in
theorem mean_vavg {W : Type} [AddCommGroup W] [Module ℝ W] (f : Cube n → W) (X : Omega n → W)
    (hX : ∀ ω, X ω = f (s.pr ω)) (t : ℕ) (ω : Omega n) :
    Assembly.mean (unif2 n) F X t ω = vavg (s.side (F.σ t) ω) f := by
  rw [mean_side s hF f X hX t ω]
  exact E_unifOn _ _ f

include hF in
/-- **Fields `a_sq`, `u_sq`** (eq. (slice)): `‖a_t‖² ≤ 8B` at every node with `J_A ≤ 4B`
(for Bob, `J_B ≤ 4B`). -/
theorem a_sq_side {I : Finset (Fin n)} (X : Omega n → EuclideanSpace ℝ (Fin n))
    (hX : ∀ ω, X ω = Avec I (s.pr ω)) {B : ℝ}
    (hJ : ∀ t ω, info (s.side (F.σ t) ω) ≤ 4 * B) :
    ∀ t ω, ‖Assembly.mean (unif2 n) F X t ω‖ ^ 2 ≤ 8 * B := by
  intro t ω
  rw [mean_vavg s hF (Avec I) X hX t ω]
  obtain ⟨h1, h2, h3⟩ := slice_bound (I := I) (s.ne (F.σ t) ω) (hJ t ω)
  linarith

include hF in
/-- **Fields `b_sq`, `v_sq`** (Lemma 3.1 (i)): `‖b_t‖² ≤ B` at every node with `J_A ≤ 4B`, at
`k = 2`, `B = 2^21 d r³`, `s = sParam 2 B`. -/
theorem b_sq_side {J0 : Finset (Fin n)} {d ell : ℕ} (hd : 1 ≤ d) (hell : 2 ≤ ell)
    (X : Omega n → EuclideanSpace ℝ (DIdx n 2 J0))
    (hX : ∀ ω, X ω = Dvec 2 J0 (sParam 2 (Bpar d (2 * ell))) (s.pr ω))
    (hJ : ∀ t ω, info (s.side (F.σ t) ω) ≤ 4 * BP d (2 * ell)) :
    ∀ t ω, ‖Assembly.mean (unif2 n) F X t ω‖ ^ 2 ≤ BP d (2 * ell) := by
  intro t ω
  rw [mean_vavg s hF _ X hX t ω]
  have hJ' : info (s.side (F.σ t) ω) ≤ 4 * ((Bpar d (2 * ell) : ℕ) : ℝ) := by
    rw [Bpar_cast]; exact hJ t ω
  have h := mean_D_bound (k := 2) (J0 := J0) (by norm_num) (one_le_Bpar hd (by omega))
    (s.ne (F.σ t) ω) hJ'
  rwa [Bpar_cast] at h

include hF in
/-- On a rectangle atom, `C_t` is the matrix `C0mat` of Hypercube.lean on the side. -/
theorem cov_eq_C0mat {I J0 : Finset (Fin n)} {k : ℕ} {sc : ℝ}
    (XA : Omega n → EuclideanSpace ℝ (Fin n)) (XD : Omega n → EuclideanSpace ℝ (DIdx n k J0))
    (hXA : ∀ ω, XA ω = Avec I (s.pr ω)) (hXD : ∀ ω, XD ω = Dvec k J0 sc (s.pr ω))
    (t : ℕ) (ω : Omega n) :
    Assembly.cov (unif2 n) F XA XD t ω = C0mat k I J0 sc (s.side (F.σ t) ω) := by
  rw [cov_side s hF (Avec I) (Dvec k J0 sc) XA XD hXA hXD t ω,
    s.E_Q _ _ (Avec I), s.E_Q _ _ (Dvec k J0 sc)]
  ext i j
  rw [E_mat_apply]
  have h := s.E_Q (F.σ t) ω (fun x =>
    (Avec I x - vavg (s.side (F.σ t) ω) (Avec I)) i
      * (Dvec k J0 sc x - vavg (s.side (F.σ t) ω) (Dvec k J0 sc)) j)
  simp only [PiLp.sub_apply] at h
  simp only [C0mat, crossMat, ← vavg_real_eq_avgOn, vecMulVec_apply, Pi.sub_apply,
    PiLp.sub_apply]
  exact h

include hF in
/-- **Fields `phi0`, `phi1`** (eq. (phi-bound)): `Φ(C_t) ≤ 14 L B` at every node with
`J_A ≤ 4B` (Bob: `J_B ≤ 4B`), at `k = 2` and the parameters of eq. (params). -/
theorem phi_side {I J0 : Finset (Fin n)} (hIJ : Disjoint I J0) {d ell : ℕ} (hd : 1 ≤ d)
    (hell : 2 ≤ ell) (XA : Omega n → EuclideanSpace ℝ (Fin n))
    (XD : Omega n → EuclideanSpace ℝ (DIdx n 2 J0)) (hXA : ∀ ω, XA ω = Avec I (s.pr ω))
    (hXD : ∀ ω, XD ω = Dvec 2 J0 (sParam 2 (Bpar d (2 * ell))) (s.pr ω))
    (hJ : ∀ t ω, info (s.side (F.σ t) ω) ≤ 4 * BP d (2 * ell)) :
    ∀ t ω, matPot (LP (2 * ell)) (Assembly.cov (unif2 n) F XA XD t ω)
      ≤ 14 * LP (2 * ell) * BP d (2 * ell) := by
  intro t ω
  rw [cov_eq_C0mat s hF XA XD hXA hXD t ω]
  have hJ' : info (s.side (F.σ t) ω) ≤ 4 * ((Bpar d (2 * ell) : ℕ) : ℝ) := by
    rw [Bpar_cast]; exact hJ t ω
  have h := (phi_bound (k := 2) (I := I) (J0 := J0) (by norm_num) hIJ
    (one_le_Bpar hd (by omega)) (LP_ge_one (2 * ell) (by omega)) (s.ne (F.σ t) ω) hJ').2
  rwa [Bpar_cast] at h

end Hyper

/-! ## Part 8. One theorem per `RefinedRun` field family, in the field's exact type

Alice's vectors are `XA ω = fA ω.1`, `XD ω = fD ω.1`; Bob's are `YA ω = gA ω.2`,
`YD ω = gD ω.2`. The law is `unif2 n`, and `F` is a rectangle filtration. The hypotheses are
the paper's one-sided notions: `LinCleanA`/`CleanA` (resp. `…B`) at good endpoints, and
`J_A ≤ 4B`, `J_B ≤ 4B` at every node. -/

section FieldForms

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {F : Filt (Omega n)} (hF : RectFilt F)
variable {fA gA : Cube n → EuclideanSpace ℝ ι} {fD gD : Cube n → EuclideanSpace ℝ κ}
variable {XA YA : Omega n → EuclideanSpace ℝ ι} {XD YD : Omega n → EuclideanSpace ℝ κ}
variable (hXA : ∀ ω, XA ω = fA ω.1) (hXD : ∀ ω, XD ω = fD ω.1)
  (hYA : ∀ ω, YA ω = gA ω.2) (hYD : ∀ ω, YD ω = gD ω.2)
variable {ell : ℕ} (good : ℕ → Omega n → Prop)

include hF hXA in
/-- Field `tail1_XA`. -/
theorem tail1_XA_of_clean (hell : 1 ≤ ell) (hnA : ∀ x, ‖fA x‖ ≤ Rp (2 * ell))
    (hclean : ∀ t ω, good t ω → LinCleanA F fA fD (MP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ t ω, good t ω → ∀ θ : EuclideanSpace ℝ ι, ‖θ‖ = 1 →
      condE (unif2 n) (F.σ t) (fun ω' => ⟪θ, XA ω' - Assembly.mean (unif2 n) F XA t ω'⟫ ^ 2) ω
        ≤ 2 * MP (2 * ell) :=
  tail1_block Side.A hF fA fD blockA norm_blockA_le fA (fun x => blockA_pairVec _ _) XA hXA
    hell hnA good hclean

include hF hXD in
/-- Field `tail1_XD`. -/
theorem tail1_XD_of_clean (hell : 1 ≤ ell) (hnD : ∀ x, ‖fD x‖ ≤ Rp (2 * ell))
    (hclean : ∀ t ω, good t ω → LinCleanA F fA fD (MP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ t ω, good t ω → ∀ θ : EuclideanSpace ℝ κ, ‖θ‖ = 1 →
      condE (unif2 n) (F.σ t) (fun ω' => ⟪θ, XD ω' - Assembly.mean (unif2 n) F XD t ω'⟫ ^ 2) ω
        ≤ 2 * MP (2 * ell) :=
  tail1_block Side.A hF fA fD blockD norm_blockD_le fD (fun x => blockD_pairVec _ _) XD hXD
    hell hnD good hclean

include hF hYA in
/-- Field `tail1_YA`. -/
theorem tail1_YA_of_clean (hell : 1 ≤ ell) (hnA : ∀ y, ‖gA y‖ ≤ Rp (2 * ell))
    (hclean : ∀ t ω, good t ω → LinCleanB F gA gD (MP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ t ω, good t ω → ∀ θ : EuclideanSpace ℝ ι, ‖θ‖ = 1 →
      condE (unif2 n) (F.σ t) (fun ω' => ⟪θ, YA ω' - Assembly.mean (unif2 n) F YA t ω'⟫ ^ 2) ω
        ≤ 2 * MP (2 * ell) :=
  tail1_block Side.B hF gA gD blockA norm_blockA_le gA (fun x => blockA_pairVec _ _) YA hYA
    hell hnA good hclean

include hF hYD in
/-- Field `tail1_YD`. -/
theorem tail1_YD_of_clean (hell : 1 ≤ ell) (hnD : ∀ y, ‖gD y‖ ≤ Rp (2 * ell))
    (hclean : ∀ t ω, good t ω → LinCleanB F gA gD (MP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ t ω, good t ω → ∀ θ : EuclideanSpace ℝ κ, ‖θ‖ = 1 →
      condE (unif2 n) (F.σ t) (fun ω' => ⟪θ, YD ω' - Assembly.mean (unif2 n) F YD t ω'⟫ ^ 2) ω
        ≤ 2 * MP (2 * ell) :=
  tail1_block Side.B hF gA gD blockD norm_blockD_le gD (fun x => blockD_pairVec _ _) YD hYD
    hell hnD good hclean

include hF hXA in
/-- Field `tail_a`. -/
theorem tail_a_of_clean (hell : 1 ≤ ell) (hnA : ∀ x, ‖fA x‖ ≤ Rp (2 * ell))
    (good_meas : ∀ t, Meas (F.σ t) (good t)) (good_mono : ∀ t ω, good (t + 1) ω → good t ω)
    (stop_frozen : ∀ t ω, ¬ good t ω → atom (F.σ (t + 1)) ω = atom (F.σ t) ω)
    (hclean : ∀ t ω, good t ω → LinCleanA F fA fD (MP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ l < 2 ^ ell, Interval.CleanTail (unif2 n) F XA (Assembly.mean (unif2 n) F XA)
      (2 * pP (2 * ell)) (MP (2 * ell)) l :=
  tail_block Side.A hF fA fD blockA norm_blockA_le fA (fun x => blockA_pairVec _ _) XA hXA
    hell hnA good good_meas good_mono stop_frozen hclean

include hF hXD in
/-- Field `tail_b`. -/
theorem tail_b_of_clean (hell : 1 ≤ ell) (hnD : ∀ x, ‖fD x‖ ≤ Rp (2 * ell))
    (good_meas : ∀ t, Meas (F.σ t) (good t)) (good_mono : ∀ t ω, good (t + 1) ω → good t ω)
    (stop_frozen : ∀ t ω, ¬ good t ω → atom (F.σ (t + 1)) ω = atom (F.σ t) ω)
    (hclean : ∀ t ω, good t ω → LinCleanA F fA fD (MP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ l < 2 ^ ell, Interval.CleanTail (unif2 n) F XD (Assembly.mean (unif2 n) F XD)
      (2 * pP (2 * ell)) (MP (2 * ell)) l :=
  tail_block Side.A hF fA fD blockD norm_blockD_le fD (fun x => blockD_pairVec _ _) XD hXD
    hell hnD good good_meas good_mono stop_frozen hclean

include hF hYA in
/-- Field `tail_u`. -/
theorem tail_u_of_clean (hell : 1 ≤ ell) (hnA : ∀ y, ‖gA y‖ ≤ Rp (2 * ell))
    (good_meas : ∀ t, Meas (F.σ t) (good t)) (good_mono : ∀ t ω, good (t + 1) ω → good t ω)
    (stop_frozen : ∀ t ω, ¬ good t ω → atom (F.σ (t + 1)) ω = atom (F.σ t) ω)
    (hclean : ∀ t ω, good t ω → LinCleanB F gA gD (MP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ l < 2 ^ ell, Interval.CleanTail (unif2 n) F YA (Assembly.mean (unif2 n) F YA)
      (2 * pP (2 * ell)) (MP (2 * ell)) l :=
  tail_block Side.B hF gA gD blockA norm_blockA_le gA (fun x => blockA_pairVec _ _) YA hYA
    hell hnA good good_meas good_mono stop_frozen hclean

include hF hYD in
/-- Field `tail_v`. -/
theorem tail_v_of_clean (hell : 1 ≤ ell) (hnD : ∀ y, ‖gD y‖ ≤ Rp (2 * ell))
    (good_meas : ∀ t, Meas (F.σ t) (good t)) (good_mono : ∀ t ω, good (t + 1) ω → good t ω)
    (stop_frozen : ∀ t ω, ¬ good t ω → atom (F.σ (t + 1)) ω = atom (F.σ t) ω)
    (hclean : ∀ t ω, good t ω → LinCleanB F gA gD (MP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ l < 2 ^ ell, Interval.CleanTail (unif2 n) F YD (Assembly.mean (unif2 n) F YD)
      (2 * pP (2 * ell)) (MP (2 * ell)) l :=
  tail_block Side.B hF gA gD blockD norm_blockD_le gD (fun x => blockD_pairVec _ _) YD hYD
    hell hnD good good_meas good_mono stop_frozen hclean

include hF hXA hXD in
/-- Field `ball0`. -/
theorem ball0_of_clean (hell : 1 ≤ ell) (hnA : ∀ x, ‖fA x‖ ≤ Rp (2 * ell))
    (hnD : ∀ x, ‖fD x‖ ≤ Rp (2 * ell))
    (hclean : ∀ t ω, good t ω → LinCleanA F fA fD (MP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ t ω, good t ω → ‖Assembly.cov (unif2 n) F XA XD t ω‖ ≤ LP (2 * ell) :=
  ball_side Side.A hF fA fD XA XD hXA hXD hell hnA hnD good hclean

include hF hYA hYD in
/-- Field `ball1`. -/
theorem ball1_of_clean (hell : 1 ≤ ell) (hnA : ∀ y, ‖gA y‖ ≤ Rp (2 * ell))
    (hnD : ∀ y, ‖gD y‖ ≤ Rp (2 * ell))
    (hclean : ∀ t ω, good t ω → LinCleanB F gA gD (MP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ t ω, good t ω → ‖Assembly.cov (unif2 n) F YA YD t ω‖ ≤ LP (2 * ell) :=
  ball_side Side.B hF gA gD YA YD hYA hYD hell hnA hnD good hclean

include hF hXA hXD in
/-- Field `var_X`. -/
theorem var_X_of_clean
    (hclean : ∀ t ω, good t ω →
      CleanA F fA fD (MP (2 * ell)) (LP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ t ω, good t ω → ∀ G : Matrix ι κ ℝ, frobSq G = 1 →
      condE (unif2 n) (F.σ t) (fun ω' => (frobInner G (vecMulVec
          (⇑(XA ω') - ⇑(Assembly.mean (unif2 n) F XA t ω'))
          (⇑(XD ω') - ⇑(Assembly.mean (unif2 n) F XD t ω')))
          - frobInner G (Assembly.cov (unif2 n) F XA XD t ω')) ^ 2) ω
        ≤ 16 * LP (2 * ell) ^ 2 :=
  var_side Side.A hF fA fD XA XD hXA hXD good hclean

include hF hYA hYD in
/-- Field `var_Y`. -/
theorem var_Y_of_clean
    (hclean : ∀ t ω, good t ω →
      CleanB F gA gD (MP (2 * ell)) (LP (2 * ell)) (δP (2 * ell)) t ω) :
    ∀ t ω, good t ω → ∀ G : Matrix ι κ ℝ, frobSq G = 1 →
      condE (unif2 n) (F.σ t) (fun ω' => (frobInner G (vecMulVec
          (⇑(YA ω') - ⇑(Assembly.mean (unif2 n) F YA t ω'))
          (⇑(YD ω') - ⇑(Assembly.mean (unif2 n) F YD t ω')))
          - frobInner G (Assembly.cov (unif2 n) F YA YD t ω')) ^ 2) ω
        ≤ 16 * LP (2 * ell) ^ 2 :=
  var_side Side.B hF gA gD YA YD hYA hYD good hclean

/-- Cleanliness implies linear cleanliness (first conjunct of Definition 4.1). -/
theorem CleanOn.lin {s : Side n} {M L δ : ℝ} {t : ℕ} {ω : Omega n}
    (h : CleanOn s F fA fD M L δ t ω) : LinCleanOn s F fA fD M δ t ω := h.1

end FieldForms

/-! ## Part 9. Fields `a_sq … v_sq`, `phi0`, `phi1` at `k = 2`

Here `ι = Fin n` (`A(x) = Avec I x`, rows outside `I` zero), `κ = DIdx n 2 J₀`
(`D(x) = Dvec 2 J₀ s x`, `s = sParam 2 B = 256`), `B = Bpar d r = 2^21 d r³`, `r = 2ℓ`. -/

section FieldFormsK2

variable {n : ℕ} {F : Filt (Omega n)} (hF : RectFilt F) {I J0 : Finset (Fin n)} {d ell : ℕ}
variable {XA YA : Omega n → EuclideanSpace ℝ (Fin n)}
  {XD YD : Omega n → EuclideanSpace ℝ (DIdx n 2 J0)}
variable (hXA : ∀ ω, XA ω = Avec I ω.1)
  (hXD : ∀ ω, XD ω = Dvec 2 J0 (sParam 2 (Bpar d (2 * ell))) ω.1)
  (hYA : ∀ ω, YA ω = Avec I ω.2)
  (hYD : ∀ ω, YD ω = Dvec 2 J0 (sParam 2 (Bpar d (2 * ell))) ω.2)

/-- Lemma 4.1's `J = J_A + J_B ≤ 4B` at every node gives both one-sided bounds. -/
theorem info_sides_of_J
    (hJ : ∀ t ω, info (sideA (F.σ t) ω) + info (sideB (F.σ t) ω) ≤ 4 * BP d (2 * ell)) :
    (∀ t ω, info (sideA (F.σ t) ω) ≤ 4 * BP d (2 * ell)) ∧
      (∀ t ω, info (sideB (F.σ t) ω) ≤ 4 * BP d (2 * ell)) :=
  ⟨fun t ω => (info_le_of_sum (sideA_nonempty _ ω) (sideB_nonempty _ ω) (hJ t ω)).1,
    fun t ω => (info_le_of_sum (sideA_nonempty _ ω) (sideB_nonempty _ ω) (hJ t ω)).2⟩

include hF hXA in
/-- Field `a_sq`. -/
theorem a_sq_of_info (hJA : ∀ t ω, info (sideA (F.σ t) ω) ≤ 4 * BP d (2 * ell)) :
    ∀ t ω, ‖Assembly.mean (unif2 n) F XA t ω‖ ^ 2 ≤ 8 * BP d (2 * ell) :=
  a_sq_side Side.A hF XA hXA hJA

include hF hYA in
/-- Field `u_sq`. -/
theorem u_sq_of_info (hJB : ∀ t ω, info (sideB (F.σ t) ω) ≤ 4 * BP d (2 * ell)) :
    ∀ t ω, ‖Assembly.mean (unif2 n) F YA t ω‖ ^ 2 ≤ 8 * BP d (2 * ell) :=
  a_sq_side Side.B hF YA hYA hJB

include hF hXD in
/-- Field `b_sq`. -/
theorem b_sq_of_info (hd : 1 ≤ d) (hell : 2 ≤ ell)
    (hJA : ∀ t ω, info (sideA (F.σ t) ω) ≤ 4 * BP d (2 * ell)) :
    ∀ t ω, ‖Assembly.mean (unif2 n) F XD t ω‖ ^ 2 ≤ BP d (2 * ell) :=
  b_sq_side Side.A hF hd hell XD hXD hJA

include hF hYD in
/-- Field `v_sq`. -/
theorem v_sq_of_info (hd : 1 ≤ d) (hell : 2 ≤ ell)
    (hJB : ∀ t ω, info (sideB (F.σ t) ω) ≤ 4 * BP d (2 * ell)) :
    ∀ t ω, ‖Assembly.mean (unif2 n) F YD t ω‖ ^ 2 ≤ BP d (2 * ell) :=
  b_sq_side Side.B hF hd hell YD hYD hJB

include hF hXA hXD in
/-- Field `phi0`. -/
theorem phi0_of_info (hIJ : Disjoint I J0) (hd : 1 ≤ d) (hell : 2 ≤ ell)
    (hJA : ∀ t ω, info (sideA (F.σ t) ω) ≤ 4 * BP d (2 * ell)) :
    ∀ t ω, matPot (LP (2 * ell)) (Assembly.cov (unif2 n) F XA XD t ω)
      ≤ 14 * LP (2 * ell) * BP d (2 * ell) :=
  phi_side Side.A hF hIJ hd hell XA XD hXA hXD hJA

include hF hYA hYD in
/-- Field `phi1`. -/
theorem phi1_of_info (hIJ : Disjoint I J0) (hd : 1 ≤ d) (hell : 2 ≤ ell)
    (hJB : ∀ t ω, info (sideB (F.σ t) ω) ≤ 4 * BP d (2 * ell)) :
    ∀ t ω, matPot (LP (2 * ell)) (Assembly.cov (unif2 n) F YA YD t ω)
      ≤ 14 * LP (2 * ell) * BP d (2 * ell) :=
  phi_side Side.B hF hIJ hd hell YA YD hYA hYD hJB

end FieldFormsK2

/-! ## Part 10. Type check against `Assembly.RefinedRun`

For a run on `Ω = Cube n × Cube n` with `P = unif2 n` and a rectangle filtration, each theorem
above proves exactly the type of the corresponding field (`type_of% S.field`). -/

section Check

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (S : Assembly.RefinedRun (Omega n) ι κ) (hP : S.P = unif2 n) (hF : RectFilt S.F)
variable {fA gA : Cube n → EuclideanSpace ℝ ι} {fD gD : Cube n → EuclideanSpace ℝ κ}
  (hXA : ∀ ω, S.XA ω = fA ω.1) (hXD : ∀ ω, S.XD ω = fD ω.1)
  (hYA : ∀ ω, S.YA ω = gA ω.2) (hYD : ∀ ω, S.YD ω = gD ω.2)
  (hnA : ∀ x, ‖fA x‖ ≤ Rp (2 * S.ell)) (hnD : ∀ x, ‖fD x‖ ≤ Rp (2 * S.ell))
  (hnA' : ∀ y, ‖gA y‖ ≤ Rp (2 * S.ell)) (hnD' : ∀ y, ‖gD y‖ ≤ Rp (2 * S.ell))
  (hcA : ∀ t ω, S.good t ω →
    CleanA S.F fA fD (MP (2 * S.ell)) (LP (2 * S.ell)) (δP (2 * S.ell)) t ω)
  (hcB : ∀ t ω, S.good t ω →
    CleanB S.F gA gD (MP (2 * S.ell)) (LP (2 * S.ell)) (δP (2 * S.ell)) t ω)

include hP hF hXA hXD hYA hYD hnA hnD hnA' hnD' hcA hcB in
/-- All twelve one-sided field families of a run on `unif2 n` with a rectangle filtration
follow from `CleanA`/`CleanB` at good endpoints. -/
theorem refinedRun_clean_fields :
    type_of% S.tail1_XA ∧ type_of% S.tail1_XD ∧ type_of% S.tail1_YA ∧ type_of% S.tail1_YD ∧
    type_of% S.tail_a ∧ type_of% S.tail_b ∧ type_of% S.tail_u ∧ type_of% S.tail_v ∧
    type_of% S.ball0 ∧ type_of% S.ball1 ∧ type_of% S.var_X ∧ type_of% S.var_Y := by
  have hell : 1 ≤ S.ell := by have := S.two_le_ell; omega
  have hlA := fun t ω h => (hcA t ω h).1
  have hlB := fun t ω h => (hcB t ω h).1
  rw [hP]
  exact ⟨tail1_XA_of_clean hF hXA S.good hell hnA hlA,
    tail1_XD_of_clean hF hXD S.good hell hnD hlA,
    tail1_YA_of_clean hF hYA S.good hell hnA' hlB,
    tail1_YD_of_clean hF hYD S.good hell hnD' hlB,
    tail_a_of_clean hF hXA S.good hell hnA S.good_meas S.good_mono S.stop_frozen hlA,
    tail_b_of_clean hF hXD S.good hell hnD S.good_meas S.good_mono S.stop_frozen hlA,
    tail_u_of_clean hF hYA S.good hell hnA' S.good_meas S.good_mono S.stop_frozen hlB,
    tail_v_of_clean hF hYD S.good hell hnD' S.good_meas S.good_mono S.stop_frozen hlB,
    ball0_of_clean hF hXA hXD S.good hell hnA hnD hlA,
    ball1_of_clean hF hYA hYD S.good hell hnA' hnD' hlB,
    var_X_of_clean hF hXA hXD S.good hcA,
    var_Y_of_clean hF hYA hYD S.good hcB⟩

end Check

section CheckK2

variable {n : ℕ} {I J0 : Finset (Fin n)}
variable (S : Assembly.RefinedRun (Omega n) (Fin n) (DIdx n 2 J0)) (hP : S.P = unif2 n)
  (hF : RectFilt S.F)
  (hXA : ∀ ω, S.XA ω = Avec I ω.1)
  (hXD : ∀ ω, S.XD ω = Dvec 2 J0 (sParam 2 (Bpar S.d (2 * S.ell))) ω.1)
  (hYA : ∀ ω, S.YA ω = Avec I ω.2)
  (hYD : ∀ ω, S.YD ω = Dvec 2 J0 (sParam 2 (Bpar S.d (2 * S.ell))) ω.2)
  (hIJ : Disjoint I J0)
  (hJ : ∀ t ω, info (sideA (S.F.σ t) ω) + info (sideB (S.F.σ t) ω) ≤ 4 * BP S.d (2 * S.ell))

include hP hF hXA hXD hYA hYD hIJ hJ in
/-- The six Lemma 3.1 / eq. (phi-bound) field families of a `k = 2` run on `unif2 n` with a
rectangle filtration follow from `J = J_A + J_B ≤ 4B` at every node. -/
theorem refinedRun_info_fields :
    type_of% S.a_sq ∧ type_of% S.b_sq ∧ type_of% S.u_sq ∧ type_of% S.v_sq ∧
    type_of% S.phi0 ∧ type_of% S.phi1 := by
  obtain ⟨hJA, hJB⟩ := info_sides_of_J hJ
  rw [hP]
  exact ⟨a_sq_of_info hF hXA hJA, b_sq_of_info hF hXD S.one_le_d S.two_le_ell hJA,
    u_sq_of_info hF hYA hJB, v_sq_of_info hF hYD S.one_le_d S.two_le_ell hJB,
    phi0_of_info hF hXA hXD hIJ S.one_le_d S.two_le_ell hJA,
    phi1_of_info hF hYA hYD hIJ S.one_le_d S.two_le_ell hJB⟩

end CheckK2

/-! ## Part 11. Definition 4.1 in plain terms

`LinCleanSide` is `Cleanup.LinClean` on the uniform law of the side `S`. Its events are exactly
the subsets `E ⊆ S`, of conditional probability `|E|/|S|`, and the conditional mean of
`(A - a, D - b)` on `E` is `(a_E - a, b_E - b)` with `a_E, b_E` the averages over `E`. -/

section Plain

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem pairVec_sub (a a' : EuclideanSpace ℝ ι) (d d' : EuclideanSpace ℝ κ) :
    pairVec a d - pairVec a' d' = pairVec (a - a') (d - d') := by
  ext k; cases k <;> rfl

theorem vavg_pairVec {α : Type} (E : Finset α) (fA : α → EuclideanSpace ℝ ι)
    (fD : α → EuclideanSpace ℝ κ) :
    vavg E (fun x => pairVec (fA x) (fD x)) = pairVec (vavg E fA) (vavg E fD) := by
  ext k
  cases k <;> simp [vavg, pairVec, WithLp.ofLp_sum]

theorem vavg_sub_const {α V : Type} [AddCommGroup V] [Module ℝ V] (E : Finset α)
    (hE : E.Nonempty) (f : α → V) (c : V) : vavg E (fun x => f x - c) = vavg E f - c := by
  simp only [vavg, sum_sub_distrib, sum_const, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hE.card_pos.ne'),
    one_smul]

variable (S : Finset (Cube n)) (hS : S.Nonempty)

/-- The subset of `S` carved out by an event on the side. -/
def evSet (Ev : {x // x ∈ S} → Prop) [DecidablePred Ev] : Finset (Cube n) :=
  (univ.filter Ev).map (Function.Embedding.subtype _)

theorem evSet_subset (Ev : {x // x ∈ S} → Prop) [DecidablePred Ev] : evSet S Ev ⊆ S := by
  intro y hy
  simp only [evSet, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype] at hy
  obtain ⟨x, _, rfl⟩ := hy
  exact x.2

theorem evSet_of_subset {E : Finset (Cube n)} (hE : E ⊆ S) :
    evSet S (fun x : {x // x ∈ S} => x.1 ∈ E) = E := by
  ext y
  simp only [evSet, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy; exact ⟨⟨y, hE hy⟩, hy, rfl⟩

theorem Pr_unifOn (Ev : {x // x ∈ S} → Prop) [DecidablePred Ev] :
    Pr (unifOn S hS) Ev = (evSet S Ev).card / S.card := by
  simp only [Pr, unifOn, sum_const, nsmul_eq_mul, evSet, card_map]
  ring

theorem esum_unifOn {V : Type} [AddCommGroup V] [Module ℝ V] (Ev : {x // x ∈ S} → Prop)
    [DecidablePred Ev] (g : Cube n → V) :
    esum (unifOn S hS) Ev (fun x => g x.1) = (S.card : ℝ)⁻¹ • ∑ y ∈ evSet S Ev, g y := by
  simp only [esum, unifOn, evSet, sum_map, Function.Embedding.coe_subtype, smul_sum]

theorem cmean_unifOn {V : Type} [AddCommGroup V] [Module ℝ V] (Ev : {x // x ∈ S} → Prop)
    [DecidablePred Ev] (hne : (evSet S Ev).Nonempty) (g : Cube n → V) :
    cmean (unifOn S hS) Ev (fun x => g x.1) = vavg (evSet S Ev) g := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have he : (0 : ℝ) < (evSet S Ev).card := by exact_mod_cast hne.card_pos
  rw [cmean, Pr_unifOn, esum_unifOn, smul_smul, vavg]
  congr 1
  field_simp

/-- **Definition 4.1 in plain terms** (for `δ > 0`): `S` is linearly clean iff every
`E ⊆ S` with `δ ≤ |E|/|S| ≤ 1/2` has `‖a_E - a‖² + ‖b_E - b‖² ≤ M`, where `a_E, b_E` and
`a, b` are the averages of `A, D` over `E` and over `S`. -/
theorem linCleanSide_iff (fA : Cube n → EuclideanSpace ℝ ι) (fD : Cube n → EuclideanSpace ℝ κ)
    {M δ : ℝ} (hδ : 0 < δ) :
    LinCleanSide S hS fA fD M δ ↔ ∀ E ⊆ S, δ ≤ (E.card : ℝ) / S.card →
      (E.card : ℝ) / S.card ≤ 1 / 2 →
      ‖vavg E fA - vavg S fA‖ ^ 2 + ‖vavg E fD - vavg S fD‖ ^ 2 ≤ M := by
  have hEX : E (unifOn S hS) (fun x => pairVec (fA x.1) (fD x.1))
      = pairVec (vavg S fA) (vavg S fD) := by
    rw [E_unifOn S hS (fun x => pairVec (fA x) (fD x)), vavg_pairVec]
  have key : ∀ (Ev : {x // x ∈ S} → Prop) [DecidablePred Ev], (evSet S Ev).Nonempty →
      ‖cmean (unifOn S hS) Ev (fun x => pairVec (fA x.1) (fD x.1)
        - E (unifOn S hS) (fun x => pairVec (fA x.1) (fD x.1)))‖ ^ 2
      = ‖vavg (evSet S Ev) fA - vavg S fA‖ ^ 2 + ‖vavg (evSet S Ev) fD - vavg S fD‖ ^ 2 := by
    intro Ev _ hne
    rw [hEX, cmean_unifOn S hS Ev hne (fun x => pairVec (fA x) (fD x) - pairVec (vavg S fA)
      (vavg S fD))]
    have : vavg (evSet S Ev) (fun x => pairVec (fA x) (fD x) - pairVec (vavg S fA) (vavg S fD))
        = pairVec (vavg (evSet S Ev) fA - vavg S fA) (vavg (evSet S Ev) fD - vavg S fD) := by
      simp only [pairVec_sub]
      rw [vavg_pairVec]
      congr 1
      · exact vavg_sub_const _ hne _ _
      · exact vavg_sub_const _ hne _ _
    rw [this, norm_pairVec_sq]
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  constructor
  · intro h E hE h1 h2
    have hne : E.Nonempty := by
      rw [← Finset.card_pos]
      by_contra h0
      have : E.card = 0 := by omega
      rw [this] at h1
      simp at h1
      linarith
    have hEv := evSet_of_subset S hE
    have hPr : δ ≤ Pr (unifOn S hS) (fun x : {x // x ∈ S} => x.1 ∈ E) := by
      rw [Pr_unifOn, hEv]; exact h1
    have hPr2 : Pr (unifOn S hS) (fun x : {x // x ∈ S} => x.1 ∈ E) ≤ 1 / 2 := by
      rw [Pr_unifOn, hEv]; exact h2
    have := h (fun x : {x // x ∈ S} => x.1 ∈ E) hPr hPr2
    rw [key _ (by rw [hEv]; exact hne), hEv] at this
    exact this
  · intro h Ev _ h1 h2
    rw [Pr_unifOn] at h1 h2
    have hne : (evSet S Ev).Nonempty := by
      rw [← Finset.card_pos]
      by_contra h0
      have : (evSet S Ev).card = 0 := by omega
      rw [this] at h1
      simp at h1
      linarith
    rw [key Ev hne]
    exact h _ (evSet_subset S Ev) h1 h2

end Plain

end XorFG.OneSided

#print axioms XorFG.OneSided.Side.condE_eq
#print axioms XorFG.OneSided.Side.condMom_eq
#print axioms XorFG.OneSided.linCleanSide_iff
#print axioms XorFG.OneSided.frozen_of_not_good
#print axioms XorFG.OneSided.tail1_block
#print axioms XorFG.OneSided.tail_block
#print axioms XorFG.OneSided.cov_side
#print axioms XorFG.OneSided.ball_side
#print axioms XorFG.OneSided.var_side
#print axioms XorFG.OneSided.a_sq_side
#print axioms XorFG.OneSided.b_sq_side
#print axioms XorFG.OneSided.cov_eq_C0mat
#print axioms XorFG.OneSided.phi_side
#print axioms XorFG.OneSided.tail1_XA_of_clean
#print axioms XorFG.OneSided.tail1_XD_of_clean
#print axioms XorFG.OneSided.tail1_YA_of_clean
#print axioms XorFG.OneSided.tail1_YD_of_clean
#print axioms XorFG.OneSided.tail_a_of_clean
#print axioms XorFG.OneSided.tail_b_of_clean
#print axioms XorFG.OneSided.tail_u_of_clean
#print axioms XorFG.OneSided.tail_v_of_clean
#print axioms XorFG.OneSided.ball0_of_clean
#print axioms XorFG.OneSided.ball1_of_clean
#print axioms XorFG.OneSided.var_X_of_clean
#print axioms XorFG.OneSided.var_Y_of_clean
#print axioms XorFG.OneSided.a_sq_of_info
#print axioms XorFG.OneSided.b_sq_of_info
#print axioms XorFG.OneSided.u_sq_of_info
#print axioms XorFG.OneSided.v_sq_of_info
#print axioms XorFG.OneSided.phi0_of_info
#print axioms XorFG.OneSided.phi1_of_info
#print axioms XorFG.OneSided.info_sides_of_J
#print axioms XorFG.OneSided.refinedRun_clean_fields
#print axioms XorFG.OneSided.refinedRun_info_fields
