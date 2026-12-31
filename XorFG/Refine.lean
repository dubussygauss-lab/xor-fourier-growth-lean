import XorFG.Assembly
import XorFG.Protocol
import XorFG.OneSided

/-!
# The slot refinement algorithm of Section 4 (Correia), built from a protocol (k = 2)

From a deterministic protocol `p` of cost `≤ d` on `n` bits, a row set `I` (`J₀ = [n] \ I`)
and a sign vector `η`, the refined rectangle-split tree of Section 4 is the run of a message
policy on `Ω = Cube n × Cube n` (`Prm.pol`, `Prm.run`). Its message-level filtration is
`Prm.Fm`; the slot filtration `Prm.F` samples it at the slot endpoints `t N`
(`N = 2^n + 1` messages per slot: the merged Step (1) message, then `2^n` cleanup rounds).

Every field of `Assembly.RefinedRun` is proved (`toRefinedRun`). The conditional-moment fields
pass through the interface `OneSidedHyp` (one-sided cleanliness `SideClean` at good endpoints,
`J_A + J_B ≤ 4B` everywhere), which `XorFG.OneSided` discharges (`oneSided_discharge`).

Main results: `level_two` (deterministic) and `level_two_rand` (randomized):
`L_{1,2}(h) ≤ 2^103 d ℓ⁹`. See `NOTES_Refine.md`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix
open scoped RealInnerProductSpace

namespace XorFG.Refine

section PartA

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol

/-! ## Part 1. Generic speaker-split runs on `Ω = Cube n × Cube n` -/

variable {n : ℕ}

/-- A node of the refined tree: Alice's side `S_A`, Bob's side `S_B`, and the list of scheduled
bits reported so far. -/
abbrev Nd (n : ℕ) := Finset (Cube n) × Finset (Cube n) × List Bool

/-- One message: the speaker (`true` = Alice), the message as a function of the speaker's input,
and the update of the reported bit list as a function of the message value. -/
structure Move (n : ℕ) where
  spk : Bool
  msg : Cube n → ℕ
  upd : ℕ → List Bool

/-- The child node of `ω` after the move `mv` at node `st`. -/
def Move.apply (mv : Move n) (st : Nd n) (ω : Omega n) : Nd n :=
  if mv.spk then (st.1.filter (fun x => mv.msg x = mv.msg ω.1), st.2.1, mv.upd (mv.msg ω.1))
  else (st.1, st.2.1.filter (fun y => mv.msg y = mv.msg ω.2), mv.upd (mv.msg ω.2))

/-- The root node. -/
def root : Nd n := (univ, univ, [])

/-- The node of `ω` after `k` messages of the policy `pol`. -/
def run (pol : ℕ → Nd n → Move n) : ℕ → Omega n → Nd n
  | 0, _ => root
  | k + 1, ω => (pol k (run pol k ω)).apply (run pol k ω) ω

variable (pol : ℕ → Nd n → Move n)

theorem run_succ (k : ℕ) (ω : Omega n) :
    run pol (k + 1) ω = (pol k (run pol k ω)).apply (run pol k ω) ω := rfl

theorem mem_run (k : ℕ) (ω : Omega n) : ω.1 ∈ (run pol k ω).1 ∧ ω.2 ∈ (run pol k ω).2.1 := by
  induction k with
  | zero => simp [run, root]
  | succ k ih =>
    rw [run_succ]
    unfold Move.apply
    split_ifs
    · exact ⟨mem_filter.2 ⟨ih.1, rfl⟩, ih.2⟩
    · exact ⟨ih.1, mem_filter.2 ⟨ih.2, rfl⟩⟩

theorem run_sub (k : ℕ) (ω : Omega n) :
    (run pol (k + 1) ω).1 ⊆ (run pol k ω).1 ∧ (run pol (k + 1) ω).2.1 ⊆ (run pol k ω).2.1 := by
  rw [run_succ]
  unfold Move.apply
  split_ifs
  · exact ⟨filter_subset _ _, subset_rfl⟩
  · exact ⟨subset_rfl, filter_subset _ _⟩

theorem run_sub_of_le {k k' : ℕ} (h : k ≤ k') (ω : Omega n) :
    (run pol k' ω).1 ⊆ (run pol k ω).1 ∧ (run pol k' ω).2.1 ⊆ (run pol k ω).2.1 := by
  induction k', h using Nat.le_induction with
  | base => exact ⟨subset_rfl, subset_rfl⟩
  | succ k' _ ih =>
    exact ⟨(run_sub pol k' ω).1.trans ih.1, (run_sub pol k' ω).2.trans ih.2⟩

/-- **Consistency**: every input pair in the rectangle of `ω`'s node has the same node. -/
theorem run_eq_of_mem (k : ℕ) {ω ω' : Omega n} (h1 : ω'.1 ∈ (run pol k ω).1)
    (h2 : ω'.2 ∈ (run pol k ω).2.1) : run pol k ω' = run pol k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := run_sub pol k ω
    have e := ih (hs.1 h1) (hs.2 h2)
    rw [run_succ, run_succ, e]
    rw [run_succ] at h1 h2
    unfold Move.apply at h1 h2 ⊢
    split_ifs with hsp
    · simp only [hsp, ite_true, mem_filter] at h1
      rw [h1.2]
    · simp only [hsp, Bool.false_eq_true, ite_false, mem_filter] at h2
      rw [h2.2]

theorem run_eq_iff (k : ℕ) (ω ω' : Omega n) :
    run pol k ω' = run pol k ω ↔ ω'.1 ∈ (run pol k ω).1 ∧ ω'.2 ∈ (run pol k ω).2.1 := by
  constructor
  · intro h; rw [← h]; exact mem_run pol k ω'
  · rintro ⟨h1, h2⟩; exact run_eq_of_mem pol k h1 h2

theorem run_nonempty (k : ℕ) (ω : Omega n) :
    (run pol k ω).1.Nonempty ∧ (run pol k ω).2.1.Nonempty :=
  ⟨⟨_, (mem_run pol k ω).1⟩, ⟨_, (mem_run pol k ω).2⟩⟩

/-- An injective code of nodes into `ℕ`. -/
def enc : Nd n → ℕ := (Countable.exists_injective_nat' (α := Nd n)).choose

theorem enc_inj : Function.Injective (enc (n := n)) :=
  (Countable.exists_injective_nat' (α := Nd n)).choose_spec

/-- The message-level filtration of a run. -/
def mfilt : Filt (Omega n) where
  σ k ω := enc (run pol k ω)
  refines k ω ω' h := by
    have h' := enc_inj h
    have hm := mem_run pol (k + 1) ω'
    rw [← h'] at hm
    have hs := run_sub pol k ω
    show enc (run pol k ω) = enc (run pol k ω')
    rw [run_eq_of_mem pol k (hs.1 hm.1) (hs.2 hm.2)]

theorem mfilt_eq_iff (k : ℕ) (ω ω' : Omega n) :
    (mfilt pol).σ k ω' = (mfilt pol).σ k ω ↔ run pol k ω' = run pol k ω :=
  ⟨fun h => enc_inj h, fun h => by show enc _ = enc _; rw [h]⟩

theorem mfilt_atom (k : ℕ) (ω : Omega n) :
    atom ((mfilt pol).σ k) ω = (run pol k ω).1 ×ˢ (run pol k ω).2.1 := by
  ext ω'
  rw [mem_atom, mfilt_eq_iff, run_eq_iff, mem_product]

theorem mfilt_rect (k : ℕ) : IsRect ((mfilt pol).σ k) :=
  isRect_of_prod fun ω => ⟨_, _, mfilt_atom pol k ω⟩

theorem mfilt_sideA (k : ℕ) (ω : Omega n) : sideA ((mfilt pol).σ k) ω = (run pol k ω).1 := by
  unfold sideA
  rw [mfilt_atom]
  exact product_image_fst (run_nonempty pol k ω).2

theorem mfilt_sideB (k : ℕ) (ω : Omega n) : sideB ((mfilt pol).σ k) ω = (run pol k ω).2.1 := by
  unfold sideB
  rw [mfilt_atom]
  exact product_image_snd (run_nonempty pol k ω).1

/-- Conditional expectation of a function of Alice's input on a message-level atom. -/
theorem mcondE_fst {V : Type*} [AddCommGroup V] [Module ℝ V] (k : ℕ) (f : Cube n → V)
    (ω : Omega n) :
    condE (unif2 n) ((mfilt pol).σ k) (fun ω => f ω.1) ω = vavg (run pol k ω).1 f := by
  rw [condE_rect_fst (mfilt_rect pol k), mfilt_sideA]

theorem mcondE_snd {V : Type*} [AddCommGroup V] [Module ℝ V] (k : ℕ) (f : Cube n → V)
    (ω : Omega n) :
    condE (unif2 n) ((mfilt pol).σ k) (fun ω => f ω.2) ω = vavg (run pol k ω).2.1 f := by
  rw [condE_rect_snd (mfilt_rect pol k), mfilt_sideB]

theorem meas_of_run {β : Type*} (k : ℕ) (g : Nd n → β) :
    Meas ((mfilt pol).σ k) (fun ω => g (run pol k ω)) := by
  intro ω ω' h
  have := enc_inj h
  simp only [this]

/-- If the node at `k'` determines a value, it is measurable at any later `k ≥ k'`. -/
theorem meas_of_run_le {β : Type*} {k' k : ℕ} (h : k' ≤ k) (g : Nd n → β) :
    Meas ((mfilt pol).σ k) (fun ω => g (run pol k' ω)) :=
  Meas.mono ((mfilt pol).refines_of_le h) (meas_of_run pol k' g)

end PartA

section PartB

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential

/-! ## Part 2. The node space: the uniform law on one side of an atom -/

section Node

variable {n : ℕ}

/-- The uniform law on a nonempty side `S ⊆ Cube n` (the paper's conditional law of one side of
a product rectangle). -/
def unifOn (S : Finset (Cube n)) (h : S.Nonempty) : FinProb {x // x ∈ S} where
  μ _ := (S.card : ℝ)⁻¹
  pos _ := by have := h.card_pos; positivity
  sum_one := by
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    have : (S.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    field_simp

variable {S : Finset (Cube n)} (h : S.Nonempty)

theorem sum_atom_sub {W : Type*} [AddCommMonoid W] (m : Cube n → ℕ) (x : {x // x ∈ S})
    (g : Cube n → W) :
    ∑ x' ∈ atom (fun x : {x // x ∈ S} => m x.1) x, g x'.1
      = ∑ x' ∈ S.filter (fun x' => m x' = m x.1), g x' := by
  unfold atom
  rw [sum_filter, sum_filter]
  exact sum_coe_sort S (fun x' => if m x' = m x.1 then g x' else 0)

theorem E_unifOn {W : Type*} [AddCommGroup W] [Module ℝ W] (f : Cube n → W) :
    E (unifOn S h) (fun x => f x.1) = vavg S f := by
  unfold E vavg
  simp only [unifOn]
  rw [← smul_sum]
  congr 1
  exact sum_coe_sort S f

theorem card_filter_pos (m : Cube n → ℕ) (x : {x // x ∈ S}) :
    0 < (S.filter (fun x' => m x' = m x.1)).card :=
  card_pos.2 ⟨x.1, mem_filter.2 ⟨x.2, rfl⟩⟩

theorem mass_unifOn (m : Cube n → ℕ) (x : {x // x ∈ S}) :
    mass (unifOn S h) (fun x => m x.1) x
      = ((S.filter (fun x' => m x' = m x.1)).card : ℝ) / S.card := by
  unfold mass
  change ∑ x' ∈ atom _ x, (S.card : ℝ)⁻¹ = _
  have e := sum_atom_sub (S := S) m x (fun _ => (S.card : ℝ)⁻¹)
  rw [e, sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem condE_unifOn {W : Type*} [AddCommGroup W] [Module ℝ W] (m : Cube n → ℕ)
    (f : Cube n → W) (x : {x // x ∈ S}) :
    condE (unifOn S h) (fun x => m x.1) (fun x => f x.1) x
      = vavg (S.filter (fun x' => m x' = m x.1)) f := by
  unfold condE
  change (mass (unifOn S h) _ x)⁻¹ • ∑ x' ∈ atom _ x, (S.card : ℝ)⁻¹ • f x'.1 = _
  rw [mass_unifOn h m x, sum_atom_sub m x (fun x' => (S.card : ℝ)⁻¹ • f x')]
  unfold vavg
  rw [← smul_sum, smul_smul]
  congr 1
  have h1 : (S.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  have h2 : ((S.filter (fun x' => m x' = m x.1)).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_filter_pos m x).ne'
  field_simp

theorem Pr_unifOn (A : Cube n → Prop) [DecidablePred A] :
    Pr (unifOn S h) (fun x => A x.1) = ((S.filter A).card : ℝ) / S.card := by
  unfold Pr
  have : ∑ x ∈ univ.filter (fun x : {x // x ∈ S} => A x.1), (unifOn S h).μ x
      = ∑ x ∈ S.filter A, (S.card : ℝ)⁻¹ := by
    rw [sum_filter, sum_filter]
    exact sum_coe_sort S (fun x' => if A x' then (S.card : ℝ)⁻¹ else 0)
  rw [this, sum_const, nsmul_eq_mul, div_eq_mul_inv]

end Node

/-! ## Part 3. The combined vector `(A, D)` and the side quantities -/

section Side

variable {n : ℕ} (I : Finset (Fin n))

/-- The column index of `D` at `k = 2`: the singletons `S ⊆ J₀ = [n] \ I`. -/
abbrev Kd (n : ℕ) (I : Finset (Fin n)) := DIdx n 2 (univ \ I)

/-- `A(x)`. -/
abbrev Av (x : Cube n) : EuclideanSpace ℝ (Fin n) := Avec I x

/-- `D(x)` with `s = 256`. -/
abbrev Dv (x : Cube n) : EuclideanSpace ℝ (Kd n I) := Dvec 2 (univ \ I) 256 x

/-- The combined vector `(A(x), D(x))` (Definition 4.1). -/
def Xc (x : Cube n) : EuclideanSpace ℝ (Fin n ⊕ Kd n I) :=
  WithLp.toLp 2 (Sum.elim (Av I x).ofLp (Dv I x).ofLp)

/-- The standard orthonormal basis of the combined space. -/
def bc : OrthonormalBasis (Fin n ⊕ Kd n I) ℝ (EuclideanSpace ℝ (Fin n ⊕ Kd n I)) :=
  EuclideanSpace.basisFun _ ℝ

theorem coordA_Xc (x : Cube n) : coordA (bc I) (Xc I x) = (Av I x).ofLp := by
  funext i
  simp [coordA, bc, Xc, EuclideanSpace.inner_single_left]

theorem coordD_Xc (x : Cube n) : coordD (bc I) (Xc I x) = (Dv I x).ofLp := by
  funext j
  simp [coordD, bc, Xc, EuclideanSpace.inner_single_left]

theorem vavg_apply {α ι : Type*} [Fintype ι] (S : Finset α) (f : α → EuclideanSpace ℝ ι) (i : ι) :
    (vavg S f).ofLp i = vavg S (fun x => (f x).ofLp i) := by
  simp [vavg, smul_eq_mul]

theorem vavg_mat_apply' {α p q : Type*} (S : Finset α) (f : α → Matrix p q ℝ) (i : p) (j : q) :
    vavg S f i j = vavg S (fun x => f x i j) := by
  simp [vavg, Matrix.sum_apply, smul_eq_mul]

/-- The side's cross-covariance `C = E_S[(A - a)(D - b)ᵀ]`. -/
def covS (S : Finset (Cube n)) : Matrix (Fin n) (Kd n I) ℝ :=
  Matrix.of fun i j => vavg S (fun x => ((Av I x).ofLp i - (vavg S (Av I)).ofLp i)
    * ((Dv I x).ofLp j - (vavg S (Dv I)).ofLp j))

/-- One side's part of `F` (eq. (F-pot)): `Φ(C)/L + 2‖a‖² + 2‖b‖²`. -/
def FpairS (L : ℝ) (S : Finset (Cube n)) : ℝ :=
  matPot L (covS I S) / L + 2 * ‖vavg S (Av I)‖ ^ 2 + 2 * ‖vavg S (Dv I)‖ ^ 2

variable {I} {S : Finset (Cube n)} (h : S.Nonempty)

theorem meanV_node_A :
    meanV (unifOn S h) (fun x => coordA (bc I) (Xc I x.1)) = (vavg S (Av I)).ofLp := by
  funext i
  simp only [meanV, coordA_Xc]
  rw [E_unifOn h (fun x => (Av I x).ofLp i), vavg_apply]

theorem meanV_node_D :
    meanV (unifOn S h) (fun x => coordD (bc I) (Xc I x.1)) = (vavg S (Dv I)).ofLp := by
  funext j
  simp only [meanV, coordD_Xc]
  rw [E_unifOn h (fun x => (Dv I x).ofLp j), vavg_apply]

theorem condV_node_A (m : Cube n → ℕ) (x : {x // x ∈ S}) :
    condV (unifOn S h) (fun x => m x.1) (fun x => coordA (bc I) (Xc I x.1)) x
      = (vavg (S.filter (fun x' => m x' = m x.1)) (Av I)).ofLp := by
  funext i
  simp only [condV, coordA_Xc]
  rw [condE_unifOn h m (fun x => (Av I x).ofLp i), vavg_apply]

theorem condV_node_D (m : Cube n → ℕ) (x : {x // x ∈ S}) :
    condV (unifOn S h) (fun x => m x.1) (fun x => coordD (bc I) (Xc I x.1)) x
      = (vavg (S.filter (fun x' => m x' = m x.1)) (Dv I)).ofLp := by
  funext j
  simp only [condV, coordD_Xc]
  rw [condE_unifOn h m (fun x => (Dv I x).ofLp j), vavg_apply]

theorem covE_node :
    covE (unifOn S h) (fun x => coordA (bc I) (Xc I x.1)) (fun x => coordD (bc I) (Xc I x.1))
      = covS I S := by
  ext i j
  unfold covE
  rw [meanV_node_A, meanV_node_D]
  simp only [covS, Matrix.of_apply, coordA_Xc, coordD_Xc]
  exact E_unifOn h (fun x => ((Av I x).ofLp i - (vavg S (Av I)).ofLp i)
    * ((Dv I x).ofLp j - (vavg S (Dv I)).ofLp j))

theorem covC_node (m : Cube n → ℕ) (x : {x // x ∈ S}) :
    covC (unifOn S h) (fun x => m x.1) (fun x => coordA (bc I) (Xc I x.1))
      (fun x => coordD (bc I) (Xc I x.1)) x = covS I (S.filter (fun x' => m x' = m x.1)) := by
  ext i j
  simp only [covC, covS, Matrix.of_apply]
  rw [Assembly.condE_congr_atom (unifOn S h) (g := fun x' : {x // x ∈ S} =>
    ((Av I x'.1).ofLp i - (vavg (S.filter (fun x' => m x' = m x.1)) (Av I)).ofLp i)
    * ((Dv I x'.1).ofLp j - (vavg (S.filter (fun x' => m x' = m x.1)) (Dv I)).ofLp j))]
  · exact condE_unifOn h m (fun x' => ((Av I x').ofLp i
      - (vavg (S.filter (fun x' => m x' = m x.1)) (Av I)).ofLp i)
      * ((Dv I x').ofLp j - (vavg (S.filter (fun x' => m x' = m x.1)) (Dv I)).ofLp j)) x
  · intro x' hx'
    rw [mem_atom] at hx'
    have e : m x'.1 = m x.1 := hx'
    rw [condV_node_A h m x', condV_node_D h m x', e]
    simp only [coordA_Xc, coordD_Xc]

theorem Fpair_node (L : ℝ) :
    Fpair L (covE (unifOn S h) (fun x => coordA (bc I) (Xc I x.1))
        (fun x => coordD (bc I) (Xc I x.1)))
      (meanV (unifOn S h) (fun x => coordA (bc I) (Xc I x.1)))
      (meanV (unifOn S h) (fun x => coordD (bc I) (Xc I x.1))) = FpairS I L S := by
  rw [covE_node, meanV_node_A, meanV_node_D]
  simp only [Fpair, FpairS, pairPot, matPot, WithLp.toLp_ofLp]

theorem dF_node (L : ℝ) (m : Cube n → ℕ) (x : {x // x ∈ S}) :
    dF (unifOn S h) L (fun x => m x.1) (fun x => coordA (bc I) (Xc I x.1))
      (fun x => coordD (bc I) (Xc I x.1)) x
      = FpairS I L (S.filter (fun x' => m x' = m x.1)) - FpairS I L S := by
  unfold dF
  rw [Fpair_node, covC_node h m x, condV_node_A h m x, condV_node_D h m x]
  simp only [Fpair, FpairS, pairPot, matPot, WithLp.toLp_ofLp]

end Side

end PartB

section PartC

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential

/-! ## Part 4. Rounded bins -/

section Bins

/-- Index of the rounded bin `⌊R y⌋` (`|y| ≤ R⁴`, so `⌊R y⌋ ∈ [-R⁵, R⁵]`); Step (1). -/
def idx0 (Rn : ℕ) (y : ℝ) : Fin (2 * Rn ^ 5 + 2) :=
  ⟨min (⌊(Rn : ℝ) * y⌋ + (Rn : ℤ) ^ 5).toNat (2 * Rn ^ 5 + 1), by omega⟩

/-- Representative of a Step (1) bin, clamped to `[-R⁴, R⁴]`. -/
def rep0 (Rn : ℕ) (i : Fin (2 * Rn ^ 5 + 2)) : ℝ :=
  max (-(Rn : ℝ) ^ 4) (min ((Rn : ℝ) ^ 4) ((((i : ℕ) : ℝ) - (Rn : ℝ) ^ 5) / Rn))

theorem abs_rep0_le (Rn : ℕ) (i : Fin (2 * Rn ^ 5 + 2)) : |rep0 Rn i| ≤ (Rn : ℝ) ^ 4 := by
  unfold rep0
  have : (0 : ℝ) ≤ (Rn : ℝ) ^ 4 := by positivity
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem rep0_idx0 {Rn : ℕ} (hR : 1 ≤ Rn) {y : ℝ} (hy : |y| ≤ (Rn : ℝ) ^ 4) :
    |y - rep0 Rn (idx0 Rn y)| ≤ 1 / Rn := by
  have hR' : (1 : ℝ) ≤ Rn := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < Rn := by linarith
  set z := ⌊(Rn : ℝ) * y⌋ with hzdef
  have hz1 : (z : ℝ) ≤ Rn * y := Int.floor_le _
  have hz2 : (Rn : ℝ) * y < z + 1 := Int.lt_floor_add_one _
  have hRy : |(Rn : ℝ) * y| ≤ (Rn : ℝ) ^ 5 := by
    rw [abs_mul, abs_of_pos hR0, pow_succ']
    exact mul_le_mul_of_nonneg_left hy hR0.le
  rw [abs_le] at hRy
  have hzlo : -(Rn : ℤ) ^ 5 ≤ z := by
    by_contra hc
    push Not at hc
    have : z ≤ -(Rn : ℤ) ^ 5 - 1 := by omega
    have : (z : ℝ) ≤ -(Rn : ℝ) ^ 5 - 1 := by exact_mod_cast this
    linarith
  have hzhi : z ≤ (Rn : ℤ) ^ 5 := by
    have : (z : ℝ) ≤ (Rn : ℝ) ^ 5 := by linarith
    exact_mod_cast this
  have htn : (((z + (Rn : ℤ) ^ 5).toNat : ℕ) : ℤ) = z + (Rn : ℤ) ^ 5 := Int.toNat_of_nonneg (by omega)
  have hmin : min (z + (Rn : ℤ) ^ 5).toNat (2 * Rn ^ 5 + 1) = (z + (Rn : ℤ) ^ 5).toNat := by
    apply min_eq_left
    have : (((z + (Rn : ℤ) ^ 5).toNat : ℕ) : ℤ) ≤ ((2 * Rn ^ 5 + 1 : ℕ) : ℤ) := by
      rw [htn]; push_cast; omega
    exact_mod_cast this
  have hi : (((idx0 Rn y : Fin _) : ℕ) : ℝ) = (z : ℝ) + (Rn : ℝ) ^ 5 := by
    simp only [idx0]
    rw [← hzdef, hmin]
    have : ((((z + (Rn : ℤ) ^ 5).toNat : ℕ) : ℤ) : ℝ) = ((z + (Rn : ℤ) ^ 5 : ℤ) : ℝ) := by rw [htn]
    push_cast at this
    exact_mod_cast this
  have hq : (((idx0 Rn y : Fin _) : ℕ) : ℝ) - (Rn : ℝ) ^ 5 = z := by rw [hi]; ring
  have hzl : -(Rn : ℝ) ^ 5 ≤ z := by exact_mod_cast hzlo
  have hzh : (z : ℝ) ≤ (Rn : ℝ) ^ 5 := by exact_mod_cast hzhi
  have hd1 : -(Rn : ℝ) ^ 4 ≤ (z : ℝ) / Rn := by
    rw [le_div_iff₀ hR0]; nlinarith
  have hd2 : (z : ℝ) / Rn ≤ (Rn : ℝ) ^ 4 := by
    rw [div_le_iff₀ hR0]; nlinarith
  have hrep : rep0 Rn (idx0 Rn y) = (z : ℝ) / Rn := by
    unfold rep0
    rw [hq, min_eq_right hd2, max_eq_right hd1]
  have e : y - (z : ℝ) / Rn = ((Rn : ℝ) * y - z) / Rn := by field_simp
  rw [hrep, e, abs_div, abs_of_pos hR0, div_le_div_iff_of_pos_right hR0, abs_le]
  constructor <;> linarith

/-- Index of the centred bin `⌊y⌋` (`|y| ≤ 4R²`); Step (3). -/
def idx1 (Rn : ℕ) (y : ℝ) : Fin (8 * Rn ^ 2 + 2) :=
  ⟨min (⌊y⌋ + 4 * (Rn : ℤ) ^ 2).toNat (8 * Rn ^ 2 + 1), by omega⟩

/-- Integer value of a centred bin, clamped to `[-4R², 4R²]`. -/
def val1 (Rn : ℕ) (i : Fin (8 * Rn ^ 2 + 2)) : ℝ :=
  max (-(4 * (Rn : ℝ) ^ 2)) (min (4 * (Rn : ℝ) ^ 2) (((i : ℕ) : ℝ) - 4 * (Rn : ℝ) ^ 2))

theorem abs_val1_le (Rn : ℕ) (i : Fin (8 * Rn ^ 2 + 2)) : |val1 Rn i| ≤ 4 * (Rn : ℝ) ^ 2 := by
  unfold val1
  have : (0 : ℝ) ≤ 4 * (Rn : ℝ) ^ 2 := by positivity
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem val1_idx1 (Rn : ℕ) {y : ℝ} (hy : |y| ≤ 4 * (Rn : ℝ) ^ 2) :
    val1 Rn (idx1 Rn y) = ⌊y⌋ := by
  set z := ⌊y⌋ with hzdef
  have hz1 : (z : ℝ) ≤ y := Int.floor_le _
  have hz2 : y < z + 1 := Int.lt_floor_add_one _
  rw [abs_le] at hy
  have hzlo : -(4 * (Rn : ℤ) ^ 2) ≤ z := by
    by_contra hc
    push Not at hc
    have : z ≤ -(4 * (Rn : ℤ) ^ 2) - 1 := by omega
    have : (z : ℝ) ≤ -(4 * (Rn : ℝ) ^ 2) - 1 := by exact_mod_cast this
    linarith
  have hzhi : z ≤ 4 * (Rn : ℤ) ^ 2 := by
    have : (z : ℝ) ≤ 4 * (Rn : ℝ) ^ 2 := by linarith
    exact_mod_cast this
  have htn : (((z + 4 * (Rn : ℤ) ^ 2).toNat : ℕ) : ℤ) = z + 4 * (Rn : ℤ) ^ 2 :=
    Int.toNat_of_nonneg (by omega)
  have hmin : min (z + 4 * (Rn : ℤ) ^ 2).toNat (8 * Rn ^ 2 + 1) = (z + 4 * (Rn : ℤ) ^ 2).toNat := by
    apply min_eq_left
    have : (((z + 4 * (Rn : ℤ) ^ 2).toNat : ℕ) : ℤ) ≤ ((8 * Rn ^ 2 + 1 : ℕ) : ℤ) := by
      rw [htn]; push_cast; omega
    exact_mod_cast this
  have hi : (((idx1 Rn y : Fin _) : ℕ) : ℝ) = (z : ℝ) + 4 * (Rn : ℝ) ^ 2 := by
    simp only [idx1]
    rw [← hzdef, hmin]
    have : ((((z + 4 * (Rn : ℤ) ^ 2).toNat : ℕ) : ℤ) : ℝ) = ((z + 4 * (Rn : ℤ) ^ 2 : ℤ) : ℝ) := by
      rw [htn]
    push_cast at this
    exact_mod_cast this
  have hzl : -(4 * (Rn : ℝ) ^ 2) ≤ z := by exact_mod_cast hzlo
  have hzh : (z : ℝ) ≤ 4 * (Rn : ℝ) ^ 2 := by exact_mod_cast hzhi
  unfold val1
  rw [hi, show (z : ℝ) + 4 * (Rn : ℝ) ^ 2 - 4 * (Rn : ℝ) ^ 2 = z by ring, min_eq_right hzh,
    max_eq_right hzl]

end Bins

end PartC

section PartD

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential

/-! ## Part 5. Parameters, the protocol walk, and the messages -/

/-- The data of the construction: a deterministic protocol `p` of cost `d` on `n` bits,
`ℓ` (`T = 2^ℓ`), the row set `I` (`J₀ = [n] \ I`) and the sign vector `η`. -/
structure Prm (n : ℕ) where
  p : Proto n
  d : ℕ
  ell : ℕ
  I : Finset (Fin n)
  η : Finset (Fin n) → ℝ

namespace Prm

variable {n : ℕ} (Q : Prm n)

/-- `r = kℓ = 2ℓ`. -/
abbrev r : ℕ := 2 * Q.ell
/-- `R = 2^r` as a natural number. -/
abbrev Rn : ℕ := 2 ^ Q.r
abbrev T : ℕ := 2 ^ Q.ell
/-- Messages per slot: the scheduled message and `2^n` cleanup rounds. -/
abbrev N (Q : Prm n) : ℕ := 2 ^ n + 1
abbrev M : ℝ := MP Q.r
abbrev L : ℝ := LP Q.r
abbrev δ : ℝ := δP Q.r
abbrev sδ : ℝ := sδP Q.r
abbrev B : ℝ := BP Q.d Q.r
abbrev H : ℝ := (HP Q.r : ℝ)
abbrev q : ℕ := qP Q.r
abbrev AD (x : Cube n) : Matrix (Fin n) (Kd n Q.I) ℝ := ADmat Q.I 2 (univ \ Q.I) 256 x
abbrev ηM : Matrix (Fin n) (Kd n Q.I) ℝ := etaMat 2 (univ \ Q.I) Q.η

theorem Rp_eq : Rp Q.r = (Q.Rn : ℝ) := by simp [Rp]

end Prm

variable {n : ℕ}

/-- **Definition 4.1 on one side**: the side `S` (uniform law) is clean. This is the predicate
that the `OneSided` layer consumes. -/
def SideClean (Q : Prm n) (S : Finset (Cube n)) : Prop :=
  ∃ h : S.Nonempty, Clean (unifOn S h) (bc Q.I) (fun x => Xc Q.I x.1) Q.M Q.L Q.δ

/-- The information `J = J_A + J_B` of a node. -/
def Jn (st : Nd n) : ℝ := info st.1 + info st.2.1

/-- The stop rule `J ≥ 3B`. -/
def Prm.stopped (Q : Prm n) (st : Nd n) : Prop := 3 * Q.B ≤ Jn st

/-- Walking down the protocol tree along the reported bits. -/
def follow : Proto n → List Bool → Proto n
  | p, [] => p
  | .leaf b, _ :: _ => .leaf b
  | .alice _ l r, c :: τ => follow (if c then r else l) τ
  | .bob _ l r, c :: τ => follow (if c then r else l) τ

/-- The scheduled bit of player `pa` (`true` = Alice) at node `q` (`none` = wait). -/
def turnBit (pa : Bool) : Proto n → Cube n → Option Bool
  | .alice f _ _, x => if pa then some (f x) else none
  | .bob g _ _, x => if pa then none else some (g x)
  | .leaf _, _ => none

/-- Is it player `pa`'s turn at node `q`? -/
def isTurn (pa : Bool) : Proto n → Bool
  | .alice _ _ _ => pa
  | .bob _ _ _ => !pa
  | .leaf _ => false

/-- The speaker's side of a node. -/
def own (pa : Bool) (st : Nd n) : Finset (Cube n) := if pa then st.1 else st.2.1

/-! ### Merged messages -/

section Merged

variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] [Encodable β]

/-- A most probable bin of the side. -/
def kstar (S : Finset (Cube n)) (h : S.Nonempty) (bin : Cube n → β) : β :=
  Classical.choose (exists_max_bin (unifOn S h) (fun x => bin x.1))

/-- **Merging rule**: bins of mass `< s` are reported as the most probable bin. -/
def mergedMsg (S : Finset (Cube n)) (bin : Cube n → β) (s : ℝ) : Cube n → ℕ :=
  if h : S.Nonempty then
    fun x => if hx : x ∈ S then
      Encodable.encode (mergeBin (unifOn S h) (fun x => bin x.1) s (kstar S h bin) ⟨x, hx⟩)
    else 0
  else fun _ => 0

variable {S : Finset (Cube n)} (h : S.Nonempty) (bin : Cube n → β) (s : ℝ)

theorem mergedMsg_val (x : {x // x ∈ S}) :
    mergedMsg S bin s x.1 = Encodable.encode (mergeBin (unifOn S h) (fun x => bin x.1) s
      (kstar S h bin) x) := by
  simp [mergedMsg, h, x.2]

theorem mergedMsg_eq_iff (x x' : {x // x ∈ S}) :
    mergedMsg S bin s x'.1 = mergedMsg S bin s x.1 ↔
      mergeBin (unifOn S h) (fun x => bin x.1) s (kstar S h bin) x'
        = mergeBin (unifOn S h) (fun x => bin x.1) s (kstar S h bin) x := by
  rw [mergedMsg_val h, mergedMsg_val h]
  exact Encodable.encode_inj

theorem mass_mergedMsg {Nb : ℝ} (hs0 : 0 ≤ s) (hN : (Fintype.card β : ℝ) ≤ Nb) (hNs : Nb * s < 1)
    (x : {x // x ∈ S}) : s ≤ mass (unifOn S h) (fun x => mergedMsg S bin s x.1) x := by
  have hm := (merge_rule (unifOn S h) (fun x => bin x.1) hs0 hN hNs (kstar S h bin)
    (Classical.choose_spec (exists_max_bin (unifOn S h) (fun x => bin x.1)))).1 x
  rw [mass_eq_Pr]
  convert hm using 2
  funext x'
  exact propext (mergedMsg_eq_iff h bin s x x')

theorem mis_mergedMsg {Nb : ℝ} (hs0 : 0 ≤ s) (hN : (Fintype.card β : ℝ) ≤ Nb) (hNs : Nb * s < 1) :
    Pr (unifOn S h) (fun x => mergeBin (unifOn S h) (fun x => bin x.1) s (kstar S h bin) x
      ≠ bin x.1) ≤ Nb * s :=
  (merge_rule (unifOn S h) (fun x => bin x.1) hs0 hN hNs (kstar S h bin)
    (Classical.choose_spec (exists_max_bin (unifOn S h) (fun x => bin x.1)))).2

theorem mergeBin_eq_of_not_mis {x : {x // x ∈ S}}
    (hx : mergeBin (unifOn S h) (fun x => bin x.1) s (kstar S h bin) x = bin x.1) :
    mergedMsg S bin s x.1 = Encodable.encode (bin x.1) := by
  rw [mergedMsg_val h, hx]

end Merged

/-! ### Witnesses of uncleanliness -/

section Wit

variable {Ω : Type} [Fintype Ω] (P : FinProb Ω) {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

open Classical in
theorem exists_wit {X : Ω → V} {M δ : ℝ} (hnl : ¬ LinClean P X M δ) :
    ∃ S : Ω → Prop, δ ≤ Pr P S ∧ Pr P S ≤ 1 / 2 ∧
      M < ‖cmean P S (fun ω => X ω - E P X)‖ ^ 2 := by
  unfold LinClean at hnl
  push Not at hnl
  obtain ⟨S, inst, h1, h2, h3⟩ := hnl
  refine ⟨S, ?_, ?_, ?_⟩
  · convert h1
  · convert h2
  · convert h3

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (b : OrthonormalBasis (ι ⊕ κ) ℝ V)

theorem exists_G {X : Ω → V} {M L δ : ℝ} (hl : LinClean P X M δ) (hnc : ¬ Clean P b X M L δ) :
    ∃ G : Matrix ι κ ℝ, ∑ i, ∑ j, G i j ^ 2 = 1 ∧
      16 * L ^ 2 < E P (fun ω => (Ycov P G (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)) ω
        - E P (Ycov P G (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)))) ^ 2) := by
  unfold Clean at hnc
  push Not at hnc
  exact hnc hl

/-- `|Y₀| ≤ K²` for a unit Frobenius `G` when `‖X - E X‖ ≤ K`. -/
theorem abs_Ycov_le {X : Ω → V} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ ω, ‖X ω - E P X‖ ≤ K)
    (G : Matrix ι κ ℝ) (hG : ∑ i, ∑ j, G i j ^ 2 = 1) (ω : Ω) :
    |Ycov P G (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)) ω| ≤ K ^ 2 := by
  have hsq := frobInner_sq_le G (vecMulVec (coordA b (X ω) - meanV P (fun ω => coordA b (X ω)))
    (coordD b (X ω) - meanV P (fun ω => coordD b (X ω))))
  rw [hG, one_mul, meanV_coordA, meanV_coordD, ← coordA_sub, ← coordD_sub] at hsq
  set v := X ω - E P X
  have hpair := pair_norm_sq b v
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hpair
  have hprod : ∑ i, ∑ j, vecMulVec (coordA b v) (coordD b v) i j ^ 2
      = (∑ i, coordA b v i ^ 2) * (∑ j, coordD b v j ^ 2) := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [vecMulVec_apply]; ring
  rw [hprod] at hsq
  have ha : 0 ≤ ∑ i, coordA b v i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hd : 0 ≤ ∑ j, coordD b v j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hv : ‖v‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hK ω) 2
  have h1 : (∑ i, coordA b v i ^ 2) * (∑ j, coordD b v j ^ 2) ≤ (K ^ 2) ^ 2 := by
    have : ∑ i, coordA b v i ^ 2 ≤ K ^ 2 := by linarith
    have : ∑ j, coordD b v j ^ 2 ≤ K ^ 2 := by linarith
    calc _ ≤ K ^ 2 * K ^ 2 := mul_le_mul (by assumption) (by assumption) hd (by positivity)
      _ = (K ^ 2) ^ 2 := by ring
  have : Ycov P G (fun ω => coordA b (X ω)) (fun ω => coordD b (X ω)) ω ^ 2 ≤ (K ^ 2) ^ 2 := by
    unfold Ycov
    rw [meanV_coordA, meanV_coordD, ← coordA_sub, ← coordD_sub]
    exact hsq.trans h1
  exact abs_le_of_sq_le_sq' this (by positivity) |>.elim (fun h1 h2 => abs_le.2 ⟨h1, h2⟩)

end Wit

end PartD

section PartE

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential

variable {n : ℕ}

/-- Standing hypotheses on the data (Section 2): `1 ≤ d`, `2 ≤ ℓ`, `n < 2^ℓ` (so
`ℓ = ⌈log₂ 2n⌉` works), `2d ≤ 2^ℓ`, cost `≤ d`, `η` a sign vector. -/
structure Prm.Ok (Q : Prm n) : Prop where
  one_le_n : 1 ≤ n
  n_lt : n < 2 ^ Q.ell
  two_le_ell : 2 ≤ Q.ell
  one_le_d : 1 ≤ Q.d
  two_d_le_T : 2 * Q.d ≤ 2 ^ Q.ell
  depth_le : Q.p.depth ≤ Q.d
  sign_η : ∀ S, Q.η S = 1 ∨ Q.η S = -1

namespace Prm.Ok

variable {Q : Prm n} (hQ : Q.Ok)
include hQ

theorem four_le_r : 4 ≤ Q.r := by have := hQ.two_le_ell; simp only [Prm.r]; omega
theorem one_le_r : 1 ≤ Q.r := by have := hQ.four_le_r; omega

theorem one_le_Rn : 1 ≤ Q.Rn := Nat.one_le_two_pow

theorem R_pos : (0 : ℝ) < Q.Rn := by exact_mod_cast Nat.pos_of_ne_zero (by positivity)

/-- `2n ≤ R²`. -/
theorem two_n_le_R_sq : 2 * (n : ℝ) ≤ (Q.Rn : ℝ) ^ 2 := by
  have h1 : 2 * n < 2 ^ (Q.ell + 1) := by rw [pow_succ]; have := hQ.n_lt; omega
  have h2 : 2 ^ (Q.ell + 1) ≤ Q.Rn ^ 2 := by
    simp only [Prm.Rn, Prm.r, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by have := hQ.two_le_ell; nlinarith)
  exact_mod_cast (h1.trans_le h2).le

end Prm.Ok

/-! ### Norm bounds for the combined vector -/

theorem sq_Xc_le (I : Finset (Fin n)) (x : Cube n) (i : Fin n ⊕ Kd n I) : (Xc I x).ofLp i ^ 2 ≤ 1 := by
  rcases i with i | S
  · simp only [Xc, WithLp.ofLp_toLp, Sum.elim_inl, Av, Avec, WithLp.ofLp_toLp]
    split_ifs
    · rw [sgn_sq]
    · norm_num
  · simp only [Xc, WithLp.ofLp_toLp, Sum.elim_inr, Dv, Dvec, WithLp.ofLp_toLp]
    rw [div_pow, chi_sq]
    norm_num

theorem norm_Xc_sq_le (I : Finset (Fin n)) (x : Cube n) : ‖Xc I x‖ ^ 2 ≤ 2 * n := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  have h1 : ∑ i : Fin n, (Xc I x).ofLp (Sum.inl i) ^ 2 ≤ n := by
    calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => sq_Xc_le I x _
      _ = n := by simp
  have h2 : ∑ j : Kd n I, (Xc I x).ofLp (Sum.inr j) ^ 2 ≤ n := by
    calc _ ≤ ∑ _j : Kd n I, (1 : ℝ) := sum_le_sum fun j _ => sq_Xc_le I x _
      _ = (Fintype.card (Kd n I) : ℝ) := by simp
      _ ≤ n := by
        rw [card_DIdx]
        simp only [Nat.choose_one_right, show 2 - 1 = 1 from rfl]
        exact_mod_cast (card_le_univ _).trans (by simp)
  linarith

theorem norm_Xc_le {Q : Prm n} (hQ : Q.Ok) (x : Cube n) : ‖Xc Q.I x‖ ≤ Q.Rn := by
  have h := (norm_Xc_sq_le Q.I x).trans hQ.two_n_le_R_sq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) (by norm_num)).1 h

theorem norm_Xc_sub_le {Q : Prm n} (hQ : Q.Ok) {S : Finset (Cube n)} (h : S.Nonempty)
    (x : {x // x ∈ S}) :
    ‖Xc Q.I x.1 - E (unifOn S h) (fun x => Xc Q.I x.1)‖ ≤ 4 * Rp Q.r := by
  rw [Q.Rp_eq]
  have h1 := norm_Xc_le hQ x.1
  have h2 : ‖E (unifOn S h) (fun x => Xc Q.I x.1)‖ ≤ Q.Rn := by
    have := norm_E_pow_le (unifOn S h) (fun x => Xc Q.I x.1) 1
    simp only [pow_one] at this
    exact this.trans (E_le_const _ fun x => norm_Xc_le hQ x.1)
  have := hQ.R_pos
  calc _ ≤ ‖Xc Q.I x.1‖ + ‖E (unifOn S h) (fun x => Xc Q.I x.1)‖ := norm_sub_le _ _
    _ ≤ 4 * Q.Rn := by linarith

/-! ### The cleanup message (Steps (2) and (3)) -/

/-- Centred bin `⌊Y₀⌋` of the side `S` for the direction `G`. -/
def binC (Q : Prm n) (S : Finset (Cube n)) (G : Matrix (Fin n) (Kd n Q.I) ℝ) (x : Cube n) :
    Fin (8 * Q.Rn ^ 2 + 2) :=
  if hS : S.Nonempty then
    if hx : x ∈ S then
      idx1 Q.Rn (Ycov (unifOn S hS) G (fun x => coordA (bc Q.I) (Xc Q.I x.1))
        (fun x => coordD (bc Q.I) (Xc Q.I x.1)) ⟨x, hx⟩)
    else ⟨0, by omega⟩
  else ⟨0, by omega⟩

open Classical in
/-- **The cleanup message** of the side `S`: idle if `S` is clean; a witnessing event if linear
cleanliness fails (Step (2), unmerged); the merged floor `⌊Y₀⌋` if eq. (clean-var) fails
(Step (3)). -/
def cleanMsg (Q : Prm n) (S : Finset (Cube n)) : Cube n → ℕ :=
  if h : S.Nonempty then
    if hl : LinClean (unifOn S h) (fun x => Xc Q.I x.1) Q.M Q.δ then
      if hc : Clean (unifOn S h) (bc Q.I) (fun x => Xc Q.I x.1) Q.M Q.L Q.δ then fun _ => 0
      else mergedMsg S (binC Q S (Classical.choose (exists_G _ _ hl hc))) Q.sδ
    else fun x => if hx : x ∈ S then
      (if Classical.choose (exists_wit (unifOn S h) hl) ⟨x, hx⟩ then 0 else 1) else 0
  else fun _ => 0

theorem cleanMsg_of_clean (Q : Prm n) {S : Finset (Cube n)} (hc : SideClean Q S) :
    cleanMsg Q S = fun _ => 0 := by
  obtain ⟨h, hc⟩ := hc
  simp [cleanMsg, h, hc.1, hc]

/-- **Cleanup step (Lemma 4.1 and the budget drift)**. At an unclean side `S` the cleanup
message splits `S` into children of mass `≥ δ`, has `E[ΔF] > 0` and obeys
`E[Δ(W^q)] ≤ 2^{-10} W^{q-1} E[ΔF]` for every `W ≥ B`. -/
theorem cleanup_spec {Q : Prm n} (hQ : Q.Ok) {S : Finset (Cube n)} (h : S.Nonempty)
    (hnc : ¬ Clean (unifOn S h) (bc Q.I) (fun x => Xc Q.I x.1) Q.M Q.L Q.δ) :
    (∀ x, Q.δ ≤ mass (unifOn S h) (fun x => cleanMsg Q S x.1) x) ∧
    0 < E (unifOn S h) (dF (unifOn S h) Q.L (fun x => cleanMsg Q S x.1)
      (fun x => coordA (bc Q.I) (Xc Q.I x.1)) (fun x => coordD (bc Q.I) (Xc Q.I x.1))) ∧
    ∀ W : ℝ, Q.B ≤ W →
      E (unifOn S h) (fun x => (W + -Real.log (mass (unifOn S h)
          (fun x => cleanMsg Q S x.1) x)) ^ Q.q - W ^ Q.q)
        ≤ 2⁻¹ ^ 10 * W ^ (Q.q - 1) * E (unifOn S h) (dF (unifOn S h) Q.L
          (fun x => cleanMsg Q S x.1)
          (fun x => coordA (bc Q.I) (Xc Q.I x.1)) (fun x => coordD (bc Q.I) (Xc Q.I x.1))) := by
  classical
  have hr := hQ.one_le_r
  have hr4 := hQ.four_le_r
  have hd := hQ.one_le_d
  have hδ0 : 0 < Q.δ := δP_pos _
  have hL0 : 0 < Q.L := by have := MP_ge_one _ hr; simp only [Prm.L, LP]; linarith
  have hM1 : 1 ≤ Q.M := MP_ge_one _ hr
  have hB0 : 0 < Q.B := by
    have := natCast_ge _ hd; have := natCast_ge _ hr; simp only [Prm.B, BP]; positivity
  have h3 := exp_param Q.d Q.r hd hr
  by_cases hl : LinClean (unifOn S h) (fun x => Xc Q.I x.1) Q.M Q.δ
  · -- centred cleanup
    have hmsg : (fun x : {x // x ∈ S} => cleanMsg Q S x.1)
        = fun x => mergedMsg S (binC Q S (Classical.choose (exists_G _ (bc Q.I) hl hnc)))
          Q.sδ x.1 := by
      funext x
      unfold cleanMsg
      rw [dite_eq_left h, dite_eq_left hl, dite_eq_right hnc]
    rw [hmsg]
    have hG := Classical.choose_spec (exists_G _ (bc Q.I) hl hnc)
    set G := Classical.choose (exists_G _ (bc Q.I) hl hnc) with hGdef
    set P := unifOn S h
    set bin := binC Q S G
    have hR := Rp_ge_sixteen _ hr4
    have hbins := (bins_param _ hr4).2
    have hcard : (Fintype.card (Fin (8 * Q.Rn ^ 2 + 2)) : ℝ) ≤ Rp Q.r ^ 8 := by
      rw [Fintype.card_fin]
      rw [Q.Rp_eq] at hbins ⊢
      exact_mod_cast hbins
    have hNs := merge_param _ hr
    have hs0 : 0 ≤ Q.sδ := (sδP_pos _).le
    have hmass : ∀ x, Q.sδ ≤ mass P (fun x => mergedMsg S bin Q.sδ x.1) x :=
      mass_mergedMsg h bin Q.sδ hs0 hcard hNs
    have hK : ∀ x : {x // x ∈ S}, ‖Xc Q.I x.1 - E P (fun x => Xc Q.I x.1)‖ ≤ 4 * Rp Q.r :=
      norm_Xc_sub_le hQ h
    have hK0 : (0 : ℝ) ≤ 2 * Rp Q.r := by linarith
    set Y := Ycov P G (fun x => coordA (bc Q.I) (Xc Q.I x.1)) (fun x => coordD (bc Q.I) (Xc Q.I x.1))
    have hY : ∀ x, |Y x| ≤ 4 * Rp Q.r ^ 2 := by
      intro x
      have hK2 : ∀ x : {x // x ∈ S}, ‖Xc Q.I x.1 - E P (fun x => Xc Q.I x.1)‖ ≤ 2 * Rp Q.r := by
        intro x
        rw [Q.Rp_eq]
        have h1 := norm_Xc_le hQ x.1
        have h2 : ‖E P (fun x => Xc Q.I x.1)‖ ≤ Q.Rn := by
          have := norm_E_pow_le P (fun x => Xc Q.I x.1) 1
          simp only [pow_one] at this
          exact this.trans (E_le_const _ fun x => norm_Xc_le hQ x.1)
        calc _ ≤ ‖Xc Q.I x.1‖ + ‖E P (fun x => Xc Q.I x.1)‖ := norm_sub_le _ _
          _ ≤ 2 * Q.Rn := by linarith
      have := abs_Ycov_le P (bc Q.I) hK0 hK2 G hG.1 x
      calc |Y x| ≤ (2 * Rp Q.r) ^ 2 := this
        _ = 4 * Rp Q.r ^ 2 := by ring
    set ks := kstar S h bin
    set nb : {x // x ∈ S} → ℝ := fun x => val1 Q.Rn (mergeBin P (fun x => bin x.1) Q.sδ ks x)
    have hbin : ∀ x : {x // x ∈ S}, bin x.1 = idx1 Q.Rn (Y x) := by
      intro x
      simp only [bin, binC, h, x.2, dite_true]
      rfl
    have hnm : Meas (fun x : {x // x ∈ S} => mergedMsg S bin Q.sδ x.1) nb := by
      intro x x' hxx
      have := (mergedMsg_eq_iff h bin Q.sδ x' x).1 hxx
      show val1 Q.Rn _ = val1 Q.Rn _
      exact congrArg _ this
    have hres : E P (fun x => (Y x - nb x) ^ 2) ≤ 2 := by
      have hRq : Rp Q.r = (Q.Rn : ℝ) := Q.Rp_eq
      have hb := residual_bound P Y nb
        (fun x => mergeBin P (fun x => bin x.1) Q.sδ ks x ≠ bin x.1)
        (c := 8 * Rp Q.r ^ 2) (ε := Rp Q.r ^ 8 * Q.sδ)
        (fun x hx => by
          push Not at hx
          simp only [nb, hx, hbin x]
          rw [val1_idx1 Q.Rn (by rw [← hRq]; exact hY x)]
          exact floor_residual _)
        (fun x => misreport_residual (hY x) (by rw [hRq]; exact abs_val1_le _ _))
        (mis_mergedMsg h bin Q.sδ hs0 hcard hNs)
      exact hb.trans (residual_param _ hr)
    have hvar := hG.2
    have hsq : √Q.δ = Q.sδ := sqrt_δP _
    have hgain := centered_cleanup_gain_clean P (bc Q.I)
      (fun x => mergedMsg S bin Q.sδ x.1) (fun x => Xc Q.I x.1) G hG.1 (L := Q.L) (M := Q.M)
      (δ := Q.δ) (K := 4 * Rp Q.r) (p := pP Q.r) hl hK hM1 (by linarith) hδ0 (δP_le_one _)
      (by simp only [pP]; omega) (tiny_one _ hr) (child_param_sqrt _ hr) rfl
      (fun x => by rw [hsq]; exact hmass x) hvar nb hnm hres
    have hδs : Q.δ ≤ Q.sδ := δP_le_sδP _
    refine ⟨fun x => hδs.trans (hmass x), lt_of_lt_of_le hL0 hgain.2, fun W hW => ?_⟩
    exact centered_cleanup_budget P (fun x => mergedMsg S bin Q.sδ x.1) _ hB0 hW h3
      (sδP_pos _) hmass (neg_log_sδP _) hgain.2 (centered_budget_param _)
  · -- linear cleanup
    have hw := Classical.choose_spec (exists_wit (unifOn S h) hl)
    set S' := Classical.choose (exists_wit (unifOn S h) hl) with hS'def
    have hmsg : (fun x : {x // x ∈ S} => cleanMsg Q S x.1) = splitLabel S' := by
      funext x
      unfold cleanMsg
      rw [dite_eq_left h, dite_eq_right hl, dite_eq_left x.2]
      rfl
    rw [hmsg]
    obtain ⟨hρ0, hρ1, hfail⟩ := hw
    have hρ : 0 < Pr (unifOn S h) S' := lt_of_lt_of_le hδ0 hρ0
    have hgain := linear_cleanup_gain (unifOn S h) (bc Q.I) (fun x => Xc Q.I x.1) S' hL0 hfail hρ
    refine ⟨fun x => ?_, ?_, fun W hW => ?_⟩
    · rw [mass_split]
      split_ifs
      · exact hρ0
      · have := Pr_add_Pr_not (unifOn S h) S'
        have hδh : Q.δ ≤ 1 / 2 := by
          simp only [Prm.δ, δP]
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          have : (2 : ℝ) ^ 1 ≤ 2 ^ HP Q.r :=
            pow_le_pow_right₀ (by norm_num) (by simp only [HP]; nlinarith)
          norm_num at this ⊢; linarith
        linarith
    · have : 0 < Q.M * Pr (unifOn S h) S' := mul_pos (by linarith) hρ
      linarith
    · exact linear_cleanup_budget (unifOn S h) (bc Q.I) (fun x => Xc Q.I x.1) S' hB0 hW h3 hδ0
        hρ0 hρ1 (neg_log_δP _) hfail hL0 (linear_budget_param _ hr)

end PartE

section PartF

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction

variable {n : ℕ}

/-! ## Part 6. The slot refinement policy -/

/-- Step (1) bins: the scheduled bit (or wait) and the rounded old projection. -/
abbrev β0 (Q : Prm n) := Option Bool × Fin (2 * Q.Rn ^ 5 + 2)

/-- The old projection reported in Step (1): `⟪A Dᵀ, J_η V⟫` (Alice) or `⟪U, J_η(A Dᵀ)⟫` (Bob),
with the other player's current mean matrix. -/
def projOld (Q : Prm n) (pa : Bool) (st : Nd n) (z : Cube n) : ℝ :=
  if pa then frobInner (Q.AD z) (J Q.ηM (vavg st.2.1 Q.AD))
  else frobInner (vavg st.1 Q.AD) (J Q.ηM (Q.AD z))

/-- The Step (1) bin of an input. -/
def binP (Q : Prm n) (pa : Bool) (st : Nd n) (z : Cube n) : β0 Q :=
  (turnBit pa (follow Q.p st.2.2) z, idx0 Q.Rn (projOld Q pa st z))

/-- The scheduled bit carried by a Step (1) message code. -/
def codeBit (Q : Prm n) (m : ℕ) : Bool :=
  match (Encodable.decode m : Option (β0 Q)) with
  | some b => b.1.getD false
  | none => false

/-- An idle message (nothing is learned). -/
def idleMv (pa : Bool) (st : Nd n) : Move n := ⟨pa, fun _ => 0, fun _ => st.2.2⟩

/-- A cleanup message of the speaker's side. -/
def cleanMv (Q : Prm n) (pa : Bool) (st : Nd n) : Move n :=
  ⟨pa, cleanMsg Q (own pa st), fun _ => st.2.2⟩

/-- The merged Step (1) message; the reported bit is appended when it is the speaker's turn. -/
def mergeMv (Q : Prm n) (pa : Bool) (st : Nd n) : Move n :=
  ⟨pa, mergedMsg (own pa st) (binP Q pa st) Q.sδ,
    fun m => if isTurn pa (follow Q.p st.2.2) then st.2.2 ++ [codeBit Q m] else st.2.2⟩

/-- Slot `s + 1` (messages `sN, …, sN + N - 1`) belongs to Alice iff `s` is even. -/
def Prm.ownerA (Q : Prm n) (k : ℕ) : Bool := decide (k / Q.N % 2 = 0)

/-- Active slots are the last `2d` of the `T` slots (idle padding comes first). -/
def Prm.Active (Q : Prm n) (k : ℕ) : Prop := Q.T - 2 * Q.d ≤ k / Q.N ∧ k / Q.N < Q.T

open Classical in
/-- **The slot refinement policy.** After a stop (`J ≥ 3B`) or outside the active slots:
idle. Otherwise the first message of the slot is the merged Step (1) message, and the
remaining `2^n` messages run the cleanup loop of the slot owner. -/
def Prm.pol (Q : Prm n) (k : ℕ) (st : Nd n) : Move n :=
  if Q.stopped st ∨ ¬ Q.Active k then idleMv (Q.ownerA k) st
  else if k % Q.N = 0 then mergeMv Q (Q.ownerA k) st else cleanMv Q (Q.ownerA k) st

/-- The run of the policy and its message-level filtration. -/
abbrev Prm.run (Q : Prm n) := XorFG.Refine.run Q.pol
abbrev Prm.Fm (Q : Prm n) := mfilt Q.pol

theorem mul_N_mono (Q : Prm n) : Monotone (fun t : ℕ => t * Q.N) :=
  fun _ _ h => Nat.mul_le_mul_right _ h

/-- **The slot filtration** (sampled at slot endpoints `t N`). -/
def Prm.F (Q : Prm n) : Filt (Omega n) := Q.Fm.sample (fun t => t * Q.N) (mul_N_mono Q)

/-- `good t`: no stop through endpoint `t`. -/
def Prm.good (Q : Prm n) (t : ℕ) (ω : Omega n) : Prop := ¬ Q.stopped (Q.run (t * Q.N) ω)

/-! ### Structural lemmas -/

/-- The speaker's coordinate. -/
def coord (pa : Bool) (ω : Omega n) : Cube n := if pa then ω.1 else ω.2

theorem apply_const (pa : Bool) (c : ℕ) (st : Nd n) (ω : Omega n) :
    (⟨pa, fun _ => c, fun _ => st.2.2⟩ : Move n).apply st ω = st := by
  unfold Move.apply
  split_ifs <;> simp

theorem pol_spk (Q : Prm n) (k : ℕ) (st : Nd n) : (Q.pol k st).spk = Q.ownerA k := by
  unfold Prm.pol
  split_ifs <;> rfl

theorem apply_own (mv : Move n) (st : Nd n) (ω : Omega n) :
    own mv.spk (mv.apply st ω) = (own mv.spk st).filter (fun z => mv.msg z = mv.msg (coord mv.spk ω)) := by
  unfold Move.apply own coord
  cases mv.spk <;> simp

theorem apply_other (mv : Move n) (st : Nd n) (ω : Omega n) :
    own (!mv.spk) (mv.apply st ω) = own (!mv.spk) st := by
  unfold Move.apply own
  cases mv.spk <;> simp

theorem coord_mem_own (Q : Prm n) (pa : Bool) (k : ℕ) (ω : Omega n) :
    coord pa ω ∈ own pa (Q.run k ω) := by
  unfold coord own
  cases pa <;> simp [(mem_run Q.pol k ω).1, (mem_run Q.pol k ω).2]

theorem pol_idle (Q : Prm n) {k : ℕ} {st : Nd n} (h : Q.stopped st ∨ ¬ Q.Active k) :
    Q.pol k st = idleMv (Q.ownerA k) st := by
  unfold Prm.pol; rw [ite_eq_left h]

theorem pol_merge (Q : Prm n) {k : ℕ} {st : Nd n} (h1 : ¬ Q.stopped st) (h2 : Q.Active k)
    (h3 : k % Q.N = 0) : Q.pol k st = mergeMv Q (Q.ownerA k) st := by
  unfold Prm.pol; rw [ite_eq_right (by tauto), ite_eq_left h3]

theorem pol_clean (Q : Prm n) {k : ℕ} {st : Nd n} (h1 : ¬ Q.stopped st) (h2 : Q.Active k)
    (h3 : k % Q.N ≠ 0) : Q.pol k st = cleanMv Q (Q.ownerA k) st := by
  unfold Prm.pol; rw [ite_eq_right (by tauto), ite_eq_right h3]

theorem run_succ_of_idle (Q : Prm n) {k : ℕ} {ω : Omega n}
    (h : Q.stopped (Q.run k ω) ∨ ¬ Q.Active k) : Q.run (k + 1) ω = Q.run k ω := by
  rw [Prm.run, run_succ, pol_idle Q h]
  exact apply_const _ _ _ _

theorem run_succ_of_stopped (Q : Prm n) {k : ℕ} {ω : Omega n} (h : Q.stopped (Q.run k ω)) :
    Q.run (k + 1) ω = Q.run k ω := run_succ_of_idle Q (Or.inl h)

theorem run_succ_of_not_active (Q : Prm n) {k : ℕ} (h : ¬ Q.Active k) (ω : Omega n) :
    Q.run (k + 1) ω = Q.run k ω := run_succ_of_idle Q (Or.inr h)

theorem info_anti {S S' : Finset (Cube n)} (h : S' ⊆ S) (hS' : S'.Nonempty) : info S ≤ info S' := by
  unfold info
  have h1 : (0 : ℝ) < S'.card := by exact_mod_cast hS'.card_pos
  have h2 : (S'.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card h
  have h0 : (0 : ℝ) < S.card := lt_of_lt_of_le h1 h2
  apply Real.log_le_log (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) h1 h2

theorem Jn_mono (Q : Prm n) (k : ℕ) (ω : Omega n) : Jn (Q.run k ω) ≤ Jn (Q.run (k + 1) ω) := by
  unfold Jn
  have hs := run_sub Q.pol k ω
  have hn := run_nonempty Q.pol (k + 1) ω
  exact add_le_add (info_anti hs.1 hn.1) (info_anti hs.2 hn.2)

theorem Jn_mono_le (Q : Prm n) {k k' : ℕ} (h : k ≤ k') (ω : Omega n) :
    Jn (Q.run k ω) ≤ Jn (Q.run k' ω) := by
  induction k', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k' _ ih => exact ih.trans (Jn_mono Q k' ω)

theorem stopped_mono (Q : Prm n) {k k' : ℕ} (h : k ≤ k') {ω : Omega n}
    (hs : Q.stopped (Q.run k ω)) : Q.stopped (Q.run k' ω) :=
  le_trans hs (Jn_mono_le Q h ω)

theorem div_slot (Q : Prm n) (s j : ℕ) (hj : j < Q.N) : (s * Q.N + j) / Q.N = s := by
  have hN : 0 < Q.N := by simp [Prm.N]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hj, zero_add]

theorem ownerA_slot (Q : Prm n) (s j : ℕ) (hj : j < Q.N) :
    Q.ownerA (s * Q.N + j) = decide (s % 2 = 0) := by
  unfold Prm.ownerA; rw [div_slot Q s j hj]

theorem active_slot (Q : Prm n) (s j : ℕ) (hj : j < Q.N) :
    Q.Active (s * Q.N + j) ↔ Q.T - 2 * Q.d ≤ s ∧ s < Q.T := by
  unfold Prm.Active; rw [div_slot Q s j hj]

/-- **Only the slot owner moves**: during slot `s + 1` the other player's side is constant. -/
theorem other_const (Q : Prm n) (s j : ℕ) (hj : j ≤ Q.N) (ω : Omega n) :
    own (!decide (s % 2 = 0)) (Q.run (s * Q.N + j) ω) = own (!decide (s % 2 = 0)) (Q.run (s * Q.N) ω) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih (by omega), show s * Q.N + (j + 1) = s * Q.N + j + 1 by ring, Prm.run, run_succ]
    have hs := pol_spk Q (s * Q.N + j) (Q.run (s * Q.N + j) ω)
    rw [ownerA_slot Q s j (by omega)] at hs
    have := apply_other (Q.pol (s * Q.N + j) (Q.run (s * Q.N + j) ω)) (Q.run (s * Q.N + j) ω) ω
    rw [hs] at this
    exact this

end PartF

section PartG

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction

variable {n : ℕ}

/-! ## Part 7. Termination of the cleanup loop and cleanliness at good endpoints -/

/-- **Every cleanup split is non-trivial**: at an unclean side, every child is a proper subset
(the paper: "no centered cleanup split is trivial"; linear splits have mass in `[δ, 1/2]`). -/
theorem cleanup_shrink {Q : Prm n} (hQ : Q.Ok) {S : Finset (Cube n)} (hS : ¬ SideClean Q S)
    {z : Cube n} (hz : z ∈ S) :
    (S.filter (fun x => cleanMsg Q S x = cleanMsg Q S z)).card < S.card := by
  have h : S.Nonempty := ⟨z, hz⟩
  have hnc : ¬ Clean (unifOn S h) (bc Q.I) (fun x => Xc Q.I x.1) Q.M Q.L Q.δ :=
    fun hc => hS ⟨h, hc⟩
  obtain ⟨-, hpos, -⟩ := cleanup_spec hQ h hnc
  by_contra hle
  push Not at hle
  have heq : S.filter (fun x => cleanMsg Q S x = cleanMsg Q S z) = S :=
    eq_of_subset_of_card_le (filter_subset _ _) hle
  have hall : ∀ x ∈ S, cleanMsg Q S x = cleanMsg Q S z := by
    intro x hx
    rw [← heq] at hx
    exact (mem_filter.1 hx).2
  have hdF : ∀ x : {x // x ∈ S}, dF (unifOn S h) Q.L (fun x => cleanMsg Q S x.1)
      (fun x => coordA (bc Q.I) (Xc Q.I x.1)) (fun x => coordD (bc Q.I) (Xc Q.I x.1)) x = 0 := by
    intro x
    rw [dF_node h Q.L (cleanMsg Q S) x]
    have : S.filter (fun x' => cleanMsg Q S x' = cleanMsg Q S x.1) = S := by
      rw [hall x.1 x.2]; exact heq
    rw [this, sub_self]
  have : (dF (unifOn S h) Q.L (fun x => cleanMsg Q S x.1)
      (fun x => coordA (bc Q.I) (Xc Q.I x.1)) (fun x => coordD (bc Q.I) (Xc Q.I x.1)))
      = fun _ => 0 := funext hdF
  rw [this, E_zero] at hpos
  exact lt_irrefl _ hpos

theorem own_eq (pa : Bool) (st : Nd n) : own pa st = if pa then st.1 else st.2.1 := rfl

/-- One cleanup round: the state is unchanged if the side is clean, and the side strictly
shrinks otherwise. -/
theorem clean_round (Q : Prm n) (hQ : Q.Ok) {k : ℕ} {ω : Omega n}
    (h1 : ¬ Q.stopped (Q.run k ω)) (h2 : Q.Active k) (h3 : k % Q.N ≠ 0) :
    (SideClean Q (own (Q.ownerA k) (Q.run k ω)) → Q.run (k + 1) ω = Q.run k ω) ∧
    (¬ SideClean Q (own (Q.ownerA k) (Q.run k ω)) →
      (own (Q.ownerA k) (Q.run (k + 1) ω)).card < (own (Q.ownerA k) (Q.run k ω)).card) := by
  have hpol := pol_clean Q h1 h2 h3
  constructor
  · intro hc
    rw [Prm.run, run_succ, hpol]
    unfold cleanMv
    rw [cleanMsg_of_clean Q hc]
    exact apply_const _ _ _ _
  · intro hnc
    have e := apply_own (Q.pol k (Q.run k ω)) (Q.run k ω) ω
    rw [pol_spk] at e
    rw [Prm.run, run_succ, e, hpol]
    exact cleanup_shrink hQ hnc (coord_mem_own Q _ k ω)

theorem card_le_two_pow (S : Finset (Cube n)) : S.card ≤ 2 ^ n := by
  have := card_le_univ S
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this

/-- **The cleanup loop terminates within the slot**: at the end of an active slot that is not
stopped, the owner's side is clean. -/
theorem owner_clean_end (Q : Prm n) (hQ : Q.Ok) {s : ℕ} (hs : Q.T - 2 * Q.d ≤ s ∧ s < Q.T)
    {ω : Omega n} (hgood : ¬ Q.stopped (Q.run (s * Q.N + Q.N) ω)) :
    SideClean Q (own (decide (s % 2 = 0)) (Q.run (s * Q.N + Q.N) ω)) := by
  set pa := decide (s % 2 = 0)
  have claim : ∀ j, 1 ≤ j → j ≤ Q.N →
      SideClean Q (own pa (Q.run (s * Q.N + j) ω)) ∨
        (own pa (Q.run (s * Q.N + j) ω)).card + j ≤ 2 ^ n + 1 := by
    intro j hj1 hjN
    induction j, hj1 using Nat.le_induction with
    | base => right; have := card_le_two_pow (own pa (Q.run (s * Q.N + 1) ω)); omega
    | succ j hj ih =>
      have hjN' : j < Q.N := by omega
      have hk : (s * Q.N + j) % Q.N = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjN']
      have hact : Q.Active (s * Q.N + j) := (active_slot Q s j hjN').2 hs
      have hns : ¬ Q.stopped (Q.run (s * Q.N + j) ω) := fun hst =>
        hgood (stopped_mono Q (by omega) hst)
      have hown : Q.ownerA (s * Q.N + j) = pa := ownerA_slot Q s j hjN'
      have hr := clean_round Q hQ hns hact (by rw [hk]; omega)
      rw [hown] at hr
      rw [show s * Q.N + (j + 1) = s * Q.N + j + 1 by ring]
      by_cases hc : SideClean Q (own pa (Q.run (s * Q.N + j) ω))
      · left; rw [hr.1 hc]; exact hc
      · right
        have := hr.2 hc
        rcases ih (by omega) with h | h
        · exact absurd h hc
        · omega
  rcases claim Q.N (by simp [Prm.N]) le_rfl with h | h
  · exact h
  · exfalso
    have hne : (own pa (Q.run (s * Q.N + Q.N) ω)).Nonempty :=
      ⟨_, coord_mem_own Q pa _ ω⟩
    have := hne.card_pos
    have h' : (own pa (Q.run (s * Q.N + Q.N) ω)).card + Q.N ≤ Q.N := h
    omega

theorem run_inactive_slot (Q : Prm n) {s : ℕ} (hs : ¬ (Q.T - 2 * Q.d ≤ s ∧ s < Q.T))
    (ω : Omega n) : ∀ j, j ≤ Q.N → Q.run (s * Q.N + j) ω = Q.run (s * Q.N) ω := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show s * Q.N + (j + 1) = s * Q.N + j + 1 by ring,
      run_succ_of_not_active Q (fun h => hs ((active_slot Q s j (by omega)).1 h)), ih (by omega)]

theorem good_succ_le (Q : Prm n) {t : ℕ} {ω : Omega n} (h : Q.good (t + 1) ω) : Q.good t ω :=
  fun hs => h (stopped_mono Q (Nat.mul_le_mul_right _ (by omega)) hs)

/-- **Both sides are clean at every good endpoint** (Sec. 4: "both sides are clean and unclipped
at `t - 1` and `t`"), given that the root is clean (Sec. 4, "The root is clean"). -/
theorem clean_at_good (Q : Prm n) (hQ : Q.Ok) (hroot : SideClean Q univ) :
    ∀ t ω, Q.good t ω → SideClean Q (Q.run (t * Q.N) ω).1 ∧ SideClean Q (Q.run (t * Q.N) ω).2.1 := by
  intro t
  induction t with
  | zero => intro ω _; simp only [zero_mul]; exact ⟨hroot, hroot⟩
  | succ t ih =>
    intro ω hg
    have ih' := ih ω (good_succ_le Q hg)
    have e : (t + 1) * Q.N = t * Q.N + Q.N := by ring
    have hg : ¬ Q.stopped (Q.run (t * Q.N + Q.N) ω) := by rw [← e]; exact hg
    rw [e]
    by_cases hs : Q.T - 2 * Q.d ≤ t ∧ t < Q.T
    · have h1 := owner_clean_end Q hQ hs hg
      have h2 := other_const Q t Q.N le_rfl ω
      cases hpa : decide (t % 2 = 0)
      · rw [hpa] at h1 h2
        simp only [own, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at h1 h2
        exact ⟨by rw [h2]; exact ih'.1, h1⟩
      · rw [hpa] at h1 h2
        simp only [own, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at h1 h2
        exact ⟨h1, by rw [h2]; exact ih'.2⟩
    · rw [run_inactive_slot Q hs ω Q.N le_rfl]
      exact ih'

end PartG

section PartH

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction

variable {n : ℕ}

/-! ## Part 8. One message seen from the speaker's side -/

/-- Replace the speaker's coordinate of `ω` by `z`. -/
def pair (pa : Bool) (z : Cube n) (ω : Omega n) : Omega n := if pa then (z, ω.2) else (ω.1, z)

theorem coord_pair (pa : Bool) (z : Cube n) (ω : Omega n) : coord pa (pair pa z ω) = z := by
  cases pa <;> rfl

theorem apply_pair (mv : Move n) (st : Nd n) (ω ω' : Omega n) :
    mv.apply st ω' = mv.apply st (pair mv.spk (coord mv.spk ω') ω) := by
  unfold Move.apply pair coord
  cases mv.spk <;> simp

/-- **A message step from the speaker's side**: conditioning a function of the node before and
after message `k` on the atom of `ω` is the average over the speaker's side. -/
theorem condE_step (Q : Prm n) (k : ℕ) (f : Nd n → Nd n → ℝ) (ω : Omega n) :
    condE (unif2 n) (Q.Fm.σ k) (fun ω' => f (Q.run k ω') (Q.run (k + 1) ω')) ω
      = vavg (own (Q.pol k (Q.run k ω)).spk (Q.run k ω))
          (fun z => f (Q.run k ω) ((Q.pol k (Q.run k ω)).apply (Q.run k ω)
            (pair (Q.pol k (Q.run k ω)).spk z ω))) := by
  set st := Q.run k ω
  set mv := Q.pol k st
  rw [Assembly.condE_congr_atom (unif2 n) (g := fun ω' => f st (mv.apply st
    (pair mv.spk (coord mv.spk ω') ω)))]
  · unfold own coord
    cases hs : mv.spk
    · simp only [Bool.false_eq_true, ite_false]
      exact mcondE_snd Q.pol k (fun z => f st (mv.apply st (pair false z ω))) ω
    · simp only [ite_true]
      exact mcondE_fst Q.pol k (fun z => f st (mv.apply st (pair true z ω))) ω
  · intro ω' hω'
    rw [mem_atom, mfilt_eq_iff] at hω'
    have hω'' : Q.run k ω' = st := hω'
    show f (Q.run k ω') (Q.pol k (Q.run k ω') |>.apply (Q.run k ω') ω') = _
    rw [hω'']
    exact congrArg _ (apply_pair mv st ω ω')

theorem own_apply_pair (mv : Move n) (st : Nd n) (z : Cube n) (ω : Omega n) :
    own mv.spk (mv.apply st (pair mv.spk z ω)) = (own mv.spk st).filter (fun x => mv.msg x = mv.msg z) := by
  rw [apply_own, coord_pair]

theorem other_apply_pair (mv : Move n) (st : Nd n) (z : Cube n) (ω : Omega n) :
    own (!mv.spk) (mv.apply st (pair mv.spk z ω)) = own (!mv.spk) st := apply_other _ _ _

theorem Jn_own (pa : Bool) (st : Nd n) : Jn st = info (own pa st) + info (own (!pa) st) := by
  unfold Jn own; cases pa <;> simp [add_comm]

theorem info_filter {S : Finset (Cube n)} (h : S.Nonempty) (m : Cube n → ℕ) (x : {x // x ∈ S}) :
    info (S.filter (fun x' => m x' = m x.1))
      = info S + -Real.log (mass (unifOn S h) (fun x => m x.1) x) := by
  rw [mass_unifOn h m x]
  unfold info
  have h1 : (0 : ℝ) < (S.filter (fun x' => m x' = m x.1)).card := by
    exact_mod_cast card_filter_pos m x
  have h2 : (0 : ℝ) < S.card := by exact_mod_cast h.card_pos
  rw [Real.log_div (by positivity) h1.ne', Real.log_div (by positivity) h2.ne',
    Real.log_div h1.ne' h2.ne']
  ring

/-- The information of the child node of `z`. -/
theorem Jn_child (mv : Move n) (st : Nd n) (h : (own mv.spk st).Nonempty) (z : {x // x ∈ own mv.spk st})
    (ω : Omega n) :
    Jn (mv.apply st (pair mv.spk z.1 ω))
      = Jn st + -Real.log (mass (unifOn _ h) (fun x => mv.msg x.1) z) := by
  rw [Jn_own mv.spk, Jn_own mv.spk st, own_apply_pair, other_apply_pair, info_filter h mv.msg z]
  ring

/-- The two-sided potential `F = F_A + F_B` at a node. -/
def Fn (Q : Prm n) (st : Nd n) : ℝ := FpairS Q.I Q.L st.1 + FpairS Q.I Q.L st.2.1

theorem Fn_own (Q : Prm n) (pa : Bool) (st : Nd n) :
    Fn Q st = FpairS Q.I Q.L (own pa st) + FpairS Q.I Q.L (own (!pa) st) := by
  unfold Fn own; cases pa <;> simp [add_comm]

theorem Fn_child (Q : Prm n) (mv : Move n) (st : Nd n) (h : (own mv.spk st).Nonempty)
    (z : {x // x ∈ own mv.spk st}) (ω : Omega n) :
    Fn Q (mv.apply st (pair mv.spk z.1 ω)) - Fn Q st
      = dF (unifOn _ h) Q.L (fun x => mv.msg x.1) (fun x => coordA (bc Q.I) (Xc Q.I x.1))
          (fun x => coordD (bc Q.I) (Xc Q.I x.1)) z := by
  rw [Fn_own Q mv.spk, Fn_own Q mv.spk st, own_apply_pair, other_apply_pair, dF_node h Q.L mv.msg z]
  ring

theorem own_nonempty (Q : Prm n) (k : ℕ) (ω : Omega n) (pa : Bool) :
    (own pa (Q.run k ω)).Nonempty := ⟨_, coord_mem_own Q pa k ω⟩

/-- Conditioning a step quantity: the vavg over the side equals the node expectation. -/
theorem condE_step_node (Q : Prm n) (k : ℕ) (f : Nd n → Nd n → ℝ) (ω : Omega n) :
    condE (unif2 n) (Q.Fm.σ k) (fun ω' => f (Q.run k ω') (Q.run (k + 1) ω')) ω
      = E (unifOn _ (own_nonempty Q k ω (Q.pol k (Q.run k ω)).spk))
          (fun z => f (Q.run k ω) ((Q.pol k (Q.run k ω)).apply (Q.run k ω)
            (pair (Q.pol k (Q.run k ω)).spk z.1 ω))) := by
  rw [condE_step]
  exact (E_unifOn _ (fun z => f (Q.run k ω) ((Q.pol k (Q.run k ω)).apply (Q.run k ω)
    (pair (Q.pol k (Q.run k ω)).spk z ω)))).symm

end PartH

section PartI

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction

variable {n : ℕ}

/-! ## Part 9. Per-message hypotheses of the information budget -/

theorem pol_cases (Q : Prm n) (k : ℕ) (st : Nd n) :
    ((Q.stopped st ∨ ¬ Q.Active k) ∧ Q.pol k st = idleMv (Q.ownerA k) st) ∨
    ((¬ Q.stopped st ∧ Q.Active k ∧ k % Q.N = 0) ∧ Q.pol k st = mergeMv Q (Q.ownerA k) st) ∨
    ((¬ Q.stopped st ∧ Q.Active k ∧ k % Q.N ≠ 0) ∧ Q.pol k st = cleanMv Q (Q.ownerA k) st) := by
  by_cases h1 : Q.stopped st ∨ ¬ Q.Active k
  · exact Or.inl ⟨h1, pol_idle Q h1⟩
  · push Not at h1
    by_cases h3 : k % Q.N = 0
    · exact Or.inr (Or.inl ⟨⟨h1.1, h1.2, h3⟩, pol_merge Q h1.1 h1.2 h3⟩)
    · exact Or.inr (Or.inr ⟨⟨h1.1, h1.2, h3⟩, pol_clean Q h1.1 h1.2 h3⟩)

theorem mass_const {S : Finset (Cube n)} (h : S.Nonempty) (c : ℕ) (x : {x // x ∈ S}) :
    mass (unifOn S h) (fun _ => c) x = 1 := by
  have := mass_unifOn h (fun _ => c) x
  rw [this, filter_true_of_mem (fun _ _ => rfl), div_self]
  exact_mod_cast h.card_pos.ne'

theorem dF_const (Q : Prm n) {S : Finset (Cube n)} (h : S.Nonempty) (c : ℕ) (x : {x // x ∈ S}) :
    dF (unifOn S h) Q.L (fun _ => c) (fun x => coordA (bc Q.I) (Xc Q.I x.1))
      (fun x => coordD (bc Q.I) (Xc Q.I x.1)) x = 0 := by
  have := dF_node (I := Q.I) h Q.L (fun _ => c) x
  rw [filter_true_of_mem (fun _ _ => rfl), sub_self] at this
  exact this

theorem card_β0_le (Q : Prm n) (hQ : Q.Ok) : (Fintype.card (β0 Q) : ℝ) ≤ Rp Q.r ^ 8 := by
  have hR := Rp_ge_sixteen _ hQ.four_le_r
  have hc : Fintype.card (β0 Q) = 3 * (2 * Q.Rn ^ 5 + 2) := by
    simp [β0, Fintype.card_prod, Fintype.card_option, Fintype.card_bool]
  rw [hc]
  unfold Rp at hR ⊢
  push_cast
  set x : ℝ := (2 : ℝ) ^ Q.r
  have h5 : (1 : ℝ) ≤ x ^ 5 := one_le_pow₀ (by linarith)
  have h3 : (16 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hR 3
  have e : x ^ 8 = x ^ 3 * x ^ 5 := by ring
  nlinarith

theorem mass_clean_aux (Q : Prm n) (hQ : Q.Ok) (S : Finset (Cube n)) (h : S.Nonempty)
    (x : {x // x ∈ S}) : Q.δ ≤ mass (unifOn S h) (fun x => cleanMsg Q S x.1) x := by
  by_cases hc : SideClean Q S
  · rw [show (fun x : {x // x ∈ S} => cleanMsg Q S x.1) = fun _ => 0 by
      rw [cleanMsg_of_clean Q hc]]
    exact (mass_const h 0 x).symm ▸ δP_le_one _
  · exact (cleanup_spec hQ h (fun hc' => hc ⟨h, hc'⟩)).1 x

/-- **Every message has children of conditional mass `≥ δ`**. -/
theorem step_mass (Q : Prm n) (hQ : Q.Ok) (pa : Bool) (st : Nd n) :
    ∀ mv : Move n, (mv = idleMv pa st ∨ mv = mergeMv Q pa st ∨ mv = cleanMv Q pa st) →
      ∀ (h : (own mv.spk st).Nonempty) (x : {x // x ∈ own mv.spk st}),
        Q.δ ≤ mass (unifOn _ h) (fun x => mv.msg x.1) x := by
  have hδ1 : Q.δ ≤ 1 := δP_le_one _
  rintro mv (rfl | rfl | rfl) h x
  · exact (mass_const h 0 x).symm ▸ hδ1
  · exact (δP_le_sδP _).trans (mass_mergedMsg h (binP Q pa st) Q.sδ (sδP_pos _).le
      (card_β0_le Q hQ) (merge_param _ hQ.one_le_r) x)
  · exact mass_clean_aux Q hQ (own pa st) h x

theorem budget_const (Q : Prm n) (S : Finset (Cube n)) (h : S.Nonempty) (W : ℝ) :
    E (unifOn S h) (fun x => (W + -Real.log (mass (unifOn S h) (fun _ => (0 : ℕ)) x)) ^ Q.q
        - W ^ Q.q)
      ≤ 2⁻¹ ^ 10 * W ^ (Q.q - 1) * E (unifOn S h) (dF (unifOn S h) Q.L (fun _ => (0 : ℕ))
        (fun x => coordA (bc Q.I) (Xc Q.I x.1)) (fun x => coordD (bc Q.I) (Xc Q.I x.1))) := by
  have e1 : (fun x : {x // x ∈ S} => (W + -Real.log (mass (unifOn S h) (fun _ => (0 : ℕ)) x)) ^ Q.q
      - W ^ Q.q) = fun _ => 0 := by
    funext x; rw [mass_const h 0 x, Real.log_one, neg_zero, add_zero, sub_self]
  have e2 : dF (unifOn S h) Q.L (fun _ => (0 : ℕ))
      (fun x => coordA (bc Q.I) (Xc Q.I x.1)) (fun x => coordD (bc Q.I) (Xc Q.I x.1))
      = fun _ => 0 := funext (dF_const Q h 0)
  rw [e1, e2, E_zero, mul_zero]

theorem budget_clean_aux (Q : Prm n) (hQ : Q.Ok) (S : Finset (Cube n)) (h : S.Nonempty) (W : ℝ)
    (hW : Q.B ≤ W) :
    E (unifOn S h) (fun x => (W + -Real.log (mass (unifOn S h)
        (fun x => cleanMsg Q S x.1) x)) ^ Q.q - W ^ Q.q)
      ≤ 2⁻¹ ^ 10 * W ^ (Q.q - 1) * E (unifOn S h) (dF (unifOn S h) Q.L
        (fun x => cleanMsg Q S x.1)
        (fun x => coordA (bc Q.I) (Xc Q.I x.1)) (fun x => coordD (bc Q.I) (Xc Q.I x.1))) := by
  by_cases hc : SideClean Q S
  · rw [show (fun x : {x // x ∈ S} => cleanMsg Q S x.1) = fun _ => 0 by
      rw [cleanMsg_of_clean Q hc]]
    exact budget_const Q S h W
  · exact (cleanup_spec hQ h (fun hc' => hc ⟨h, hc'⟩)).2.2 W hW

/-- **Budget drift of a non-scheduled message** (idle or cleanup). -/
theorem step_budget (Q : Prm n) (hQ : Q.Ok) (pa : Bool) (st : Nd n) :
    ∀ mv : Move n, (mv = idleMv pa st ∨ mv = cleanMv Q pa st) →
      ∀ (h : (own mv.spk st).Nonempty) (W : ℝ), Q.B ≤ W →
        E (unifOn _ h) (fun x => (W + -Real.log (mass (unifOn _ h) (fun x => mv.msg x.1) x)) ^ Q.q
            - W ^ Q.q)
          ≤ 2⁻¹ ^ 10 * W ^ (Q.q - 1) * E (unifOn _ h) (dF (unifOn _ h) Q.L (fun x => mv.msg x.1)
            (fun x => coordA (bc Q.I) (Xc Q.I x.1)) (fun x => coordD (bc Q.I) (Xc Q.I x.1))) := by
  rintro mv (rfl | rfl) h W hW
  · exact budget_const Q _ h W
  · exact budget_clean_aux Q hQ (own pa st) h W hW

/-- A scheduled (Step (1)) message has `E[ΔF] ≥ 0` (eq. (F-drift)). -/
theorem step_drift_nonneg (Q : Prm n) (hQ : Q.Ok) {S : Finset (Cube n)} (h : S.Nonempty) (m : Cube n → ℕ) :
    0 ≤ E (unifOn S h) (dF (unifOn S h) Q.L (fun x => m x.1)
      (fun x => coordA (bc Q.I) (Xc Q.I x.1)) (fun x => coordD (bc Q.I) (Xc Q.I x.1))) := by
  have hL0 : 0 < Q.L := by
    have := MP_ge_one _ hQ.one_le_r; simp only [Prm.L, LP]; linarith
  refine le_trans ?_ (drift_ge_shift (unifOn S h) (fun x => m x.1) _ _ hL0)
  exact E_nonneg _ fun x => by positivity

end PartI

section PartJ

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction

variable {n : ℕ}

/-! ## Part 10. The information budget along the refined tree (Lemma 4.1) -/

/-- `J` at message time `k`. -/
def Prm.Jm (Q : Prm n) (k : ℕ) (ω : Omega n) : ℝ := Jn (Q.run k ω)
/-- `F` at message time `k`. -/
def Prm.Fk (Q : Prm n) (k : ℕ) (ω : Omega n) : ℝ := Fn Q (Q.run k ω)

theorem pol_disj (Q : Prm n) (k : ℕ) (st : Nd n) :
    Q.pol k st = idleMv (Q.ownerA k) st ∨ Q.pol k st = mergeMv Q (Q.ownerA k) st ∨
      Q.pol k st = cleanMv Q (Q.ownerA k) st := by
  rcases pol_cases Q k st with h | h | h
  · exact Or.inl h.2
  · exact Or.inr (Or.inl h.2)
  · exact Or.inr (Or.inr h.2)

theorem spk_pol_eq (Q : Prm n) (k : ℕ) (st : Nd n) : (Q.pol k st).spk = Q.ownerA k := pol_spk Q k st

/-- The speaker's coordinate as a point of the node space. -/
def zpt (Q : Prm n) (k : ℕ) (ω : Omega n) : {x // x ∈ own (Q.pol k (Q.run k ω)).spk (Q.run k ω)} :=
  ⟨coord (Q.pol k (Q.run k ω)).spk ω, coord_mem_own Q _ k ω⟩

theorem Jm_succ (Q : Prm n) (k : ℕ) (ω : Omega n) :
    Q.Jm (k + 1) ω = Q.Jm k ω + -Real.log (mass (unifOn _ (own_nonempty Q k ω _))
      (fun x => (Q.pol k (Q.run k ω)).msg x.1) (zpt Q k ω)) := by
  show Jn (run Q.pol (k + 1) ω) = Jn (run Q.pol k ω) + _
  rw [run_succ, apply_pair _ _ ω ω]
  exact Jn_child _ _ (own_nonempty Q k ω _) (zpt Q k ω) ω

theorem Jm_incr (Q : Prm n) (hQ : Q.Ok) (k : ℕ) (ω : Omega n) :
    0 ≤ Q.Jm (k + 1) ω - Q.Jm k ω ∧ Q.Jm (k + 1) ω - Q.Jm k ω ≤ Q.H := by
  rw [Jm_succ, add_sub_cancel_left]
  have hm := step_mass Q hQ (Q.ownerA k) (Q.run k ω) _ (pol_disj Q k (Q.run k ω))
    (own_nonempty Q k ω _)
  exact info_incr_bounds _ _ (δP_pos _) hm (neg_log_δP _) _

theorem Jm_zero (Q : Prm n) (ω : Omega n) : Q.Jm 0 ω = 0 := by
  simp [Prm.Jm, Jn, Prm.run, run, root, info, card_univ, Fintype.card_bool]

theorem Jm_stop (Q : Prm n) (k : ℕ) (ω : Omega n) (h : 3 * Q.B ≤ Q.Jm k ω) :
    Q.Jm (k + 1) ω = Q.Jm k ω := by
  unfold Prm.Jm; rw [run_succ_of_stopped Q h]

/-- **`J ≤ 4B` at every node** (Lemma 4.1). -/
theorem Jm_le (Q : Prm n) (hQ : Q.Ok) (k : ℕ) (ω : Omega n) : Q.Jm k ω ≤ 4 * Q.B := by
  have hd := hQ.one_le_d
  have hr := hQ.one_le_r
  have hB : 0 ≤ Q.B := by
    have := natCast_ge _ hd; have := natCast_ge _ hr; simp only [Prm.B, BP]; positivity
  exact info_le_four Q.Jm (H_le_B _ _ hd hr) hB (Nat.cast_nonneg _) (Jm_zero Q)
    (fun t ω => (Jm_incr Q hQ t ω).2) (Jm_stop Q) k ω

theorem condE_Jq_step (Q : Prm n) (k : ℕ) (ω : Omega n) :
    condE (unif2 n) (Q.Fm.σ k) (fun ω' => (Q.B + Q.Jm (k + 1) ω') ^ Q.q - (Q.B + Q.Jm k ω') ^ Q.q) ω
      = E (unifOn _ (own_nonempty Q k ω (Q.pol k (Q.run k ω)).spk))
          (fun x => ((Q.B + Q.Jm k ω) + -Real.log (mass (unifOn _ (own_nonempty Q k ω _))
            (fun x => (Q.pol k (Q.run k ω)).msg x.1) x)) ^ Q.q - (Q.B + Q.Jm k ω) ^ Q.q) := by
  have := condE_step_node Q k (fun st st' => (Q.B + Jn st') ^ Q.q - (Q.B + Jn st) ^ Q.q) ω
  simp only [Prm.Jm]
  rw [this]
  congr 1
  funext x
  rw [Jn_child _ _ (own_nonempty Q k ω _) x ω]
  ring

theorem condE_F_step (Q : Prm n) (k : ℕ) (ω : Omega n) :
    condE (unif2 n) (Q.Fm.σ k) (fun ω' => Q.Fk (k + 1) ω' - Q.Fk k ω') ω
      = E (unifOn _ (own_nonempty Q k ω (Q.pol k (Q.run k ω)).spk))
          (dF (unifOn _ (own_nonempty Q k ω _)) Q.L (fun x => (Q.pol k (Q.run k ω)).msg x.1)
            (fun x => coordA (bc Q.I) (Xc Q.I x.1)) (fun x => coordD (bc Q.I) (Xc Q.I x.1))) := by
  have := condE_step_node Q k (fun st st' => Fn Q st' - Fn Q st) ω
  simp only [Prm.Fk]
  rw [this]
  congr 1
  funext x
  exact Fn_child Q _ _ (own_nonempty Q k ω _) x ω

/-- The scheduled (Step (1)) messages. -/
def Prm.sched (Q : Prm n) (k : ℕ) (ω : Omega n) : Prop :=
  k % Q.N = 0 ∧ Q.Active k ∧ ¬ Q.stopped (Q.run k ω)

theorem B_le_W (Q : Prm n) (k : ℕ) (ω : Omega n) : Q.B ≤ Q.B + Q.Jm k ω := by
  have := run_nonempty Q.pol k ω
  have : 0 ≤ Q.Jm k ω := add_nonneg (info_nonneg this.1) (info_nonneg this.2)
  linarith

theorem hclean_step (Q : Prm n) (hQ : Q.Ok) (k : ℕ) (ω : Omega n) (hs : ¬ Q.sched k ω) :
    condE (unif2 n) (Q.Fm.σ k) (fun ω' => (Q.B + Q.Jm (k + 1) ω') ^ Q.q - (Q.B + Q.Jm k ω') ^ Q.q) ω
      ≤ 2⁻¹ ^ 10 * (Q.B + Q.Jm k ω) ^ (Q.q - 1)
        * condE (unif2 n) (Q.Fm.σ k) (fun ω' => Q.Fk (k + 1) ω' - Q.Fk k ω') ω := by
  rw [condE_Jq_step, condE_F_step]
  have hdisj : Q.pol k (Q.run k ω) = idleMv (Q.ownerA k) (Q.run k ω) ∨
      Q.pol k (Q.run k ω) = cleanMv Q (Q.ownerA k) (Q.run k ω) := by
    rcases pol_cases Q k (Q.run k ω) with h | h | h
    · exact Or.inl h.2
    · exact absurd ⟨h.1.2.2, h.1.2.1, h.1.1⟩ hs
    · exact Or.inr h.2
  exact step_budget Q hQ (Q.ownerA k) (Q.run k ω) _ hdisj _ _ (B_le_W Q k ω)

theorem hsched_step (Q : Prm n) (hQ : Q.Ok) (k : ℕ) (ω : Omega n) :
    0 ≤ condE (unif2 n) (Q.Fm.σ k) (fun ω' => Q.Fk (k + 1) ω' - Q.Fk k ω') ω := by
  rw [condE_F_step]
  exact step_drift_nonneg Q hQ _ _

open Classical in
theorem sched_count (Q : Prm n) (hQ : Q.Ok) (ω : Omega n) :
    ((range (Q.T * Q.N)).filter (fun k => Q.sched k ω)).card ≤ 2 * Q.d := by
  classical
  have hN : 0 < Q.N := by simp [Prm.N]
  have hsub : (range (Q.T * Q.N)).filter (fun k => Q.sched k ω)
      ⊆ (Ico (Q.T - 2 * Q.d) Q.T).image (fun s => s * Q.N) := by
    intro k hk
    rw [mem_filter] at hk
    obtain ⟨-, h0, ⟨h1, h2⟩, -⟩ := hk
    rw [mem_image]
    refine ⟨k / Q.N, mem_Ico.2 ⟨h1, h2⟩, ?_⟩
    have := Nat.div_add_mod k Q.N
    rw [h0, add_zero] at this
    linarith [Nat.mul_comm (k / Q.N) Q.N]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [Nat.card_Ico]
  have := hQ.two_d_le_T
  simp only [Prm.T]
  omega

theorem sched_meas (Q : Prm n) (k : ℕ) : Meas (Q.Fm.σ k) (fun ω => Q.sched k ω) := by
  have := meas_of_run Q.pol k (fun st => k % Q.N = 0 ∧ Q.Active k ∧ ¬ Q.stopped st)
  exact this

theorem Fk_nonneg (Q : Prm n) (hQ : Q.Ok) (k : ℕ) (ω : Omega n) : 0 ≤ Q.Fk k ω := by
  have hL : 0 ≤ Q.L := by
    have := MP_ge_one _ hQ.one_le_r; simp only [Prm.L, LP]; linarith
  unfold Prm.Fk Fn FpairS
  have h1 := matPot_nonneg hL (covS Q.I (Q.run k ω).1)
  have h2 := matPot_nonneg hL (covS Q.I (Q.run k ω).2.1)
  positivity

/-! ### Bridge to eq. (F-pot) of `Hypercube.F_bound` -/

theorem sParam_two (B : ℕ) : sParam 2 B = 256 := by simp [sParam]

theorem covS_eq_C0mat (I : Finset (Fin n)) (B : ℕ) (S : Finset (Cube n)) :
    covS I S = C0mat 2 I (univ \ I) (sParam 2 B) S := by
  rw [sParam_two]
  ext i j
  simp only [covS, C0mat, crossMat, Matrix.of_apply, avgOn, vavg, smul_eq_mul, Dv, Av]
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  rw [div_eq_inv_mul]

theorem LP_eq_Lpar (r : ℕ) : LP r = Lpar r := by simp [LP, Lpar, MP, Mpar]

theorem BP_eq_Bpar (d r : ℕ) : BP d r = (Bpar d r : ℝ) := by unfold BP Bpar; push_cast; ring

/-- **`F ≤ 64 B` at the end of the run** (eq. (F-pot) with `J ≤ 4B`). -/
theorem Fk_le (Q : Prm n) (hQ : Q.Ok) (k : ℕ) (ω : Omega n) : Q.Fk k ω ≤ 64 * Q.B := by
  have hr4 := hQ.four_le_r
  have hd := hQ.one_le_d
  have hne := run_nonempty Q.pol k ω
  have hJ := Jm_le Q hQ k ω
  simp only [Prm.Jm, Jn, Prm.B, BP_eq_Bpar] at hJ
  have hF := F_bound (k := 2) (I := Q.I) (J0 := univ \ Q.I) le_rfl disjoint_sdiff_self_right
    (one_le_Bpar hd hr4) (one_le_Lpar hr4) hne.1 hne.2 hJ
  simp only [sParam_two] at hF
  unfold Prm.Fk Fn FpairS
  rw [covS_eq_C0mat Q.I (Bpar Q.d Q.r), covS_eq_C0mat Q.I (Bpar Q.d Q.r), sParam_two]
  show (matPot (LP Q.r) (C0mat 2 Q.I (univ \ Q.I) 256 (run Q.pol k ω).1) / LP Q.r
      + 2 * ‖vavg (run Q.pol k ω).1 (Avec Q.I)‖ ^ 2
      + 2 * ‖vavg (run Q.pol k ω).1 (Dvec 2 (univ \ Q.I) 256)‖ ^ 2)
    + (matPot (LP Q.r) (C0mat 2 Q.I (univ \ Q.I) 256 (run Q.pol k ω).2.1) / LP Q.r
      + 2 * ‖vavg (run Q.pol k ω).2.1 (Avec Q.I)‖ ^ 2
      + 2 * ‖vavg (run Q.pol k ω).2.1 (Dvec 2 (univ \ Q.I) 256)‖ ^ 2) ≤ 64 * BP Q.d Q.r
  rw [LP_eq_Lpar, BP_eq_Bpar]
  have := hF.2
  rw [add_div] at this
  linarith

/-- **eq. (stop-prob)**: `Pr(stop) ≤ 2^{-q}` (`info_budget` applied to the message-level
filtration, with `T N` messages). -/
theorem stop_prob_run (Q : Prm n) (hQ : Q.Ok) :
    Pr (unif2 n) (fun ω => 3 * Q.B ≤ Q.Jm (Q.T * Q.N) ω) ≤ 2⁻¹ ^ Q.q := by
  classical
  have hd := hQ.one_le_d
  have hr := hQ.one_le_r
  have hB : 0 < Q.B := by
    have := natCast_ge _ hd; have := natCast_ge _ hr; simp only [Prm.B, BP]; positivity
  have hq : 2 ≤ Q.q := by simp only [Prm.q, qP]; omega
  have := info_budget (unif2 n) Q.Fm (Q.T * Q.N) Q.q Q.d hq hB (Nat.cast_nonneg _) Q.Jm Q.Fk
    (fun t => meas_of_run Q.pol t Jn) (Jm_zero Q) (Jm_incr Q hQ) (Fk_nonneg Q hQ)
    (Fk_le Q hQ _) (fun k ω => Q.sched k ω) (sched_meas Q) (sched_count Q hQ)
    (fun t _ ω _ => hsched_step Q hQ t ω) (fun t _ ω hs => hclean_step Q hQ t ω hs)
    (exp_param _ _ hd hr) (budget_param _ _)
  exact this.2

end PartJ

section PartK

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction

variable {n : ℕ}

/-! ## Part 11. The simulated protocol, misreports and the refined output -/

theorem follow_append (p : Proto n) (τ : List Bool) (c : Bool) :
    follow p (τ ++ [c]) = follow (follow p τ) [c] := by
  induction τ generalizing p with
  | nil => rfl
  | cons a τ ih =>
    cases p with
    | leaf b =>
      cases τ <;> rfl
    | alice f l r => exact ih _
    | bob g l r => exact ih _

theorem depth_follow_one_le (q : Proto n) (c : Bool) : (follow q [c]).depth ≤ q.depth := by
  cases q with
  | leaf b => exact le_rfl
  | alice f l r =>
    show (if c then r else l).depth ≤ _
    simp only [Proto.depth]; split_ifs <;> omega
  | bob g l r =>
    show (if c then r else l).depth ≤ _
    simp only [Proto.depth]; split_ifs <;> omega

theorem depth_follow_one_lt (q : Proto n) (pa c : Bool) (h : isTurn pa q = true) :
    (follow q [c]).depth < q.depth := by
  cases q with
  | leaf b => simp [isTurn] at h
  | alice f l r =>
    show (if c then r else l).depth < _
    simp only [Proto.depth]; split_ifs <;> omega
  | bob g l r =>
    show (if c then r else l).depth < _
    simp only [Proto.depth]; split_ifs <;> omega

/-- A correctly reported scheduled bit keeps the protocol output. -/
theorem out_follow_turn (q : Proto n) (pa : Bool) (x y : Cube n) (h : isTurn pa q = true) :
    (follow q [((turnBit pa q (if pa then x else y)).getD false)]).out x y = q.out x y := by
  cases q with
  | leaf b => simp [isTurn] at h
  | alice f l r =>
    simp only [isTurn] at h
    subst h
    simp only [turnBit, ite_true, Option.getD_some]
    show (if f x then r else l).out x y = _
    simp only [Proto.out]; split_ifs <;> rfl
  | bob g l r =>
    simp only [isTurn, Bool.not_eq_true'] at h
    subst h
    simp only [turnBit, Bool.false_eq_true, ite_false, Option.getD_some]
    show (if g y then r else l).out x y = _
    simp only [Proto.out]; split_ifs <;> rfl

theorem codeBit_encode (Q : Prm n) (b : β0 Q) : codeBit Q (Encodable.encode b) = b.1.getD false := by
  simp [codeBit, Encodable.encodek]

/-- The bit list after a message. -/
theorem tau_succ (Q : Prm n) (k : ℕ) (ω : Omega n) :
    (Q.run (k + 1) ω).2.2 = (Q.pol k (Q.run k ω)).upd
      ((Q.pol k (Q.run k ω)).msg (coord (Q.pol k (Q.run k ω)).spk ω)) := by
  show ((Q.pol k (Q.run k ω)).apply (Q.run k ω) ω).2.2 = _
  unfold Move.apply coord
  cases (Q.pol k (Q.run k ω)).spk <;> rfl

/-- The current node of the simulated protocol. -/
def Prm.node (Q : Prm n) (k : ℕ) (ω : Omega n) : Proto n := follow Q.p (Q.run k ω).2.2

/-- Misreport at the node `st` for the input `z` of player `pa` (Step (1) merging). -/
def misNode (Q : Prm n) (pa : Bool) (st : Nd n) (z : Cube n) : Prop :=
  ∃ hz : z ∈ own pa st, mergeBin (unifOn (own pa st) ⟨z, hz⟩) (fun x => binP Q pa st x.1) Q.sδ
    (kstar _ ⟨z, hz⟩ (binP Q pa st)) ⟨z, hz⟩ ≠ binP Q pa st z

/-- A misreport at message `k`. -/
def Prm.misAt (Q : Prm n) (k : ℕ) (ω : Omega n) : Prop :=
  Q.sched k ω ∧ misNode Q (Q.ownerA k) (Q.run k ω) (coord (Q.ownerA k) ω)

/-- The misreport event: some scheduled message is misreported. -/
def Prm.mis (Q : Prm n) (ω : Omega n) : Prop := ∃ k < Q.T * Q.N, Q.misAt k ω

theorem node_step_le (Q : Prm n) (k : ℕ) (ω : Omega n) :
    (Q.node (k + 1) ω).depth ≤ (Q.node k ω).depth := by
  unfold Prm.node
  rw [tau_succ]
  rcases pol_disj Q k (Q.run k ω) with h | h | h <;> rw [h]
  · exact le_rfl
  · simp only [mergeMv]
    split_ifs
    · rw [follow_append]; exact depth_follow_one_le _ _
    · exact le_rfl
  · exact le_rfl

theorem node_mono (Q : Prm n) {k k' : ℕ} (h : k ≤ k') (ω : Omega n) :
    (Q.node k' ω).depth ≤ (Q.node k ω).depth := by
  induction k', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k' _ ih => exact (node_step_le Q k' ω).trans ih

theorem node_clean_step (Q : Prm n) {k : ℕ} {ω : Omega n} (h : k % Q.N ≠ 0) :
    Q.node (k + 1) ω = Q.node k ω := by
  unfold Prm.node
  rw [tau_succ]
  rcases pol_cases Q k (Q.run k ω) with h' | h' | h'
  · rw [h'.2]; rfl
  · exact absurd h'.1.2.2 h
  · rw [h'.2]; rfl

/-- **One active slot**: the node moves down iff it is the owner's turn. -/
theorem slot_node (Q : Prm n) {s : ℕ} (hs : Q.T - 2 * Q.d ≤ s ∧ s < Q.T) {ω : Omega n}
    (hgood : ¬ Q.stopped (Q.run (s * Q.N + Q.N) ω)) :
    (isTurn (decide (s % 2 = 0)) (Q.node (s * Q.N) ω) = true →
      (Q.node (s * Q.N + Q.N) ω).depth < (Q.node (s * Q.N) ω).depth) ∧
    (isTurn (decide (s % 2 = 0)) (Q.node (s * Q.N) ω) = false →
      Q.node (s * Q.N + Q.N) ω = Q.node (s * Q.N) ω) := by
  have hN1 : 1 ≤ Q.N := by simp [Prm.N]
  have hrest : ∀ j, 1 ≤ j → j ≤ Q.N → Q.node (s * Q.N + j) ω = Q.node (s * Q.N + 1) ω := by
    intro j hj1 hjN
    induction j, hj1 using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [show s * Q.N + (j + 1) = s * Q.N + j + 1 by ring, node_clean_step Q, ih (by omega)]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have hns : ¬ Q.stopped (Q.run (s * Q.N) ω) := fun h =>
    hgood (stopped_mono Q (by omega) h)
  have hact : Q.Active (s * Q.N) := by
    have := (active_slot Q s 0 (by omega)).2 hs; simpa using this
  have hmod : s * Q.N % Q.N = 0 := Nat.mul_mod_left _ _
  have hpol := pol_merge Q hns hact hmod
  have hown : Q.ownerA (s * Q.N) = decide (s % 2 = 0) := by
    have := ownerA_slot Q s 0 (by omega); simpa using this
  have h1 : Q.node (s * Q.N + 1) ω = if isTurn (decide (s % 2 = 0)) (Q.node (s * Q.N) ω) then
      follow (Q.node (s * Q.N) ω) [codeBit Q ((Q.pol (s * Q.N) (Q.run (s * Q.N) ω)).msg
        (coord (Q.pol (s * Q.N) (Q.run (s * Q.N) ω)).spk ω))]
      else Q.node (s * Q.N) ω := by
    unfold Prm.node
    rw [tau_succ]
    conv_lhs => rw [hpol]
    simp only [mergeMv, hown]
    split_ifs
    · rw [follow_append, hpol, hown]; rfl
    · rfl
  rw [hrest Q.N hN1 le_rfl, h1]
  constructor
  · intro ht
    rw [ite_eq_left ht]
    exact depth_follow_one_lt _ _ _ ht
  · intro ht
    rw [ite_eq_right (by rw [ht]; decide)]

end PartK

section PartL

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction

variable {n : ℕ}

theorem T_even (Q : Prm n) (hQ : Q.Ok) : Q.T % 2 = 0 := by
  have := hQ.two_le_ell
  simp only [Prm.T]
  obtain ⟨m, hm⟩ : ∃ m, Q.ell = m + 1 := ⟨Q.ell - 1, by omega⟩
  rw [hm, pow_succ]; omega

/-- Two consecutive active slots (Alice, then Bob) consume at least one original bit. -/
theorem pair_node (Q : Prm n) {s : ℕ} (hs0 : Q.T - 2 * Q.d ≤ s) (hs2 : s + 2 ≤ Q.T)
    (hev : s % 2 = 0) {ω : Omega n} (hgood : ¬ Q.stopped (Q.run ((s + 2) * Q.N) ω)) :
    (Q.node ((s + 2) * Q.N) ω).depth + 1 ≤ (Q.node (s * Q.N) ω).depth ∨
      (Q.node ((s + 2) * Q.N) ω).depth = 0 := by
  have e1 : (s + 1) * Q.N = s * Q.N + Q.N := by ring
  have e2 : (s + 2) * Q.N = (s + 1) * Q.N + Q.N := by ring
  have hg2 : ¬ Q.stopped (Q.run ((s + 1) * Q.N + Q.N) ω) := by rw [← e2]; exact hgood
  have hg1 : ¬ Q.stopped (Q.run (s * Q.N + Q.N) ω) := fun h =>
    hgood (stopped_mono Q (by rw [e2, e1]; omega) h)
  have hsl1 := slot_node Q ⟨hs0, by omega⟩ hg1
  have hsl2 := slot_node Q ⟨by omega, by omega⟩ hg2
  have hd1 : decide (s % 2 = 0) = true := by simp [hev]
  have hd2 : decide ((s + 1) % 2 = 0) = false := by simp; omega
  rw [hd1] at hsl1
  rw [hd2] at hsl2
  have hm1 := node_mono Q (show (s + 1) * Q.N ≤ (s + 2) * Q.N by rw [e2]; omega) ω
  rw [← e1] at hsl1
  rw [← e2] at hsl2
  cases hq : Q.node (s * Q.N) ω with
  | leaf b =>
    right
    have := node_mono Q (show s * Q.N ≤ (s + 2) * Q.N by rw [e2, e1]; omega) ω
    rw [hq] at this
    simp only [Proto.depth] at this
    omega
  | alice f l r =>
    left
    have := hsl1.1 (by rw [hq]; rfl)
    rw [hq] at this
    omega
  | bob g l r =>
    left
    have h1 := hsl1.2 (by rw [hq]; rfl)
    have h2 := hsl2.1 (by rw [h1, hq]; rfl)
    rw [h1, hq] at h2
    omega

/-- **After the `2d` active slots the simulated protocol is at a leaf.** -/
theorem node_leaf (Q : Prm n) (hQ : Q.Ok) {ω : Omega n} (hg : Q.good Q.T ω) :
    (Q.node (Q.T * Q.N) ω).depth = 0 := by
  have hT := T_even Q hQ
  have h2d := hQ.two_d_le_T
  have claim : ∀ j, j ≤ Q.d → (Q.node ((Q.T - 2 * Q.d + 2 * j) * Q.N) ω).depth ≤ Q.d - j := by
    intro j hj
    induction j with
    | zero =>
      have := node_mono Q (Nat.zero_le ((Q.T - 2 * Q.d + 2 * 0) * Q.N)) ω
      have h0 : Q.node 0 ω = Q.p := rfl
      rw [h0] at this
      have := hQ.depth_le
      omega
    | succ j ih =>
      have ih' := ih (by omega)
      have hs : Q.T - 2 * Q.d + 2 * (j + 1) = (Q.T - 2 * Q.d + 2 * j) + 2 := by ring
      rw [hs]
      have hgood : ¬ Q.stopped (Q.run ((Q.T - 2 * Q.d + 2 * j + 2) * Q.N) ω) := fun h =>
        hg (stopped_mono Q (Nat.mul_le_mul_right _ (by simp only [Prm.T] at h2d ⊢; omega)) h)
      rcases pair_node Q (by omega) (by simp only [Prm.T] at h2d ⊢; omega)
        (by simp only [Prm.T] at hT ⊢; omega) hgood with h | h
      · omega
      · omega
  have := claim Q.d le_rfl
  rw [show Q.T - 2 * Q.d + 2 * Q.d = Q.T by simp only [Prm.T] at h2d ⊢; omega] at this
  omega

theorem not_misNode {Q : Prm n} {pa : Bool} {st : Nd n} {z : Cube n} (hz : z ∈ own pa st)
    (h : ¬ misNode Q pa st z) :
    mergeBin (unifOn (own pa st) ⟨z, hz⟩) (fun x => binP Q pa st x.1) Q.sδ
      (kstar _ ⟨z, hz⟩ (binP Q pa st)) ⟨z, hz⟩ = binP Q pa st z := by
  by_contra hc
  exact h ⟨hz, hc⟩

/-- **The simulated protocol follows the true transcript unless a misreport occurs.** -/
theorem out_inv (Q : Prm n) (ω : Omega n) :
    ∀ k, (∀ k' < k, ¬ Q.misAt k' ω) → (Q.node k ω).out ω.1 ω.2 = Q.p.out ω.1 ω.2 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hm
    have ih' := ih (fun k' hk' => hm k' (by omega))
    rw [← ih']
    unfold Prm.node
    rw [tau_succ]
    rcases pol_cases Q k (Q.run k ω) with h | h | h
    · rw [h.2]; rfl
    · rw [h.2]
      have hsch : Q.sched k ω := ⟨h.1.2.2, h.1.2.1, h.1.1⟩
      have hnm : ¬ misNode Q (Q.ownerA k) (Q.run k ω) (coord (Q.ownerA k) ω) :=
        fun hc => hm k (by omega) ⟨hsch, hc⟩
      have hz := coord_mem_own Q (Q.ownerA k) k ω
      have heq := not_misNode hz hnm
      have hmsg := mergeBin_eq_of_not_mis (S := own (Q.ownerA k) (Q.run k ω)) ⟨_, hz⟩
        (binP Q (Q.ownerA k) (Q.run k ω)) Q.sδ (x := ⟨_, hz⟩) heq
      simp only [mergeMv]
      split_ifs with ht
      · rw [hmsg, codeBit_encode, follow_append]
        simp only [binP]
        have := out_follow_turn (follow Q.p (Q.run k ω).2.2) (Q.ownerA k) ω.1 ω.2 ht
        unfold coord at this ⊢
        exact this
      · rfl
    · rw [h.2]; rfl

/-- The output read at a leaf. -/
def leafVal : Proto n → ℝ
  | .leaf b => sgn b
  | _ => 1

theorem abs_leafVal_le (q : Proto n) : |leafVal q| ≤ 1 := by
  cases q with
  | leaf b => simp [leafVal, abs_sgn]
  | alice _ _ _ => simp [leafVal]
  | bob _ _ _ => simp [leafVal]

theorem leafVal_of_depth (q : Proto n) (h : q.depth = 0) (x y : Cube n) :
    leafVal q = sgn (q.out x y) := by
  cases q with
  | leaf b => rfl
  | alice _ _ _ => simp [Proto.depth] at h
  | bob _ _ _ => simp [Proto.depth] at h

open Classical in
/-- **The refined output** `C'`: the simulated leaf, or the fixed sign `+1` after a stop. -/
def Prm.Cref (Q : Prm n) (ω : Omega n) : ℝ :=
  if Q.good Q.T ω then leafVal (Q.node (Q.T * Q.N) ω) else 1

/-- The protocol output `C`. -/
def Prm.Cout (Q : Prm n) (ω : Omega n) : ℝ := Q.p.eval ω.1 ω.2

theorem Cref_le (Q : Prm n) (ω : Omega n) : |Q.Cref ω| ≤ 1 := by
  unfold Prm.Cref; split_ifs
  · exact abs_leafVal_le _
  · simp

theorem Cout_le (Q : Prm n) (ω : Omega n) : |Q.Cout ω| ≤ 1 := by
  unfold Prm.Cout; rw [Proto.abs_eval]

theorem Cref_meas (Q : Prm n) : Meas (Q.F.σ Q.T) Q.Cref := by
  intro ω ω' h
  have e : Q.run (Q.T * Q.N) ω = Q.run (Q.T * Q.N) ω' := enc_inj h
  unfold Prm.Cref Prm.good Prm.node
  rw [e]

/-- **`C' = C` unless a stop or a misreport occurs.** -/
theorem diff (Q : Prm n) (hQ : Q.Ok) (ω : Omega n) :
    Q.Cout ω ≠ Q.Cref ω → ¬ Q.good Q.T ω ∨ Q.mis ω := by
  intro hne
  by_contra hc
  push Not at hc
  obtain ⟨hg, hm⟩ := hc
  apply hne
  have hnm : ∀ k' < Q.T * Q.N, ¬ Q.misAt k' ω := fun k' hk' hk => hm ⟨k', hk', hk⟩
  have hout := out_inv Q ω (Q.T * Q.N) hnm
  unfold Prm.Cref Prm.Cout Proto.eval
  rw [ite_eq_left hg, leafVal_of_depth _ (node_leaf Q hQ hg) ω.1 ω.2, hout]

end PartL

section PartM

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction

variable {n : ℕ}

/-! ## Part 12. Misreport probability and the old-projection reports -/

theorem condE_coord (Q : Prm n) (k : ℕ) (pa : Bool) (g : Nd n → Cube n → ℝ) (ω : Omega n) :
    condE (unif2 n) (Q.Fm.σ k) (fun ω' => g (Q.run k ω') (coord pa ω')) ω
      = vavg (own pa (Q.run k ω)) (g (Q.run k ω)) := by
  rw [Assembly.condE_congr_atom (unif2 n) (g := fun ω' => g (Q.run k ω) (coord pa ω'))]
  · unfold own coord
    cases pa
    · exact mcondE_snd Q.pol k (g (Q.run k ω)) ω
    · exact mcondE_fst Q.pol k (g (Q.run k ω)) ω
  · intro ω' hω'
    rw [mem_atom, mfilt_eq_iff] at hω'
    have : Q.run k ω' = Q.run k ω := hω'
    rw [this]

theorem vavg_ind {S : Finset (Cube n)} (A : Cube n → Prop) [DecidablePred A] :
    vavg S (fun z => if A z then (1 : ℝ) else 0) = ((S.filter A).card : ℝ) / S.card := by
  unfold vavg
  rw [smul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]

open Classical in
/-- Per scheduled message: `Pr(misreport) ≤ R^8 √δ` (merging rule). -/
theorem Pr_misAt_le (Q : Prm n) (hQ : Q.Ok) (k : ℕ) :
    Pr (unif2 n) (fun ω => Q.misAt k ω) ≤ Rp Q.r ^ 8 * Q.sδ := by
  set pa := Q.ownerA k
  refine (Pr_mono (unif2 n) (B := fun ω => misNode Q pa (Q.run k ω) (coord pa ω))
    fun ω h => h.2).trans ?_
  rw [Pr_eq_E, ← E_condE (unif2 n) (Q.Fm.σ k)]
  refine E_le_const _ fun ω => ?_
  rw [condE_coord Q k pa (fun st z => if misNode Q pa st z then (1 : ℝ) else 0) ω, vavg_ind]
  set S := own pa (Q.run k ω)
  have h : S.Nonempty := own_nonempty Q k ω pa
  rw [← Pr_unifOn h]
  refine (Pr_mono _ (B := fun x : {x // x ∈ S} => mergeBin (unifOn S h)
    (fun x => binP Q pa (Q.run k ω) x.1) Q.sδ (kstar S h (binP Q pa (Q.run k ω))) x
      ≠ binP Q pa (Q.run k ω) x.1) fun x hx => ?_).trans ?_
  · obtain ⟨hz, hne⟩ := hx
    exact hne
  · exact mis_mergedMsg h _ Q.sδ (sδP_pos _).le (card_β0_le Q hQ) (merge_param _ hQ.one_le_r)

open Classical in
theorem active_count (Q : Prm n) (hQ : Q.Ok) :
    ((range (Q.T * Q.N)).filter (fun k => k % Q.N = 0 ∧ Q.Active k)).card ≤ 2 * Q.d := by
  have hsub : (range (Q.T * Q.N)).filter (fun k => k % Q.N = 0 ∧ Q.Active k)
      ⊆ (Ico (Q.T - 2 * Q.d) Q.T).image (fun s => s * Q.N) := by
    intro k hk
    rw [mem_filter] at hk
    obtain ⟨-, h0, ⟨h1, h2⟩⟩ := hk
    rw [mem_image]
    refine ⟨k / Q.N, mem_Ico.2 ⟨h1, h2⟩, ?_⟩
    have := Nat.div_add_mod k Q.N
    rw [h0, add_zero] at this
    linarith [Nat.mul_comm (k / Q.N) Q.N]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [Nat.card_Ico]
  have := hQ.two_d_le_T
  simp only [Prm.T]
  omega

open Classical in
/-- **Misreport probability** `Pr(mis) ≤ 2d R^8 √δ` (union bound over the `2d` scheduled
messages). -/
theorem mis_prob (Q : Prm n) (hQ : Q.Ok) :
    Pr (unif2 n) (fun ω => Q.mis ω) ≤ 2 * Q.d * (Rp Q.r ^ 8 * Q.sδ) := by
  set K := (range (Q.T * Q.N)).filter (fun k => k % Q.N = 0 ∧ Q.Active k)
  have hpt : ∀ ω, (if Q.mis ω then (1 : ℝ) else 0)
      ≤ ∑ k ∈ K, (if Q.misAt k ω then (1 : ℝ) else 0) := by
    intro ω
    split_ifs with hm
    · obtain ⟨k, hk, hmk⟩ := hm
      have hkK : k ∈ K := mem_filter.2 ⟨mem_range.2 hk, hmk.1.1, hmk.1.2.1⟩
      calc (1 : ℝ) = if Q.misAt k ω then 1 else 0 := by rw [ite_eq_left hmk]
        _ ≤ _ := single_le_sum (f := fun k => if Q.misAt k ω then (1 : ℝ) else 0)
            (fun _ _ => by positivity) hkK
    · exact sum_nonneg fun _ _ => by positivity
  rw [Pr_eq_E]
  refine (E_mono _ hpt).trans ?_
  rw [E_sum]
  calc ∑ k ∈ K, E (unif2 n) (fun ω => if Q.misAt k ω then (1 : ℝ) else 0)
      ≤ ∑ _k ∈ K, Rp Q.r ^ 8 * Q.sδ := sum_le_sum fun k _ => by
        rw [← Pr_eq_E]; exact Pr_misAt_le Q hQ k
    _ = K.card * (Rp Q.r ^ 8 * Q.sδ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * Q.d * (Rp Q.r ^ 8 * Q.sδ) := by
        have hc : (K.card : ℝ) ≤ 2 * Q.d := by exact_mod_cast active_count Q hQ
        have : 0 ≤ Rp Q.r ^ 8 * Q.sδ := by
          have := sδP_pos Q.r; unfold Rp; positivity
        nlinarith

end PartM

section PartN

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction

variable {n : ℕ}

theorem abs_vavg_le {α : Type*} {S : Finset α} (hS : S.Nonempty) {g : α → ℝ} {c : ℝ}
    (h : ∀ x ∈ S, |g x| ≤ c) : |vavg S g| ≤ c := by
  unfold vavg
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ hc]
  calc |∑ x ∈ S, g x| ≤ ∑ x ∈ S, |g x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S, c := sum_le_sum h
    _ = S.card * c := by rw [sum_const, nsmul_eq_mul]

theorem abs_Kfun_Q (Q : Prm n) (hQ : Q.Ok) (ω : Omega n) :
    |Kfun Q.I 2 (univ \ Q.I) 256 Q.η ω| ≤ (Q.Rn : ℝ) ^ 4 := by
  have := abs_Kfun_le_params (I := Q.I) (k := 2) (J0 := univ \ Q.I) (s := 256)
    disjoint_sdiff_self_right (η := Q.η)
    (fun S => by rcases hQ.sign_η S with h | h <;> simp [h]) (by norm_num) hQ.one_le_n hQ.n_lt
    (by norm_num) ω
  simpa [Prm.Rn, Prm.r] using this

/-- `|⟪A Dᵀ, J_η V⟫| ≤ R⁴` (the Step (1) value). -/
theorem abs_projOld_le (Q : Prm n) (hQ : Q.Ok) (pa : Bool) (st : Nd n) (hA : st.1.Nonempty)
    (hB : st.2.1.Nonempty) (z : Cube n) : |projOld Q pa st z| ≤ (Q.Rn : ℝ) ^ 4 := by
  unfold projOld
  cases pa
  · simp only [Bool.false_eq_true, ite_false]
    have e : frobInner (vavg st.1 Q.AD) (J Q.ηM (Q.AD z))
        = vavg st.1 (fun x => Kfun Q.I 2 (univ \ Q.I) 256 Q.η (x, z)) := by
      have := map_vavg ((frobJ Q.ηM).flip (Q.AD z)) st.1 Q.AD
      simp only [LinearMap.flip_apply] at this
      exact this
    rw [e]
    exact abs_vavg_le hA fun x _ => abs_Kfun_Q Q hQ (x, z)
  · simp only [ite_true]
    have e : frobInner (Q.AD z) (J Q.ηM (vavg st.2.1 Q.AD))
        = vavg st.2.1 (fun y => Kfun Q.I 2 (univ \ Q.I) 256 Q.η (z, y)) := by
      have := map_vavg (frobJ Q.ηM (Q.AD z)) st.2.1 Q.AD
      exact this
    rw [e]
    exact abs_vavg_le hB fun y _ => abs_Kfun_Q Q hQ (z, y)

open Classical in
/-- The representative of the reported Step (1) bin of `z`. -/
def phatG (Q : Prm n) (pa : Bool) (st : Nd n) (z : Cube n) : ℝ :=
  if hz : z ∈ own pa st then
    rep0 Q.Rn (mergeBin (unifOn (own pa st) ⟨z, hz⟩) (fun x => binP Q pa st x.1) Q.sδ
      (kstar _ ⟨z, hz⟩ (binP Q pa st)) ⟨z, hz⟩).2
  else 0

open Classical in
/-- `p̂`: the representative of the bin reported at the scheduled message `k` (zero if no
message was sent). -/
def Prm.phat (Q : Prm n) (k : ℕ) (ω : Omega n) : ℝ :=
  if Q.sched k ω then phatG Q (Q.ownerA k) (Q.run k ω) (coord (Q.ownerA k) ω) else 0

theorem phatG_congr (Q : Prm n) (pa : Bool) (st : Nd n) {z z' : Cube n} (hz : z ∈ own pa st)
    (hz' : z' ∈ own pa st)
    (hm : mergedMsg (own pa st) (binP Q pa st) Q.sδ z' = mergedMsg (own pa st) (binP Q pa st) Q.sδ z) :
    phatG Q pa st z' = phatG Q pa st z := by
  have e := (mergedMsg_eq_iff (S := own pa st) ⟨z, hz⟩ (binP Q pa st) Q.sδ ⟨z, hz⟩ ⟨z', hz'⟩).1 hm
  unfold phatG
  rw [dite_eq_left hz, dite_eq_left hz']
  exact congrArg (fun b : β0 Q => rep0 Q.Rn b.2) e

/-- `p̂` is known after the message (`F_{k+1}`-measurable). -/
theorem phat_meas (Q : Prm n) (k : ℕ) : Meas (Q.Fm.σ (k + 1)) (Q.phat k) := by
  intro ω ω' h
  have e1 : Q.run (k + 1) ω = Q.run (k + 1) ω' := enc_inj h
  have e0 : Q.run k ω = Q.run k ω' := enc_inj (Q.Fm.refines k ω ω' h)
  unfold Prm.phat Prm.sched
  rw [← e0]
  by_cases hs : k % Q.N = 0 ∧ Q.Active k ∧ ¬ Q.stopped (Q.run k ω)
  · rw [ite_eq_left hs, ite_eq_left hs]
    have hpol := pol_merge Q hs.2.2 hs.2.1 hs.1
    have hown : ∀ ω'', own (Q.ownerA k) (Q.run (k + 1) ω'') =
        (own (Q.ownerA k) (Q.run k ω'')).filter (fun z => (Q.pol k (Q.run k ω'')).msg z
          = (Q.pol k (Q.run k ω'')).msg (coord (Q.ownerA k) ω'')) := by
      intro ω''
      have := apply_own (Q.pol k (Q.run k ω'')) (Q.run k ω'') ω''
      rw [pol_spk] at this
      exact this
    have hmem : coord (Q.ownerA k) ω' ∈ own (Q.ownerA k) (Q.run (k + 1) ω) := by
      rw [e1]; exact coord_mem_own Q _ _ ω'
    rw [hown ω, hpol] at hmem
    rw [mem_filter] at hmem
    symm
    exact phatG_congr Q _ _ (coord_mem_own Q _ k ω) hmem.1 hmem.2
  · rw [ite_eq_right hs, ite_eq_right hs]

theorem run_root_of_inactive (Q : Prm n) {s : ℕ} (hs : s ≤ Q.T - 2 * Q.d) (ω : Omega n) :
    Q.run (s * Q.N) ω = root := by
  have : ∀ k, k ≤ s * Q.N → Q.run k ω = root := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hN : 0 < Q.N := by simp [Prm.N]
      have hlt : k / Q.N < s := by
        rw [Nat.div_lt_iff_lt_mul hN]; omega
      rw [run_succ_of_not_active Q (fun h => by unfold Prm.Active at h; omega), ih (by omega)]
  exact this _ le_rfl

theorem projOld_root (Q : Prm n) (pa : Bool) (z : Cube n) : projOld Q pa root z = 0 := by
  have h0 : vavg (univ : Finset (Cube n)) Q.AD = 0 := vavg_univ_ADmat disjoint_sdiff_self_right
  unfold projOld root
  cases pa
  · simp only [Bool.false_eq_true, ite_false, h0, Assembly.frobInner_zero_left]
  · simp only [ite_true, h0, Assembly.J_zero, frobInner]
    simp

open Classical in
/-- **The old-projection report** (proof of Theorem 1): at slot `s + 1`, with the indicator of
no stop through endpoint `s + 3`, `E[I (P_old - p̂)²] ≤ R⁻² + 4R⁸ ε ≤ 2R⁻²`. -/
theorem report (Q : Prm n) (hQ : Q.Ok) (s : ℕ) (hs : s + 3 ≤ Q.T) :
    E (unif2 n) (fun ω => (if ¬ Q.stopped (Q.run ((s + 2) * Q.N) ω) then (1 : ℝ) else 0)
      * (projOld Q (decide (s % 2 = 0)) (Q.run (s * Q.N) ω) (coord (decide (s % 2 = 0)) ω)
        - Q.phat (s * Q.N) ω) ^ 2) ≤ 2 / Rp Q.r ^ 2 := by
  set pa := decide (s % 2 = 0)
  set k := s * Q.N
  have hown : Q.ownerA k = pa := by have := ownerA_slot Q s 0 (by simp [Prm.N]); simpa using this
  have hR1 : (1 : ℝ) ≤ Q.Rn := by exact_mod_cast hQ.one_le_Rn
  have hRp := Q.Rp_eq
  have hpt : ∀ ω, (if ¬ Q.stopped (Q.run ((s + 2) * Q.N) ω) then (1 : ℝ) else 0)
      * (projOld Q pa (Q.run k ω) (coord pa ω) - Q.phat k ω) ^ 2
      ≤ 1 / Rp Q.r ^ 2 + 4 * Rp Q.r ^ 8 * (if Q.misAt k ω then (1 : ℝ) else 0) := by
    intro ω
    have hrhs : 0 ≤ 1 / Rp Q.r ^ 2 + 4 * Rp Q.r ^ 8 * (if Q.misAt k ω then (1 : ℝ) else 0) := by
      rw [hRp]; split_ifs <;> positivity
    by_cases hst : Q.stopped (Q.run ((s + 2) * Q.N) ω)
    · rw [ite_eq_right (not_not.2 hst), zero_mul]; exact hrhs
    rw [ite_eq_left hst, one_mul]
    by_cases hact : Q.T - 2 * Q.d ≤ s
    · have hns : ¬ Q.stopped (Q.run k ω) := fun h =>
        hst (stopped_mono Q (Nat.mul_le_mul_right _ (by omega)) h)
      have hA : Q.Active k := by
        have := (active_slot Q s 0 (by simp [Prm.N])).2 ⟨hact, by omega⟩; simpa using this
      have hsch : Q.sched k ω := ⟨Nat.mul_mod_left _ _, hA, hns⟩
      have hz := coord_mem_own Q pa k ω
      have hph : Q.phat k ω = phatG Q pa (Q.run k ω) (coord pa ω) := by
        unfold Prm.phat; rw [ite_eq_left hsch, hown]
      rw [hph]
      have hne := run_nonempty Q.pol k ω
      have hP := abs_projOld_le Q hQ pa (Q.run k ω) hne.1 hne.2 (coord pa ω)
      by_cases hm : misNode Q pa (Q.run k ω) (coord pa ω)
      · have hmis : Q.misAt k ω := ⟨hsch, by rw [hown]; exact hm⟩
        rw [ite_eq_left hmis, mul_one]
        have hr : |phatG Q pa (Q.run k ω) (coord pa ω)| ≤ (Q.Rn : ℝ) ^ 4 := by
          unfold phatG; rw [dite_eq_left hz]; exact abs_rep0_le _ _
        have h2 : (projOld Q pa (Q.run k ω) (coord pa ω) - phatG Q pa (Q.run k ω) (coord pa ω)) ^ 2
            ≤ 4 * Rp Q.r ^ 8 := by
          rw [hRp, ← sq_abs]
          have := abs_sub (projOld Q pa (Q.run k ω) (coord pa ω)) (phatG Q pa (Q.run k ω) (coord pa ω))
          have h3 : |projOld Q pa (Q.run k ω) (coord pa ω) - phatG Q pa (Q.run k ω) (coord pa ω)|
              ≤ 2 * (Q.Rn : ℝ) ^ 4 := by linarith
          calc _ ≤ (2 * (Q.Rn : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
            _ = 4 * (Q.Rn : ℝ) ^ 8 := by ring
        have : 0 ≤ 1 / Rp Q.r ^ 2 := by rw [hRp]; positivity
        linarith
      · have heq := not_misNode hz hm
        have hval : phatG Q pa (Q.run k ω) (coord pa ω)
            = rep0 Q.Rn (idx0 Q.Rn (projOld Q pa (Q.run k ω) (coord pa ω))) := by
          unfold phatG; rw [dite_eq_left hz, heq]; rfl
        rw [hval]
        have h1 := rep0_idx0 hQ.one_le_Rn hP
        have h2 : (projOld Q pa (Q.run k ω) (coord pa ω)
            - rep0 Q.Rn (idx0 Q.Rn (projOld Q pa (Q.run k ω) (coord pa ω)))) ^ 2 ≤ 1 / Rp Q.r ^ 2 := by
          rw [hRp, ← sq_abs, one_div, ← inv_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (by rw [← one_div]; exact h1) 2
        have : 0 ≤ 4 * Rp Q.r ^ 8 * (if Q.misAt k ω then (1 : ℝ) else 0) := by
          rw [hRp]; split_ifs <;> positivity
        linarith
    · have hroot := run_root_of_inactive Q (s := s) (by omega) ω
      have hsch : ¬ Q.sched k ω := fun h => hact (by
        have := (active_slot Q s 0 (by simp [Prm.N])).1 (by simpa using h.2.1); exact this.1)
      have hph : Q.phat k ω = 0 := by unfold Prm.phat; rw [ite_eq_right hsch]
      rw [hph, hroot, projOld_root, sub_zero, zero_pow two_ne_zero]
      exact hrhs
  refine (E_mono _ hpt).trans ?_
  rw [E_add, E_const, E_mul_left, ← Pr_eq_E]
  have hm := Pr_misAt_le Q hQ k
  have htiny := tiny_two _ hQ.one_le_r
  rw [hRp] at hm htiny ⊢
  have hs0 := sδP_pos Q.r
  have hR0 : (0 : ℝ) < Q.Rn := by linarith
  have key : 4 * (Q.Rn : ℝ) ^ 8 * ((Q.Rn : ℝ) ^ 8 * Q.sδ) ≤ 1 / (Q.Rn : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : (4 : ℝ) * (Q.Rn : ℝ) ^ 18 ≤ 2 ^ 12 * (Q.Rn : ℝ) ^ 20 := by
      have : (Q.Rn : ℝ) ^ 18 ≤ (Q.Rn : ℝ) ^ 20 := pow_le_pow_right₀ hR1 (by norm_num)
      nlinarith [pow_pos hR0 18]
    calc 4 * (Q.Rn : ℝ) ^ 8 * ((Q.Rn : ℝ) ^ 8 * Q.sδ) * (Q.Rn : ℝ) ^ 2
        = 4 * (Q.Rn : ℝ) ^ 18 * Q.sδ := by ring
      _ ≤ 2 ^ 12 * (Q.Rn : ℝ) ^ 20 * Q.sδ := mul_le_mul_of_nonneg_right h2 hs0.le
      _ ≤ 1 := htiny
  have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 4 * (Q.Rn : ℝ) ^ 8)
  have e : 2 / (Q.Rn : ℝ) ^ 2 = 1 / (Q.Rn : ℝ) ^ 2 + 1 / (Q.Rn : ℝ) ^ 2 := by ring
  rw [e]
  linarith

end PartN

section PartO

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction XorFG.Assembly

variable {n : ℕ}

/-! ## Part 13. Slot-level processes and eq. (F-drift) over a slot -/

section Bridge

variable (Q : Prm n)

/-- `A(x), D(x), A(y), D(y)`. -/
abbrev XA (ω : Omega n) : EuclideanSpace ℝ (Fin n) := Av Q.I ω.1
abbrev XD (ω : Omega n) : EuclideanSpace ℝ (Kd n Q.I) := Dv Q.I ω.1
abbrev YA (ω : Omega n) : EuclideanSpace ℝ (Fin n) := Av Q.I ω.2
abbrev YD (ω : Omega n) : EuclideanSpace ℝ (Kd n Q.I) := Dv Q.I ω.2

theorem mean_XA (t : ℕ) (ω : Omega n) :
    mean (unif2 n) Q.F (XA Q) t ω = vavg (Q.run (t * Q.N) ω).1 (Av Q.I) :=
  mcondE_fst Q.pol (t * Q.N) (Av Q.I) ω
theorem mean_XD (t : ℕ) (ω : Omega n) :
    mean (unif2 n) Q.F (XD Q) t ω = vavg (Q.run (t * Q.N) ω).1 (Dv Q.I) :=
  mcondE_fst Q.pol (t * Q.N) (Dv Q.I) ω
theorem mean_YA (t : ℕ) (ω : Omega n) :
    mean (unif2 n) Q.F (YA Q) t ω = vavg (Q.run (t * Q.N) ω).2.1 (Av Q.I) :=
  mcondE_snd Q.pol (t * Q.N) (Av Q.I) ω
theorem mean_YD (t : ℕ) (ω : Omega n) :
    mean (unif2 n) Q.F (YD Q) t ω = vavg (Q.run (t * Q.N) ω).2.1 (Dv Q.I) :=
  mcondE_snd Q.pol (t * Q.N) (Dv Q.I) ω

/-- The raw matrix of a side, `E_S[A Dᵀ]`. -/
def rawS (S : Finset (Cube n)) : Matrix (Fin n) (Kd n Q.I) ℝ :=
  vavg S (fun x => vecMulVec ⇑(Av Q.I x) ⇑(Dv Q.I x))

theorem raw_X (t : ℕ) (ω : Omega n) :
    raw (unif2 n) Q.F (XA Q) (XD Q) t ω = rawS Q (Q.run (t * Q.N) ω).1 :=
  mcondE_fst Q.pol (t * Q.N) (fun x => vecMulVec ⇑(Av Q.I x) ⇑(Dv Q.I x)) ω
theorem raw_Y (t : ℕ) (ω : Omega n) :
    raw (unif2 n) Q.F (YA Q) (YD Q) t ω = rawS Q (Q.run (t * Q.N) ω).2.1 :=
  mcondE_snd Q.pol (t * Q.N) (fun x => vecMulVec ⇑(Av Q.I x) ⇑(Dv Q.I x)) ω

theorem covS_eq_raw {S : Finset (Cube n)} (h : S.Nonempty) :
    covS Q.I S = rawS Q S - vecMulVec ⇑(vavg S (Av Q.I)) ⇑(vavg S (Dv Q.I)) := by
  ext i j
  simp only [covS, rawS, Matrix.of_apply, Matrix.sub_apply, vecMulVec_apply, vavg_mat_apply',
    vavg_apply]
  unfold vavg
  simp only [smul_eq_mul]
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  have e : ∑ x ∈ S, ((Av Q.I x).ofLp i - (S.card : ℝ)⁻¹ * ∑ x ∈ S, (Av Q.I x).ofLp i)
      * ((Dv Q.I x).ofLp j - (S.card : ℝ)⁻¹ * ∑ x ∈ S, (Dv Q.I x).ofLp j)
      = ∑ x ∈ S, (Av Q.I x).ofLp i * (Dv Q.I x).ofLp j
        - (S.card : ℝ)⁻¹ * (∑ x ∈ S, (Av Q.I x).ofLp i) * (∑ x ∈ S, (Dv Q.I x).ofLp j) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul]
    field_simp
    ring
  rw [e]
  field_simp

theorem cov_X (t : ℕ) (ω : Omega n) :
    cov (unif2 n) Q.F (XA Q) (XD Q) t ω = covS Q.I (Q.run (t * Q.N) ω).1 := by
  unfold cov
  rw [raw_X, mean_XA, mean_XD, covS_eq_raw Q (run_nonempty Q.pol _ ω).1]

theorem cov_Y (t : ℕ) (ω : Omega n) :
    cov (unif2 n) Q.F (YA Q) (YD Q) t ω = covS Q.I (Q.run (t * Q.N) ω).2.1 := by
  unfold cov
  rw [raw_Y, mean_YA, mean_YD, covS_eq_raw Q (run_nonempty Q.pol _ ω).2]

theorem Fpot_eq (t : ℕ) (ω : Omega n) :
    Fpot (unif2 n) Q.F Q.L (XA Q) (YA Q) (XD Q) (YD Q) t ω = Fn Q (Q.run (t * Q.N) ω) := by
  unfold Fpot Fn FpairS
  rw [cov_X, cov_Y, mean_XA, mean_XD, mean_YA, mean_YD, add_div]
  ring

/-- One side's part of the right side of eq. (F-drift). -/
def sideTerm (S S' : Finset (Cube n)) : ℝ :=
  ‖vavg S' (Av Q.I) - vavg S (Av Q.I)‖ ^ 2 + ‖vavg S' (Dv Q.I) - vavg S (Dv Q.I)‖ ^ 2
    + breg Q.L (covS Q.I S) (covS Q.I S') / Q.L

theorem sideTerm_self (S : Finset (Cube n)) : sideTerm Q S S = 0 := by
  simp [sideTerm, breg, frobInner]

theorem driftRHS_eq (t : ℕ) (ht : 1 ≤ t) (ω : Omega n) :
    driftRHS (unif2 n) Q.F Q.L (XA Q) (YA Q) (XD Q) (YD Q) t ω
      = sideTerm Q (Q.run ((t - 1) * Q.N) ω).1 (Q.run (t * Q.N) ω).1
        + sideTerm Q (Q.run ((t - 1) * Q.N) ω).2.1 (Q.run (t * Q.N) ω).2.1 := by
  unfold driftRHS sideTerm
  rw [mean_XA, mean_XA, mean_XD, mean_XD, mean_YA, mean_YA, mean_YD, mean_YD, cov_X, cov_X,
    cov_Y, cov_Y, add_div]
  ring

end Bridge

theorem toLp_sub_ofLp {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    (WithLp.toLp 2 (u.ofLp - v.ofLp) : EuclideanSpace ℝ ι) = u - v := by
  rw [← WithLp.ofLp_sub (p := 2), WithLp.toLp_ofLp]

theorem breg_eq_bregman {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (L : ℝ)
    (C C' : Matrix ι κ ℝ) :
    breg L C C' = bregman (opBall ι κ L) (toFrob C) (toFrob C') (toFrob (maximizer L C)) := by
  unfold breg bregman matPot
  rw [← toFrob_sub, inner_toFrob]

/-- **eq. (F-drift) on the node**: for any split of the side `S`,
`E[‖m‖² + ‖w‖² + 𝒟/L] ≤ E[ΔF]` (`Cleanup.drift_ineq` with the maximizer of `Φ(C₀)`). -/
theorem node_drift (Q : Prm n) (hQ : Q.Ok) {S : Finset (Cube n)} (h : S.Nonempty) (m : Cube n → ℕ) :
    E (unifOn S h) (fun x => sideTerm Q S (S.filter (fun x' => m x' = m x.1)))
      ≤ E (unifOn S h) (fun x => FpairS Q.I Q.L (S.filter (fun x' => m x' = m x.1))
          - FpairS Q.I Q.L S) := by
  have hL0 : 0 < Q.L := by
    have := MP_ge_one _ hQ.one_le_r; simp only [Prm.L, LP]; linarith
  have hG : IsPotMaximizer (opBall (Fin n) (Kd n Q.I) Q.L)
      (toFrob (covE (unifOn S h) (fun x => coordA (bc Q.I) (Xc Q.I x.1))
        (fun x => coordD (bc Q.I) (Xc Q.I x.1)))) (toFrob (maximizer Q.L (covS Q.I S))) := by
    rw [covE_node h]; exact (maximizer_spec hL0.le _).2
  have key := drift_ineq (unifOn S h) (fun x => m x.1) (fun x => coordA (bc Q.I) (Xc Q.I x.1))
    (fun x => coordD (bc Q.I) (Xc Q.I x.1)) hL0 _ hG
  have e1 : (fun x : {x // x ∈ S} => sideTerm Q S (S.filter (fun x' => m x' = m x.1)))
      = fun x => ‖(WithLp.toLp 2 (condV (unifOn S h) (fun x => m x.1)
            (fun x => coordA (bc Q.I) (Xc Q.I x.1)) x
          - meanV (unifOn S h) (fun x => coordA (bc Q.I) (Xc Q.I x.1))) : EuclideanSpace ℝ (Fin n))‖ ^ 2
        + ‖(WithLp.toLp 2 (condV (unifOn S h) (fun x => m x.1)
            (fun x => coordD (bc Q.I) (Xc Q.I x.1)) x
          - meanV (unifOn S h) (fun x => coordD (bc Q.I) (Xc Q.I x.1))) : EuclideanSpace ℝ (Kd n Q.I))‖ ^ 2
        + bregman (opBall (Fin n) (Kd n Q.I) Q.L)
            (toFrob (covE (unifOn S h) (fun x => coordA (bc Q.I) (Xc Q.I x.1))
              (fun x => coordD (bc Q.I) (Xc Q.I x.1))))
            (toFrob (covC (unifOn S h) (fun x => m x.1) (fun x => coordA (bc Q.I) (Xc Q.I x.1))
              (fun x => coordD (bc Q.I) (Xc Q.I x.1)) x))
            (toFrob (maximizer Q.L (covS Q.I S))) / Q.L := by
    funext x
    rw [condV_node_A h m x, condV_node_D h m x, meanV_node_A h, meanV_node_D h, covE_node h,
      covC_node h m x]
    unfold sideTerm
    rw [toLp_sub_ofLp, toLp_sub_ofLp, breg_eq_bregman]
  have e2 : (fun x : {x // x ∈ S} => FpairS Q.I Q.L (S.filter (fun x' => m x' = m x.1))
      - FpairS Q.I Q.L S) = dF (unifOn S h) Q.L (fun x => m x.1)
        (fun x => coordA (bc Q.I) (Xc Q.I x.1)) (fun x => coordD (bc Q.I) (Xc Q.I x.1)) := by
    funext x; rw [dF_node h Q.L m x]
  rw [e1, e2]
  exact key

end PartO

section PartP

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction XorFG.Assembly

variable {n : ℕ}

/-! ## Part 14. A whole slot seen from the owner's side -/

theorem other_const' (Q : Prm n) (s : ℕ) (ω : Omega n) :
    own (!decide (s % 2 = 0)) (Q.run (s * Q.N + Q.N) ω)
      = own (!decide (s % 2 = 0)) (Q.run (s * Q.N) ω) := other_const Q s Q.N le_rfl ω

/-- Within slot `s + 1` the node of `ω'` (in the atom of `ω` at the slot start) depends only on
the owner's coordinate of `ω'`. -/
theorem slot_pair (Q : Prm n) (s : ℕ) {ω ω' : Omega n} (h : Q.run (s * Q.N) ω' = Q.run (s * Q.N) ω) :
    Q.run (s * Q.N + Q.N) (pair (decide (s % 2 = 0)) (coord (decide (s % 2 = 0)) ω') ω)
      = Q.run (s * Q.N + Q.N) ω' := by
  have ho := other_const' Q s ω'
  have hm' := mem_run Q.pol (s * Q.N + Q.N) ω'
  have hm := mem_run Q.pol (s * Q.N) ω
  cases hpa : decide (s % 2 = 0)
  · rw [hpa] at ho
    simp only [own, Bool.not_false, ite_true] at ho
    apply run_eq_of_mem Q.pol
    · simp only [pair, coord, Bool.false_eq_true, ite_false]
      show ω.1 ∈ (run Q.pol (s * Q.N + Q.N) ω').1
      rw [ho, h]; exact hm.1
    · simp only [pair, coord, Bool.false_eq_true, ite_false]; exact hm'.2
  · rw [hpa] at ho
    simp only [own, Bool.not_true, Bool.false_eq_true, ite_false] at ho
    apply run_eq_of_mem Q.pol
    · simp only [pair, coord, ite_true]; exact hm'.1
    · simp only [pair, coord, ite_true]
      show ω.2 ∈ (run Q.pol (s * Q.N + Q.N) ω').2.1
      rw [ho, h]; exact hm.2

theorem run_pair_start (Q : Prm n) (s : ℕ) (ω : Omega n) {z : Cube n}
    (hz : z ∈ own (decide (s % 2 = 0)) (Q.run (s * Q.N) ω)) :
    Q.run (s * Q.N) (pair (decide (s % 2 = 0)) z ω) = Q.run (s * Q.N) ω := by
  have hm := mem_run Q.pol (s * Q.N) ω
  apply run_eq_of_mem Q.pol
  · cases hpa : decide (s % 2 = 0) <;> rw [hpa] at hz
    · exact hm.1
    · exact hz
  · cases hpa : decide (s % 2 = 0) <;> rw [hpa] at hz
    · exact hz
    · exact hm.2

/-- **Conditioning over a whole slot**: the average over the owner's side. -/
theorem condE_slot (Q : Prm n) (s : ℕ) (G : Nd n → Nd n → ℝ) (ω : Omega n) :
    condE (unif2 n) (Q.F.σ s) (fun ω' => G (Q.run (s * Q.N) ω') (Q.run (s * Q.N + Q.N) ω')) ω
      = vavg (own (decide (s % 2 = 0)) (Q.run (s * Q.N) ω))
          (fun z => G (Q.run (s * Q.N) ω)
            (Q.run (s * Q.N + Q.N) (pair (decide (s % 2 = 0)) z ω))) := by
  set pa := decide (s % 2 = 0)
  rw [Assembly.condE_congr_atom (unif2 n) (g := fun ω' => G (Q.run (s * Q.N) ω)
    (Q.run (s * Q.N + Q.N) (pair pa (coord pa ω') ω)))]
  · show condE (unif2 n) (Q.Fm.σ (s * Q.N)) _ ω = _
    unfold own coord
    cases pa
    · exact mcondE_snd Q.pol (s * Q.N) (fun z => G (Q.run (s * Q.N) ω)
        (Q.run (s * Q.N + Q.N) (pair false z ω))) ω
    · exact mcondE_fst Q.pol (s * Q.N) (fun z => G (Q.run (s * Q.N) ω)
        (Q.run (s * Q.N + Q.N) (pair true z ω))) ω
  · intro ω' hω'
    rw [mem_atom] at hω'
    have e : Q.run (s * Q.N) ω' = Q.run (s * Q.N) ω := enc_inj hω'
    rw [e, slot_pair Q s e]

/-- The children of the slot, as a split of the owner's side. -/
theorem slot_child (Q : Prm n) (s : ℕ) (ω : Omega n) {z : Cube n}
    (hz : z ∈ own (decide (s % 2 = 0)) (Q.run (s * Q.N) ω)) :
    own (decide (s % 2 = 0)) (Q.run (s * Q.N + Q.N) (pair (decide (s % 2 = 0)) z ω))
      = (own (decide (s % 2 = 0)) (Q.run (s * Q.N) ω)).filter (fun z' =>
          enc (Q.run (s * Q.N + Q.N) (pair (decide (s % 2 = 0)) z' ω))
            = enc (Q.run (s * Q.N + Q.N) (pair (decide (s % 2 = 0)) z ω))) := by
  have hsub := run_sub_of_le Q.pol (show s * Q.N ≤ s * Q.N + Q.N by omega)
    (pair (decide (s % 2 = 0)) z ω)
  have hst := run_pair_start Q s ω hz
  have hm := mem_run Q.pol (s * Q.N + Q.N) (pair (decide (s % 2 = 0)) z ω)
  have hm2 : ∀ z', coord (decide (s % 2 = 0)) (pair (decide (s % 2 = 0)) z' ω) = z' :=
    fun z' => coord_pair _ _ _
  have hm3 : ∀ z', coord (decide (s % 2 = 0)) (pair (decide (s % 2 = 0)) z' ω)
      ∈ own (decide (s % 2 = 0)) (Q.run (s * Q.N + Q.N) (pair (decide (s % 2 = 0)) z' ω)) :=
    fun z' => coord_mem_own Q _ _ _
  generalize decide (s % 2 = 0) = pa at *
  ext z'
  rw [mem_filter]
  constructor
  · intro hz'
    have hz'S : z' ∈ own pa (Q.run (s * Q.N) ω) := by
      rw [← hst]
      cases pa
      · exact hsub.2 hz'
      · exact hsub.1 hz'
    refine ⟨hz'S, ?_⟩
    congr 1
    apply run_eq_of_mem Q.pol
    · cases pa
      · exact hm.1
      · exact hz'
    · cases pa
      · exact hz'
      · exact hm.2
  · rintro ⟨-, he⟩
    have e := enc_inj he
    have := hm3 z'
    rw [hm2, e] at this
    exact this

/-- **eq. (F-drift) over a slot** (the field `drift` of `RefinedRun`, at `t = s + 1`). -/
theorem drift_slot (Q : Prm n) (hQ : Q.Ok) (s : ℕ) (ω : Omega n) :
    condE (unif2 n) (Q.F.σ s) (driftRHS (unif2 n) Q.F Q.L (XA Q) (YA Q) (XD Q) (YD Q) (s + 1)) ω
      ≤ condE (unif2 n) (Q.F.σ s) (fun ω => Fpot (unif2 n) Q.F Q.L (XA Q) (YA Q) (XD Q) (YD Q) (s + 1) ω
          - Fpot (unif2 n) Q.F Q.L (XA Q) (YA Q) (XD Q) (YD Q) s ω) ω := by
  set pa := decide (s % 2 = 0)
  have e1 : (s + 1) * Q.N = s * Q.N + Q.N := by ring
  have hL : driftRHS (unif2 n) Q.F Q.L (XA Q) (YA Q) (XD Q) (YD Q) (s + 1)
      = fun ω' => (fun st st' => sideTerm Q (own pa st) (own pa st')
          + sideTerm Q (own (!pa) st) (own (!pa) st')) (Q.run (s * Q.N) ω') (Q.run (s * Q.N + Q.N) ω') := by
    funext ω'
    rw [driftRHS_eq Q (s + 1) (by omega), Nat.add_sub_cancel, e1]
    cases pa <;> simp [own, add_comm]
  have hR : (fun ω => Fpot (unif2 n) Q.F Q.L (XA Q) (YA Q) (XD Q) (YD Q) (s + 1) ω
          - Fpot (unif2 n) Q.F Q.L (XA Q) (YA Q) (XD Q) (YD Q) s ω)
      = fun ω' => (fun st st' => (FpairS Q.I Q.L (own pa st') + FpairS Q.I Q.L (own (!pa) st'))
          - (FpairS Q.I Q.L (own pa st) + FpairS Q.I Q.L (own (!pa) st)))
          (Q.run (s * Q.N) ω') (Q.run (s * Q.N + Q.N) ω') := by
    funext ω'
    rw [Fpot_eq, Fpot_eq, e1, Fn_own Q pa, Fn_own Q pa]
  rw [hL, hR]
  rw [condE_slot Q s (fun st st' => sideTerm Q (own pa st) (own pa st')
          + sideTerm Q (own (!pa) st) (own (!pa) st')) ω,
    condE_slot Q s (fun st st' => (FpairS Q.I Q.L (own pa st') + FpairS Q.I Q.L (own (!pa) st'))
          - (FpairS Q.I Q.L (own pa st) + FpairS Q.I Q.L (own (!pa) st))) ω]
  set S := own pa (Q.run (s * Q.N) ω)
  have h : S.Nonempty := own_nonempty Q _ ω pa
  set m : Cube n → ℕ := fun z => enc (Q.run (s * Q.N + Q.N) (pair pa z ω))
  have hoth : ∀ z ∈ S, own (!pa) (Q.run (s * Q.N + Q.N) (pair pa z ω)) = own (!pa) (Q.run (s * Q.N) ω) := by
    intro z hz
    rw [other_const' Q s, run_pair_start Q s ω hz]
  have hch : ∀ z ∈ S, own pa (Q.run (s * Q.N + Q.N) (pair pa z ω)) = S.filter (fun z' => m z' = m z) :=
    fun z hz => slot_child Q s ω hz
  have eL : vavg S (fun z => sideTerm Q (own pa (Q.run (s * Q.N) ω))
        (own pa (Q.run (s * Q.N + Q.N) (pair pa z ω)))
      + sideTerm Q (own (!pa) (Q.run (s * Q.N) ω)) (own (!pa) (Q.run (s * Q.N + Q.N) (pair pa z ω))))
      = E (unifOn S h) (fun x => sideTerm Q S (S.filter (fun x' => m x' = m x.1))) := by
    rw [← E_unifOn h]
    congr 1
    funext x
    rw [hoth x.1 x.2, hch x.1 x.2, sideTerm_self, add_zero]
  have eR : vavg S (fun z => (FpairS Q.I Q.L (own pa (Q.run (s * Q.N + Q.N) (pair pa z ω)))
        + FpairS Q.I Q.L (own (!pa) (Q.run (s * Q.N + Q.N) (pair pa z ω))))
        - (FpairS Q.I Q.L (own pa (Q.run (s * Q.N) ω)) + FpairS Q.I Q.L (own (!pa) (Q.run (s * Q.N) ω))))
      = E (unifOn S h) (fun x => FpairS Q.I Q.L (S.filter (fun x' => m x' = m x.1))
          - FpairS Q.I Q.L S) := by
    rw [← E_unifOn h]
    congr 1
    funext x
    rw [hoth x.1 x.2, hch x.1 x.2]
    ring
  rw [eL, eR]
  exact node_drift Q hQ h m

end PartP

section PartQ

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction XorFG.Assembly XorFG.Interval
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-! ## Part 15. The interface with the `OneSided` layer and the assembly -/

open Classical in
/-- **The conditional-moment fields of `RefinedRun`** (eqs. (slice), (proj), (phi-bound),
(clean-tail), (clean-var), and the unclipped ball), for a filtration `F` and good-endpoint
predicate `good`. They are the outputs of the `OneSided` layer. -/
structure MomentFields (Q : Prm n) (F : Filt (Omega n)) (good : ℕ → Omega n → Prop) : Prop where
  ball0 : ∀ t ω, good t ω → ‖cov (unif2 n) F (XA Q) (XD Q) t ω‖ ≤ LP (2 * Q.ell)
  ball1 : ∀ t ω, good t ω → ‖cov (unif2 n) F (YA Q) (YD Q) t ω‖ ≤ LP (2 * Q.ell)
  a_sq : ∀ t ω, ‖mean (unif2 n) F (XA Q) t ω‖ ^ 2 ≤ 8 * BP Q.d (2 * Q.ell)
  b_sq : ∀ t ω, ‖mean (unif2 n) F (XD Q) t ω‖ ^ 2 ≤ BP Q.d (2 * Q.ell)
  u_sq : ∀ t ω, ‖mean (unif2 n) F (YA Q) t ω‖ ^ 2 ≤ 8 * BP Q.d (2 * Q.ell)
  v_sq : ∀ t ω, ‖mean (unif2 n) F (YD Q) t ω‖ ^ 2 ≤ BP Q.d (2 * Q.ell)
  phi0 : ∀ t ω, matPot (LP (2 * Q.ell)) (cov (unif2 n) F (XA Q) (XD Q) t ω)
    ≤ 14 * LP (2 * Q.ell) * BP Q.d (2 * Q.ell)
  phi1 : ∀ t ω, matPot (LP (2 * Q.ell)) (cov (unif2 n) F (YA Q) (YD Q) t ω)
    ≤ 14 * LP (2 * Q.ell) * BP Q.d (2 * Q.ell)
  tail_a : ∀ l < 2 ^ Q.ell, CleanTail (unif2 n) F (XA Q) (mean (unif2 n) F (XA Q))
    (2 * pP (2 * Q.ell)) (MP (2 * Q.ell)) l
  tail_b : ∀ l < 2 ^ Q.ell, CleanTail (unif2 n) F (XD Q) (mean (unif2 n) F (XD Q))
    (2 * pP (2 * Q.ell)) (MP (2 * Q.ell)) l
  tail_u : ∀ l < 2 ^ Q.ell, CleanTail (unif2 n) F (YA Q) (mean (unif2 n) F (YA Q))
    (2 * pP (2 * Q.ell)) (MP (2 * Q.ell)) l
  tail_v : ∀ l < 2 ^ Q.ell, CleanTail (unif2 n) F (YD Q) (mean (unif2 n) F (YD Q))
    (2 * pP (2 * Q.ell)) (MP (2 * Q.ell)) l
  tail1_XA : ∀ t ω, good t ω → ∀ θ : EuclideanSpace ℝ (Fin n), ‖θ‖ = 1 →
    condE (unif2 n) (F.σ t) (fun ω' => ⟪θ, XA Q ω' - mean (unif2 n) F (XA Q) t ω'⟫ ^ 2) ω
      ≤ 2 * MP (2 * Q.ell)
  tail1_XD : ∀ t ω, good t ω → ∀ θ : EuclideanSpace ℝ (Kd n Q.I), ‖θ‖ = 1 →
    condE (unif2 n) (F.σ t) (fun ω' => ⟪θ, XD Q ω' - mean (unif2 n) F (XD Q) t ω'⟫ ^ 2) ω
      ≤ 2 * MP (2 * Q.ell)
  tail1_YA : ∀ t ω, good t ω → ∀ θ : EuclideanSpace ℝ (Fin n), ‖θ‖ = 1 →
    condE (unif2 n) (F.σ t) (fun ω' => ⟪θ, YA Q ω' - mean (unif2 n) F (YA Q) t ω'⟫ ^ 2) ω
      ≤ 2 * MP (2 * Q.ell)
  tail1_YD : ∀ t ω, good t ω → ∀ θ : EuclideanSpace ℝ (Kd n Q.I), ‖θ‖ = 1 →
    condE (unif2 n) (F.σ t) (fun ω' => ⟪θ, YD Q ω' - mean (unif2 n) F (YD Q) t ω'⟫ ^ 2) ω
      ≤ 2 * MP (2 * Q.ell)
  var_X : ∀ t ω, good t ω → ∀ G : Matrix (Fin n) (Kd n Q.I) ℝ, frobSq G = 1 →
    condE (unif2 n) (F.σ t) (fun ω' => (frobInner G (vecMulVec (⇑(XA Q ω') - ⇑(mean (unif2 n) F (XA Q) t ω'))
        (⇑(XD Q ω') - ⇑(mean (unif2 n) F (XD Q) t ω'))) - frobInner G (cov (unif2 n) F (XA Q) (XD Q) t ω')) ^ 2) ω
      ≤ 16 * LP (2 * Q.ell) ^ 2
  var_Y : ∀ t ω, good t ω → ∀ G : Matrix (Fin n) (Kd n Q.I) ℝ, frobSq G = 1 →
    condE (unif2 n) (F.σ t) (fun ω' => (frobInner G (vecMulVec (⇑(YA Q ω') - ⇑(mean (unif2 n) F (YA Q) t ω'))
        (⇑(YD Q ω') - ⇑(mean (unif2 n) F (YD Q) t ω'))) - frobInner G (cov (unif2 n) F (YA Q) (YD Q) t ω')) ^ 2) ω
      ≤ 16 * LP (2 * Q.ell) ^ 2

/-- **The hypothesis discharged by `OneSided`**: on any rectangle filtration whose atoms have
`J_A + J_B ≤ 4B`, with a monotone measurable `good` after which atoms are frozen, and with both
sides clean (Definition 4.1, `SideClean`) at every good endpoint, the moment fields hold. -/
def OneSidedHyp (Q : Prm n) : Prop :=
  ∀ (F : Filt (Omega n)) (good : ℕ → Omega n → Prop), RectFilt F →
    (∀ t, Meas (F.σ t) (good t)) → (∀ t ω, good (t + 1) ω → good t ω) →
    (∀ t ω, ¬ good t ω → atom (F.σ (t + 1)) ω = atom (F.σ t) ω) →
    (∀ t ω, info (sideA (F.σ t) ω) + info (sideB (F.σ t) ω) ≤ 4 * BP Q.d (2 * Q.ell)) →
    (∀ t ω, good t ω → SideClean Q (sideA (F.σ t) ω) ∧ SideClean Q (sideB (F.σ t) ω)) →
    MomentFields Q F good

/-! ### The facts that the run supplies to `OneSided` -/

theorem F_rect (Q : Prm n) : RectFilt Q.F := fun t => mfilt_rect Q.pol (t * Q.N)

theorem good_meas (Q : Prm n) (t : ℕ) : Meas (Q.F.σ t) (Q.good t) :=
  meas_of_run Q.pol (t * Q.N) (fun st => ¬ Q.stopped st)

theorem good_mono (Q : Prm n) (t : ℕ) (ω : Omega n) : Q.good (t + 1) ω → Q.good t ω :=
  good_succ_le Q

theorem stop_frozen (Q : Prm n) (t : ℕ) (ω : Omega n) (h : ¬ Q.good t ω) :
    atom (Q.F.σ (t + 1)) ω = atom (Q.F.σ t) ω := by
  have hs : Q.stopped (Q.run (t * Q.N) ω) := not_not.1 h
  have : ∀ j, Q.run (t * Q.N + j) ω = Q.run (t * Q.N) ω := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show t * Q.N + (j + 1) = t * Q.N + j + 1 by ring, run_succ_of_stopped Q (by rw [ih]; exact hs), ih]
  show atom (Q.Fm.σ ((t + 1) * Q.N)) ω = atom (Q.Fm.σ (t * Q.N)) ω
  rw [mfilt_atom, mfilt_atom, show (t + 1) * Q.N = t * Q.N + Q.N by ring]
  have e := this Q.N
  simp only [Prm.run] at e
  rw [e]

theorem info_le (Q : Prm n) (hQ : Q.Ok) (t : ℕ) (ω : Omega n) :
    info (sideA (Q.F.σ t) ω) + info (sideB (Q.F.σ t) ω) ≤ 4 * BP Q.d (2 * Q.ell) := by
  have := Jm_le Q hQ (t * Q.N) ω
  show info (sideA (Q.Fm.σ (t * Q.N)) ω) + info (sideB (Q.Fm.σ (t * Q.N)) ω) ≤ _
  rw [mfilt_sideA, mfilt_sideB]
  exact this

theorem clean_sides (Q : Prm n) (hQ : Q.Ok) (hroot : SideClean Q univ) (t : ℕ) (ω : Omega n)
    (hg : Q.good t ω) : SideClean Q (sideA (Q.F.σ t) ω) ∧ SideClean Q (sideB (Q.F.σ t) ω) := by
  show SideClean Q (sideA (Q.Fm.σ (t * Q.N)) ω) ∧ SideClean Q (sideB (Q.Fm.σ (t * Q.N)) ω)
  rw [mfilt_sideA, mfilt_sideB]
  exact clean_at_good Q hQ hroot t ω hg

end PartQ

section PartR

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction XorFG.Assembly XorFG.Interval
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-! ### Remaining fields -/

theorem alice_slot (Q : Prm n) (t : ℕ) (ω : Omega n) (ht : Odd t) :
    mean (unif2 n) Q.F (YA Q) t ω = mean (unif2 n) Q.F (YA Q) (t - 1) ω ∧
    mean (unif2 n) Q.F (YD Q) t ω = mean (unif2 n) Q.F (YD Q) (t - 1) ω ∧
    raw (unif2 n) Q.F (YA Q) (YD Q) t ω = raw (unif2 n) Q.F (YA Q) (YD Q) (t - 1) ω := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by obtain ⟨k, hk⟩ := ht; omega⟩
  have hs : s % 2 = 0 := by obtain ⟨k, hk⟩ := ht; omega
  have h := other_const' Q s ω
  simp only [hs, decide_true, Bool.not_true, own, Bool.false_eq_true, ite_false] at h
  have e : (s + 1) * Q.N = s * Q.N + Q.N := by ring
  rw [mean_YA, mean_YA, mean_YD, mean_YD, raw_Y, raw_Y, Nat.add_sub_cancel, e]
  exact ⟨by rw [h], by rw [h], by rw [h]⟩

theorem bob_slot (Q : Prm n) (t : ℕ) (ω : Omega n) (ht : Even t) :
    mean (unif2 n) Q.F (XA Q) t ω = mean (unif2 n) Q.F (XA Q) (t - 1) ω ∧
    mean (unif2 n) Q.F (XD Q) t ω = mean (unif2 n) Q.F (XD Q) (t - 1) ω ∧
    raw (unif2 n) Q.F (XA Q) (XD Q) t ω = raw (unif2 n) Q.F (XA Q) (XD Q) (t - 1) ω := by
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs : ¬ s % 2 = 0 := by obtain ⟨k, hk⟩ := ht; omega
  have h := other_const' Q s ω
  simp only [hs, decide_false, Bool.not_false, own, ite_true] at h
  have e : (s + 1) * Q.N = s * Q.N + Q.N := by ring
  rw [mean_XA, mean_XA, mean_XD, mean_XD, raw_X, raw_X, Nat.add_sub_cancel, e]
  exact ⟨by rw [h], by rw [h], by rw [h]⟩

theorem z_mart (Q : Prm n) (t : ℕ) (ω : Omega n) :
    condE (unif2 n) (Q.F.σ t)
      (fun ω => frobInner (vecMulVec ⇑(XA Q ω) ⇑(XD Q ω)) (J Q.ηM (vecMulVec ⇑(YA Q ω) ⇑(YD Q ω)))) ω
    = frobInner (raw (unif2 n) Q.F (XA Q) (XD Q) t ω) (J Q.ηM (raw (unif2 n) Q.F (YA Q) (YD Q) t ω)) := by
  have := condE_Kfun_rect (I := Q.I) (k := 2) (J0 := univ \ Q.I) (s := 256)
    (F_rect Q t) Q.η ω
  rw [raw_X, raw_Y]
  show condE (unif2 n) (Q.F.σ t) (Kfun Q.I 2 (univ \ Q.I) 256 Q.η) ω = _
  rw [this]
  show frobInner (vavg (sideA (Q.Fm.σ (t * Q.N)) ω) _) (J _ (vavg (sideB (Q.Fm.σ (t * Q.N)) ω) _)) = _
  rw [mfilt_sideA, mfilt_sideB]
  rfl

theorem root_run (Q : Prm n) (ω : Omega n) : Q.run (0 * Q.N) ω = root := by simp; rfl

theorem means_zero (Q : Prm n) (ω : Omega n) :
    mean (unif2 n) Q.F (XA Q) 0 ω = 0 ∧ mean (unif2 n) Q.F (XD Q) 0 ω = 0 ∧
    mean (unif2 n) Q.F (YA Q) 0 ω = 0 ∧ mean (unif2 n) Q.F (YD Q) 0 ω = 0 ∧
    raw (unif2 n) Q.F (XA Q) (XD Q) 0 ω = 0 ∧ raw (unif2 n) Q.F (YA Q) (YD Q) 0 ω = 0 := by
  have hA : vavg (univ : Finset (Cube n)) (Av Q.I) = 0 := vavg_univ_Avec
  have hD : vavg (univ : Finset (Cube n)) (Dv Q.I) = 0 := vavg_univ_Dvec le_rfl _
  have hR : rawS Q (univ : Finset (Cube n)) = 0 := vavg_univ_ADmat disjoint_sdiff_self_right
  rw [mean_XA, mean_XD, mean_YA, mean_YD, raw_X, raw_Y, root_run]
  exact ⟨hA, hD, hA, hD, hR, hR⟩

theorem sq_Av_le (I : Finset (Fin n)) (x : Cube n) : ‖Av I x‖ ^ 2 ≤ n := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => by
        have := sq_Xc_le I x (Sum.inl i)
        simpa [Xc] using this
    _ = n := by simp

theorem sq_Dv_le (I : Finset (Fin n)) (x : Cube n) : ‖Dv I x‖ ^ 2 ≤ n := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc _ ≤ ∑ _j : Kd n I, (1 : ℝ) := sum_le_sum fun j _ => by
        have := sq_Xc_le I x (Sum.inr j)
        simpa [Xc] using this
    _ = (Fintype.card (Kd n I) : ℝ) := by simp
    _ ≤ n := by
        rw [card_DIdx]
        simp only [Nat.choose_one_right, show 2 - 1 = 1 from rfl]
        exact_mod_cast (card_le_univ _).trans (by simp)

theorem n_le_R (Q : Prm n) (hQ : Q.Ok) : (n : ℝ) ≤ Rp (2 * Q.ell) := by
  have := hQ.two_n_le_R_sq
  have h1 : (n : ℝ) ≤ 2 * n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hR : (1 : ℝ) ≤ Q.Rn := by exact_mod_cast hQ.one_le_Rn
  have h2 : (n : ℝ) ≤ (Q.Rn : ℝ) ^ 2 := h1.trans this
  -- `n < 2^ℓ ≤ 2^{2ℓ} = R`
  have h3 : n < Q.Rn := by
    have := hQ.n_lt
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by simp only [Prm.r]; omega))
  rw [Q.Rp_eq]
  exact_mod_cast h3.le

theorem norm_Av_le (Q : Prm n) (hQ : Q.Ok) (x : Cube n) : ‖Av Q.I x‖ ≤ Rp (2 * Q.ell) := by
  have h := sq_Av_le Q.I x
  have hR := n_le_R Q hQ
  have hR1 : (1 : ℝ) ≤ Rp (2 * Q.ell) := by rw [Q.Rp_eq]; exact_mod_cast hQ.one_le_Rn
  have : ‖Av Q.I x‖ ^ 2 ≤ Rp (2 * Q.ell) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) (by norm_num)).1 this

theorem norm_Dv_le (Q : Prm n) (hQ : Q.Ok) (x : Cube n) : ‖Dv Q.I x‖ ≤ Rp (2 * Q.ell) := by
  have h := sq_Dv_le Q.I x
  have hR := n_le_R Q hQ
  have hR1 : (1 : ℝ) ≤ Rp (2 * Q.ell) := by rw [Q.Rp_eq]; exact_mod_cast hQ.one_le_Rn
  have : ‖Dv Q.I x‖ ^ 2 ≤ Rp (2 * Q.ell) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) (by norm_num)).1 this

theorem card_Kd_le (Q : Prm n) (hQ : Q.Ok) : (Fintype.card (Kd n Q.I) : ℝ) ≤ Rp (2 * Q.ell) := by
  refine le_trans ?_ (n_le_R Q hQ)
  rw [card_DIdx]
  simp only [Nat.choose_one_right, show 2 - 1 = 1 from rfl]
  exact_mod_cast (card_le_univ _).trans (by simp)

theorem sign_ηM (Q : Prm n) (hQ : Q.Ok) : IsSignMatrix Q.ηM := fun i S => hQ.sign_η _

open Classical in
theorem stop_prob (Q : Prm n) (hQ : Q.Ok) :
    Pr (unif2 n) (fun ω => ¬ Q.good (2 ^ Q.ell) ω) ≤ ((2 : ℝ) ^ qP (2 * Q.ell))⁻¹ := by
  have := stop_prob_run Q hQ
  rw [← inv_pow]
  refine le_trans (Pr_mono _ fun ω h => ?_) this
  exact not_not.1 h

theorem ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : ℝ) else 0) = if q then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.2 hq))]

open Classical in
theorem report_A (Q : Prm n) (hQ : Q.Ok) (t : ℕ) (h3 : 3 ≤ t) (hT : t ≤ 2 ^ Q.ell) (ht : Odd t) :
    ∃ ph : Omega n → ℝ, Meas (Q.F.σ (t - 1)) ph ∧
      E (unif2 n) (fun ω => (if Q.good (t - 1) ω then (1 : ℝ) else 0) *
        (frobInner (vecMulVec ⇑(XA Q ω) ⇑(XD Q ω)) (J Q.ηM (raw (unif2 n) Q.F (YA Q) (YD Q) (t - 3) ω))
          - ph ω) ^ 2) ≤ 2 / Rp (2 * Q.ell) ^ 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
  have hs : s % 2 = 0 := by obtain ⟨k, hk⟩ := ht; omega
  refine ⟨Q.phat (s * Q.N), ?_, ?_⟩
  · have := phat_meas Q (s * Q.N)
    show Meas (Q.Fm.σ ((s + 3 - 1) * Q.N)) _
    have hN : 1 ≤ Q.N := by simp [Prm.N]
    exact Meas.mono (Q.Fm.refines_of_le (by rw [show s + 3 - 1 = s + 2 by omega]; nlinarith)) this
  · have hr := report Q hQ s hT
    simp only [hs, decide_true] at hr
    refine le_trans (le_of_eq ?_) hr
    congr 1
    funext ω
    rw [show s + 3 - 1 = s + 2 by omega, show s + 3 - 3 = s by omega, raw_Y]
    congr 1
    exact ite_iff Iff.rfl

open Classical in
theorem report_B (Q : Prm n) (hQ : Q.Ok) (t : ℕ) (h3 : 3 ≤ t) (hT : t ≤ 2 ^ Q.ell) (ht : Even t) :
    ∃ ph : Omega n → ℝ, Meas (Q.F.σ (t - 1)) ph ∧
      E (unif2 n) (fun ω => (if Q.good (t - 1) ω then (1 : ℝ) else 0) *
        (frobInner (raw (unif2 n) Q.F (XA Q) (XD Q) (t - 3) ω) (J Q.ηM (vecMulVec ⇑(YA Q ω) ⇑(YD Q ω)))
          - ph ω) ^ 2) ≤ 2 / Rp (2 * Q.ell) ^ 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
  have hs : ¬ s % 2 = 0 := by obtain ⟨k, hk⟩ := ht; omega
  refine ⟨Q.phat (s * Q.N), ?_, ?_⟩
  · have := phat_meas Q (s * Q.N)
    show Meas (Q.Fm.σ ((s + 3 - 1) * Q.N)) _
    have hN : 1 ≤ Q.N := by simp [Prm.N]
    exact Meas.mono (Q.Fm.refines_of_le (by rw [show s + 3 - 1 = s + 2 by omega]; nlinarith)) this
  · have hr := report Q hQ s hT
    simp only [hs, decide_false] at hr
    refine le_trans (le_of_eq ?_) hr
    congr 1
    funext ω
    rw [show s + 3 - 1 = s + 2 by omega, show s + 3 - 3 = s by omega, raw_X]
    congr 1
    exact ite_iff Iff.rfl

end PartR

section PartT

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction XorFG.Assembly XorFG.Interval

variable {n : ℕ}

/-! ## Part 17. The root is clean (from `Hypercube.root_clean_params`) -/

theorem cmean_unifOn {S : Finset (Cube n)} (h : S.Nonempty) (A : Cube n → Prop) [DecidablePred A]
    (hA : 0 < Pr (unifOn S h) (fun x => A x.1)) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : Cube n → W) :
    cmean (unifOn S h) (fun x => A x.1) (fun x => f x.1) = vavg (S.filter A) f := by
  have hPr := Pr_unifOn h A
  have h1 : (S.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  have h2 : ((S.filter A).card : ℝ) ≠ 0 := by
    intro h0; rw [hPr, h0, zero_div] at hA; exact lt_irrefl _ hA
  unfold cmean esum vavg
  have hs : ∑ ω ∈ univ.filter (fun x : {x // x ∈ S} => A x.1), (unifOn S h).μ ω • f ω.1
      = (S.card : ℝ)⁻¹ • ∑ x ∈ S.filter A, f x := by
    show ∑ ω ∈ univ.filter (fun x : {x // x ∈ S} => A x.1), (S.card : ℝ)⁻¹ • f ω.1 = _
    rw [← smul_sum, sum_filter, sum_filter]
    congr 1
    exact sum_coe_sort S (fun x => if A x then f x else 0)
  rw [hs, smul_smul, hPr]
  congr 1
  field_simp

theorem vavg_sub_const {α W : Type*} [AddCommGroup W] [Module ℝ W] {S : Finset α}
    (h : S.Nonempty) (f : α → W) (c : W) : vavg S (fun x => f x - c) = vavg S f - c := by
  unfold vavg
  rw [sum_sub_distrib, sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast h.card_pos.ne'), one_smul]

theorem norm_vavg_Xc_sub (I : Finset (Fin n)) (S S' : Finset (Cube n)) :
    ‖vavg S (Xc I) - vavg S' (Xc I)‖ ^ 2
      = ‖vavg S (Av I) - vavg S' (Av I)‖ ^ 2 + ‖vavg S (Dv I) - vavg S' (Dv I)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, vavg_apply, Xc, Sum.elim_inl]
  · refine sum_congr rfl fun j _ => ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, vavg_apply, Xc, Sum.elim_inr]

theorem δP_eq_deltaPar (r : ℕ) : δP r = deltaPar r := by
  simp [δP, deltaPar, HP, Hpar, inv_pow]

theorem MP_eq_Mpar (r : ℕ) : MP r = Mpar r := by simp [MP, Mpar]

theorem root_lin (Q : Prm n) (hQ : Q.Ok) (A : Cube n → Prop) [DecidablePred A]
    (hδ : Q.δ ≤ Pr (unifOn univ univ_nonempty) (fun x => A x.1)) :
    ‖cmean (unifOn univ univ_nonempty) (fun x => A x.1)
      (fun x => Xc Q.I x.1 - E (unifOn univ univ_nonempty) (fun x => Xc Q.I x.1))‖ ^ 2 ≤ Q.M := by
  obtain ⟨h1, -⟩ := root_clean_params (k := 2) (I := Q.I) (J0 := univ \ Q.I)
    le_rfl disjoint_sdiff_self_right hQ.one_le_d hQ.four_le_r
  simp only [sParam_two] at h1
  have hA : 0 < Pr (unifOn univ univ_nonempty) (fun x => A x.1) := lt_of_lt_of_le (δP_pos _) hδ
  rw [E_unifOn univ_nonempty (Xc Q.I),
    cmean_unifOn univ_nonempty A hA (fun z => Xc Q.I z - vavg univ (Xc Q.I))]
  have hPr := Pr_unifOn (univ_nonempty (α := Cube n)) A
  have hne : (univ.filter A).Nonempty := by
    rw [← card_pos]
    by_contra h0
    rw [Nat.pos_iff_ne_zero, not_not] at h0
    rw [hPr, h0, Nat.cast_zero, zero_div] at hA
    exact lt_irrefl _ hA
  rw [vavg_sub_const hne, norm_vavg_Xc_sub]
  have hcard : ((univ : Finset (Cube n)).card : ℝ) = 2 ^ n := card_univ_cube
  rw [hcard] at hPr
  have := h1 (univ.filter A) hne (by rw [← δP_eq_deltaPar, ← hPr]; exact hδ)
  rw [Prm.M, MP_eq_Mpar]
  exact this

theorem LP_eq_Lpar' (r : ℕ) : LP r = Lpar r := by simp [LP, Lpar, MP, Mpar]

/-- **The root is clean** (Section 4): Definition 4.1 holds for the full cube on either side. -/
theorem root_clean (Q : Prm n) (hQ : Q.Ok) : SideClean Q univ := by
  classical
  obtain ⟨-, h2⟩ := root_clean_params (k := 2) (I := Q.I) (J0 := univ \ Q.I)
    le_rfl disjoint_sdiff_self_right hQ.one_le_d hQ.four_le_r
  simp only [sParam_two] at h2
  refine ⟨univ_nonempty, ?_, ?_⟩
  · intro A inst hδ hhalf
    obtain ⟨A', rfl⟩ : ∃ A' : Cube n → Prop, A = fun x => A' x.1 :=
      ⟨fun x => A ⟨x, mem_univ x⟩, rfl⟩
    have key := @root_lin n Q hQ A' (Classical.decPred _) (by convert hδ)
    convert key
  · intro G hG
    have hY := h2 G hG
    set Y0 : Cube n → ℝ := fun x => frobInner G (vecMulVec
        (fun i => (Avec Q.I x - vavg univ (Avec Q.I)) i)
        (fun j => (Dvec 2 (univ \ Q.I) 256 x - vavg univ (Dvec 2 (univ \ Q.I) 256)) j))
    have hY0 : Ycov (unifOn univ univ_nonempty) G (fun x => coordA (bc Q.I) (Xc Q.I x.1))
        (fun x => coordD (bc Q.I) (Xc Q.I x.1)) = fun x => Y0 x.1 := by
      funext x
      unfold Ycov
      rw [meanV_node_A, meanV_node_D]
      simp only [coordA_Xc, coordD_Xc, Y0, WithLp.ofLp_sub]
    rw [hY0, E_unifOn univ_nonempty Y0]
    rw [E_unifOn univ_nonempty (fun z => (Y0 z - vavg univ Y0) ^ 2)]
    rw [avg_eq_vavg, avg_eq_vavg] at hY
    rw [Prm.L, LP_eq_Lpar']
    exact hY

end PartT

section PartS

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction XorFG.Assembly XorFG.Interval
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-! ## Part 16. The refined run and Theorem 1 at `k = 2` -/

/-- **The refined run of a protocol** (Section 4 output, sampled at slot endpoints). Every field
is proved here except the conditional-moment fields, which come from the `OneSided` hypothesis
`hOS`. Root cleanliness (Section 4, "The root is clean") is `root_clean`. -/
def toRefinedRun (Q : Prm n) (hQ : Q.Ok) (hOS : OneSidedHyp Q) :
    RefinedRun (Omega n) (Fin n) (Kd n Q.I) :=
  have hM := hOS Q.F Q.good (F_rect Q) (good_meas Q) (good_mono Q) (stop_frozen Q) (info_le Q hQ)
    (clean_sides Q hQ (root_clean Q hQ))
  { d := Q.d
    ell := Q.ell
    one_le_d := hQ.one_le_d
    two_le_ell := hQ.two_le_ell
    two_d_le_T := hQ.two_d_le_T
    P := unif2 n
    F := Q.F
    η := Q.ηM
    sign_η := sign_ηM Q hQ
    card_ι := by rw [Fintype.card_fin]; exact n_le_R Q hQ
    card_κ := card_Kd_le Q hQ
    XA := XA Q
    XD := XD Q
    YA := YA Q
    YD := YD Q
    norm_XA := fun ω => norm_Av_le Q hQ ω.1
    norm_XD := fun ω => norm_Dv_le Q hQ ω.1
    norm_YA := fun ω => norm_Av_le Q hQ ω.2
    norm_YD := fun ω => norm_Dv_le Q hQ ω.2
    a0 := fun ω => (means_zero Q ω).1
    b0 := fun ω => (means_zero Q ω).2.1
    u0 := fun ω => (means_zero Q ω).2.2.1
    v0 := fun ω => (means_zero Q ω).2.2.2.1
    U0 := fun ω => (means_zero Q ω).2.2.2.2.1
    V0 := fun ω => (means_zero Q ω).2.2.2.2.2
    z_mart := z_mart Q
    alice_slot := alice_slot Q
    bob_slot := bob_slot Q
    good := Q.good
    good_meas := good_meas Q
    good_mono := good_mono Q
    stop_frozen := stop_frozen Q
    ball0 := hM.ball0
    ball1 := hM.ball1
    a_sq := hM.a_sq
    b_sq := hM.b_sq
    u_sq := hM.u_sq
    v_sq := hM.v_sq
    phi0 := hM.phi0
    phi1 := hM.phi1
    drift := fun t ht ω => by
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact drift_slot Q hQ s ω
    stop_prob := stop_prob Q hQ
    tail_a := hM.tail_a
    tail_b := hM.tail_b
    tail_u := hM.tail_u
    tail_v := hM.tail_v
    tail1_XA := hM.tail1_XA
    tail1_XD := hM.tail1_XD
    tail1_YA := hM.tail1_YA
    tail1_YD := hM.tail1_YD
    var_X := hM.var_X
    var_Y := hM.var_Y
    report_A := report_A Q hQ
    report_B := report_B Q hQ
    Cout := Q.Cout
    Cref := Q.Cref
    Cout_le := Cout_le Q
    Cref_le := Cref_le Q
    Cref_meas := Cref_meas Q
    mis := Q.mis
    mis_prob := mis_prob Q hQ
    diff := diff Q hQ }

/-- **Eq. (level2) for the refined run of `Q`**: if `L_{1,2}(h) ≤ 4 s² |E[C K]|` (the partition
step of Section 2), then `L_{1,2}(h) ≤ 2^103 d ℓ⁹`. -/
theorem level_two_run (Q : Prm n) (hQ : Q.Ok) (hOS : OneSidedHyp Q)
    (L12 : ℝ) (hpart : L12 ≤ 4 * (256 ^ 2 *
      |E (unif2 n) (fun ω => Q.p.eval ω.1 ω.2 * Kfun Q.I 2 (univ \ Q.I) 256 Q.η ω)|)) :
    L12 ≤ 2 ^ 103 * (Q.d : ℝ) * (Q.ell : ℝ) ^ 9 := by
  set S := toRefinedRun Q hQ hOS
  have h := S.level_two L12 (256 ^ 2 * E S.P (fun ω => S.Cout ω * S.K ω)) ?_ rfl
  · exact h
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 256 ^ 2)]
    exact hpart

/-- **Theorem 1 at `k = 2` for a deterministic protocol.** For a protocol of cost `≤ d` on
`n`-bit inputs and any `ℓ ≥ 2` with `2n ≤ 2^ℓ`, `L_{1,2}(h) ≤ 2^103 d ℓ⁹`, given the
`OneSided` moment fields for every parameter set. -/
theorem level_two_proto (p : Proto n) (d ell : ℕ) (hdep : p.depth ≤ d) (hell : 2 ≤ ell)
    (hn : 2 * n ≤ 2 ^ ell)
    (hOS : ∀ Q : Prm n, Q.Ok → OneSidedHyp Q) :
    L1k (fun ω => p.eval ω.1 ω.2) 2 ≤ 2 ^ 103 * (d : ℝ) * (ell : ℝ) ^ 9 := by
  have hl9 : (1 : ℝ) ≤ (ell : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ ell))
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [L1k_depth_zero p (by omega) (by norm_num), Nat.cast_zero, mul_zero, zero_mul]
  by_cases hnd : n ≤ d
  · have h := L1k_le_of_large (fun ω => p.eval ω.1 ω.2) (fun ω => (Proto.abs_eval p ω.1 ω.2).le)
      (k := 2) le_rfl hnd
    simp only [show 2 - 1 = 1 from rfl, pow_one] at h
    have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h1 : (1 : ℝ) ≤ 2 ^ 103 * (ell : ℝ) ^ 9 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hl9
    calc _ ≤ (d : ℝ) := h
      _ = (d : ℝ) * 1 := (mul_one _).symm
      _ ≤ (d : ℝ) * (2 ^ 103 * (ell : ℝ) ^ 9) := mul_le_mul_of_nonneg_left h1 hd'
      _ = 2 ^ 103 * (d : ℝ) * (ell : ℝ) ^ 9 := by ring
  push Not at hnd
  obtain ⟨I, hI⟩ := L1k_le_four_s_sq_E_CK (fun ω => p.eval ω.1 ω.2) (k := 2) (by norm_num)
    (s := 256) (by norm_num)
  set Q : Prm n := ⟨p, d, ell, I, etaOpt (fun ω => p.eval ω.1 ω.2)⟩
  have hQ : Q.Ok :=
    { one_le_n := by omega
      n_lt := show n < 2 ^ ell by omega
      two_le_ell := hell
      one_le_d := hd
      two_d_le_T := show 2 * d ≤ 2 ^ ell by omega
      depth_le := hdep
      sign_η := fun S => by
        simp only [Q, etaOpt]; split_ifs <;> simp }
  exact level_two_run Q hQ (hOS Q hQ) _ hI

/-- **Theorem 1 at `k = 2` for a randomized protocol** (a finite mixture of deterministic
protocols of cost `≤ d`; convexity, Section 2). -/
theorem level_two_rproto {ι : Type} [Fintype ι] (R : RProto n ι) (d ell : ℕ) (hR : R.Cost d)
    (hell : 2 ≤ ell) (hn : 2 * n ≤ 2 ^ ell)
    (hOS : ∀ Q : Prm n, Q.Ok → OneSidedHyp Q) :
    L1k R.eval 2 ≤ 2 ^ 103 * (d : ℝ) * (ell : ℝ) ^ 9 := by
  obtain ⟨j, hj⟩ := R.L1k_le_comp 2
  exact hj.trans (level_two_proto (R.comp j) d ell (hR j) hell hn hOS)

end PartS

section PartU

open XorFG XorFG.Prob XorFG.Hypercube XorFG.Protocol XorFG.Cleanup XorFG.Potential
open XorFG.Contraction XorFG.Assembly XorFG.Interval

variable {n : ℕ}

/-! ## Part 18. Discharging `OneSidedHyp` with `XorFG.OneSided` -/

theorem sideClean_cleanSide (Q : Prm n) {S : Finset (Cube n)} (h : SideClean Q S)
    (hS : S.Nonempty) :
    OneSided.CleanSide S hS (Av Q.I) (Dv Q.I) (MP (2 * Q.ell)) (LP (2 * Q.ell)) (δP (2 * Q.ell)) := by
  obtain ⟨h', hc⟩ := h
  exact hc

/-- **The `OneSided` layer discharges the moment fields** for the refined run. -/
theorem oneSided_discharge (Q : Prm n) (hQ : Q.Ok) : OneSidedHyp Q := by
  intro F good hF hgm hgmono hfr hJ hcl
  have hell : 1 ≤ Q.ell := by have := hQ.two_le_ell; omega
  have hcA : ∀ t ω, good t ω → OneSided.CleanA F (Av Q.I) (Dv Q.I) (MP (2 * Q.ell))
      (LP (2 * Q.ell)) (δP (2 * Q.ell)) t ω :=
    fun t ω hg => sideClean_cleanSide Q (hcl t ω hg).1 _
  have hcB : ∀ t ω, good t ω → OneSided.CleanB F (Av Q.I) (Dv Q.I) (MP (2 * Q.ell))
      (LP (2 * Q.ell)) (δP (2 * Q.ell)) t ω :=
    fun t ω hg => sideClean_cleanSide Q (hcl t ω hg).2 _
  have hlA := fun t ω h => (hcA t ω h).1
  have hlB := fun t ω h => (hcB t ω h).1
  have hnA : ∀ x, ‖Av Q.I x‖ ≤ Rp (2 * Q.ell) := norm_Av_le Q hQ
  have hnD : ∀ x, ‖Dv Q.I x‖ ≤ Rp (2 * Q.ell) := norm_Dv_le Q hQ
  have hXA : ∀ ω, XA Q ω = Av Q.I ω.1 := fun _ => rfl
  have hXD : ∀ ω, XD Q ω = Dv Q.I ω.1 := fun _ => rfl
  have hYA : ∀ ω, YA Q ω = Av Q.I ω.2 := fun _ => rfl
  have hYD : ∀ ω, YD Q ω = Dv Q.I ω.2 := fun _ => rfl
  have hXD' : ∀ ω, XD Q ω = Dvec 2 (univ \ Q.I) (sParam 2 (Bpar Q.d (2 * Q.ell))) ω.1 :=
    fun ω => by rw [sParam_two]
  have hYD' : ∀ ω, YD Q ω = Dvec 2 (univ \ Q.I) (sParam 2 (Bpar Q.d (2 * Q.ell))) ω.2 :=
    fun ω => by rw [sParam_two]
  have hXA' : ∀ ω, XA Q ω = Avec Q.I ω.1 := fun _ => rfl
  have hYA' : ∀ ω, YA Q ω = Avec Q.I ω.2 := fun _ => rfl
  obtain ⟨hJA, hJB⟩ := OneSided.info_sides_of_J (d := Q.d) (ell := Q.ell) hJ
  have hIJ : Disjoint Q.I (univ \ Q.I) := disjoint_sdiff_self_right
  exact
    { ball0 := OneSided.ball0_of_clean hF hXA hXD good hell hnA hnD hlA
      ball1 := OneSided.ball1_of_clean hF hYA hYD good hell hnA hnD hlB
      a_sq := OneSided.a_sq_of_info hF hXA' hJA
      b_sq := OneSided.b_sq_of_info hF hXD' hQ.one_le_d hQ.two_le_ell hJA
      u_sq := OneSided.u_sq_of_info hF hYA' hJB
      v_sq := OneSided.v_sq_of_info hF hYD' hQ.one_le_d hQ.two_le_ell hJB
      phi0 := OneSided.phi0_of_info hF hXA' hXD' hIJ hQ.one_le_d hQ.two_le_ell hJA
      phi1 := OneSided.phi1_of_info hF hYA' hYD' hIJ hQ.one_le_d hQ.two_le_ell hJB
      tail_a := OneSided.tail_a_of_clean hF hXA good hell hnA hgm hgmono hfr hlA
      tail_b := OneSided.tail_b_of_clean hF hXD good hell hnD hgm hgmono hfr hlA
      tail_u := OneSided.tail_u_of_clean hF hYA good hell hnA hgm hgmono hfr hlB
      tail_v := OneSided.tail_v_of_clean hF hYD good hell hnD hgm hgmono hfr hlB
      tail1_XA := OneSided.tail1_XA_of_clean hF hXA good hell hnA hlA
      tail1_XD := OneSided.tail1_XD_of_clean hF hXD good hell hnD hlA
      tail1_YA := OneSided.tail1_YA_of_clean hF hYA good hell hnA hlB
      tail1_YD := OneSided.tail1_YD_of_clean hF hYD good hell hnD hlB
      var_X := OneSided.var_X_of_clean hF hXA hXD good hcA
      var_Y := OneSided.var_Y_of_clean hF hYA hYD good hcB }

/-- **Theorem 1 at `k = 2` (eq. (level2)), unconditional**: a deterministic protocol of cost
`≤ d` on `n`-bit inputs has `L_{1,2}(h) ≤ 2^103 d ℓ⁹` for every `ℓ ≥ 2` with `2n ≤ 2^ℓ`. -/
theorem level_two (p : Proto n) (d ell : ℕ) (hdep : p.depth ≤ d) (hell : 2 ≤ ell)
    (hn : 2 * n ≤ 2 ^ ell) :
    L1k (fun ω => p.eval ω.1 ω.2) 2 ≤ 2 ^ 103 * (d : ℝ) * (ell : ℝ) ^ 9 :=
  level_two_proto p d ell hdep hell hn oneSided_discharge

/-- **Theorem 1 at `k = 2` for randomized protocols**, unconditional. -/
theorem level_two_rand {ι : Type} [Fintype ι] (R : RProto n ι) (d ell : ℕ) (hR : R.Cost d)
    (hell : 2 ≤ ell) (hn : 2 * n ≤ 2 ^ ell) :
    L1k R.eval 2 ≤ 2 ^ 103 * (d : ℝ) * (ell : ℝ) ^ 9 :=
  level_two_rproto R d ell hR hell hn oneSided_discharge

end PartU

end XorFG.Refine

#print axioms XorFG.Refine.run_eq_of_mem
#print axioms XorFG.Refine.mfilt_rect
#print axioms XorFG.Refine.cleanup_spec
#print axioms XorFG.Refine.cleanup_shrink
#print axioms XorFG.Refine.owner_clean_end
#print axioms XorFG.Refine.clean_at_good
#print axioms XorFG.Refine.condE_step
#print axioms XorFG.Refine.Jm_le
#print axioms XorFG.Refine.Fk_le
#print axioms XorFG.Refine.stop_prob_run
#print axioms XorFG.Refine.node_leaf
#print axioms XorFG.Refine.out_inv
#print axioms XorFG.Refine.diff
#print axioms XorFG.Refine.Pr_misAt_le
#print axioms XorFG.Refine.mis_prob
#print axioms XorFG.Refine.phat_meas
#print axioms XorFG.Refine.report
#print axioms XorFG.Refine.node_drift
#print axioms XorFG.Refine.drift_slot
#print axioms XorFG.Refine.alice_slot
#print axioms XorFG.Refine.bob_slot
#print axioms XorFG.Refine.z_mart
#print axioms XorFG.Refine.means_zero
#print axioms XorFG.Refine.stop_prob
#print axioms XorFG.Refine.report_A
#print axioms XorFG.Refine.report_B
#print axioms XorFG.Refine.root_clean
#print axioms XorFG.Refine.toRefinedRun
#print axioms XorFG.Refine.level_two_run
#print axioms XorFG.Refine.level_two_proto
#print axioms XorFG.Refine.level_two_rproto
#print axioms XorFG.Refine.oneSided_discharge
#print axioms XorFG.Refine.level_two
#print axioms XorFG.Refine.level_two_rand
