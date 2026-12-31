import XorFG.Prob
import XorFG.Hypercube
import XorFG.Contraction

/-!
# Section 2 of Correia, "Fourier growth of XOR fibers": protocols and the reduction

Part 1. Deterministic protocols as binary trees (`Proto`), evaluation, transcripts, rectangles.
Part 2. XOR fiber `h`, Fourier coefficients, `L_{1,k}`, convexity over mixtures.
Part 3. Trivial cases `d = 0` and `n ≤ d`.
Part 4. Random partition step.
Part 5. Vectors `A`, `D`, the kernel `K`, the restricted sum `= s² E[C K]`, `|K| ≤ R⁴`.
Part 6. Rectangle filtrations, `E[K | atom] = ⟪U, J_η V⟫`, the martingale `Z` with `Z₀ = 0`.

See `NOTES_Protocol.md`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open scoped RealInnerProductSpace

namespace XorFG.Protocol

open XorFG.Prob XorFG.Hypercube

/-! ## Part 1. Deterministic protocols -/

/-- A deterministic two-party protocol on `n`-bit inputs: a binary tree whose inner nodes are
owned by Alice or Bob and carry a predicate on that player's input (the bit sent), and whose
leaves carry the output `sgn b ∈ {±1}`. The bit `false` goes to the left child. -/
inductive Proto (n : ℕ) where
  | leaf : Bool → Proto n
  | alice : (Cube n → Bool) → Proto n → Proto n → Proto n
  | bob : (Cube n → Bool) → Proto n → Proto n → Proto n

namespace Proto

variable {n : ℕ}

/-- Worst-case cost (number of communicated bits) = depth of the tree. -/
def depth : Proto n → ℕ
  | leaf _ => 0
  | alice _ l r => max (depth l) (depth r) + 1
  | bob _ l r => max (depth l) (depth r) + 1

/-- Output bit. -/
def out : Proto n → Cube n → Cube n → Bool
  | leaf b, _, _ => b
  | alice f l r, x, y => if f x then out r x y else out l x y
  | bob g l r, x, y => if g y then out r x y else out l x y

/-- Evaluation `C(x, y) ∈ {±1}`. -/
def eval (p : Proto n) (x y : Cube n) : ℝ := sgn (p.out x y)

/-- Transcript: the list of bits sent. -/
def trans : Proto n → Cube n → Cube n → List Bool
  | leaf _, _, _ => []
  | alice f l r, x, y => f x :: (if f x then trans r x y else trans l x y)
  | bob g l r, x, y => g y :: (if g y then trans r x y else trans l x y)

theorem abs_eval (p : Proto n) (x y : Cube n) : |p.eval x y| = 1 := abs_sgn _

theorem length_trans_le : ∀ (p : Proto n) (x y : Cube n), (p.trans x y).length ≤ p.depth
  | leaf _, _, _ => by simp [trans, depth]
  | alice f l r, x, y => by
    have h1 := length_trans_le l x y
    have h2 := length_trans_le r x y
    by_cases h : f x <;> simp [trans, depth, h] <;> omega
  | bob g l r, x, y => by
    have h1 := length_trans_le l x y
    have h2 := length_trans_le r x y
    by_cases h : g y <;> simp [trans, depth, h] <;> omega

/-- The full transcript determines the output. -/
theorem out_eq_of_trans_eq : ∀ (p : Proto n) {x y x' y' : Cube n},
    p.trans x y = p.trans x' y' → p.out x y = p.out x' y'
  | leaf _, _, _, _, _, _ => rfl
  | alice f l r, x, y, x', y', h => by
    simp only [trans, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [out, h1]
    rw [h1] at h2
    by_cases hf : f x' <;> simp only [hf, Bool.false_eq_true, ite_true, ite_false] at h2 ⊢
    · exact out_eq_of_trans_eq r h2
    · exact out_eq_of_trans_eq l h2
  | bob g l r, x, y, x', y', h => by
    simp only [trans, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [out, h1]
    rw [h1] at h2
    by_cases hg : g y' <;> simp only [hg, Bool.false_eq_true, ite_true, ite_false] at h2 ⊢
    · exact out_eq_of_trans_eq r h2
    · exact out_eq_of_trans_eq l h2

theorem ite_trans (c : Bool) (l r : Proto n) (x y : Cube n) :
    (if c then r.trans x y else l.trans x y) = (if c then r else l).trans x y := by
  cases c <;> rfl

/-- Alice's side of the cylinder "first `t` bits equal `τ`" (contains the data-free condition). -/
def okA : Proto n → ℕ → List Bool → Cube n → Prop
  | _, 0, τ, _ => τ = []
  | leaf _, _ + 1, τ, _ => τ = []
  | alice f l r, t + 1, τ, x =>
    match τ with
    | [] => False
    | c :: τ' => f x = c ∧ okA (if c then r else l) t τ' x
  | bob _ l r, t + 1, τ, x =>
    match τ with
    | [] => False
    | c :: τ' => okA (if c then r else l) t τ' x

/-- Bob's side of the cylinder. -/
def okB : Proto n → ℕ → List Bool → Cube n → Prop
  | _, 0, τ, _ => τ = []
  | leaf _, _ + 1, τ, _ => τ = []
  | alice _ l r, t + 1, τ, y =>
    match τ with
    | [] => False
    | c :: τ' => okB (if c then r else l) t τ' y
  | bob g l r, t + 1, τ, y =>
    match τ with
    | [] => False
    | c :: τ' => g y = c ∧ okB (if c then r else l) t τ' y

/-- **Rectangle property.** The cylinder of a transcript prefix is a product set. -/
theorem take_trans_eq_iff : ∀ (p : Proto n) (t : ℕ) (τ : List Bool) (x y : Cube n),
    (p.trans x y).take t = τ ↔ p.okA t τ x ∧ p.okB t τ y
  | p, 0, τ, x, y => by
    cases p <;> simp [okA, okB, eq_comm]
  | leaf _, t + 1, τ, x, y => by simp [okA, okB, trans, eq_comm]
  | alice f l r, t + 1, τ, x, y => by
    cases τ with
    | nil => simp [okA, okB, trans]
    | cons c τ' =>
      simp only [trans, List.take_succ_cons, List.cons.injEq, okA, okB, ite_trans]
      constructor
      · rintro ⟨h1, h2⟩
        subst h1
        have := (take_trans_eq_iff (if f x then r else l) t τ' x y).1 h2
        exact ⟨⟨rfl, this.1⟩, this.2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        subst h1
        exact ⟨rfl, (take_trans_eq_iff (if f x then r else l) t τ' x y).2 ⟨h2, h3⟩⟩
  | bob g l r, t + 1, τ, x, y => by
    cases τ with
    | nil => simp [okA, okB, trans]
    | cons c τ' =>
      simp only [trans, List.take_succ_cons, List.cons.injEq, okA, okB, ite_trans]
      constructor
      · rintro ⟨h1, h2⟩
        subst h1
        have := (take_trans_eq_iff (if g y then r else l) t τ' x y).1 h2
        exact ⟨this.1, ⟨rfl, this.2⟩⟩
      · rintro ⟨h1, ⟨h2, h3⟩⟩
        subst h2
        exact ⟨rfl, (take_trans_eq_iff (if g y then r else l) t τ' x y).2 ⟨h1, h3⟩⟩

/-- The leaves' preimages are product rectangles. -/
theorem leaf_rect (p : Proto n) (τ : List Bool) :
    ∃ SA SB : Finset (Cube n), ∀ x y, p.trans x y = τ ↔ x ∈ SA ∧ y ∈ SB := by
  classical
  refine ⟨univ.filter (p.okA p.depth τ), univ.filter (p.okB p.depth τ), fun x y => ?_⟩
  rw [← List.take_of_length_le (length_trans_le p x y)]
  simp [take_trans_eq_iff]

end Proto

/-! ## Part 2. The product space, XOR fibers, Fourier coefficients, `L_{1,k}` -/

/-- The input space `Ω = {±1}^n × {±1}^n` (Alice's `x`, Bob's `y`). -/
abbrev Omega (n : ℕ) := Cube n × Cube n

variable {n : ℕ}

lemma card_omega : ((univ : Finset (Omega n)).card : ℝ) = 2 ^ n * 2 ^ n := by
  rw [card_univ, Fintype.card_prod]; push_cast; rw [card_cube]

lemma card_univ_cube : ((univ : Finset (Cube n)).card : ℝ) = 2 ^ n := by
  rw [card_univ, card_cube]

/-- Independent uniform `x, y`. -/
def unif2 (n : ℕ) : FinProb (Omega n) where
  μ := fun _ => ((univ : Finset (Omega n)).card : ℝ)⁻¹
  pos := fun _ => by rw [card_omega]; positivity
  sum_one := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    rw [card_omega]; positivity

section Avg

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Expectation under `unif2` is the plain average over `Ω`. -/
theorem E_unif2 (F : Omega n → V) : E (unif2 n) F = vavg univ F := by
  simp only [E, unif2, vavg, Finset.smul_sum]

theorem avg_eq_vavg (f : Cube n → ℝ) : avg f = vavg univ f := by
  rw [avg_eq, vavg, card_univ_cube, smul_eq_mul, div_eq_inv_mul]

/-- **Average of a bilinear form over a product set factorizes.** -/
theorem vavg_prod_bilin {α β W U : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup U] [Module ℝ U] (b : V →ₗ[ℝ] W →ₗ[ℝ] U) (SA : Finset α) (SB : Finset β)
    (f : α → V) (g : β → W) :
    vavg (SA ×ˢ SB) (fun ω => b (f ω.1) (g ω.2)) = b (vavg SA f) (vavg SB g) := by
  have hR : b (vavg SA f) (vavg SB g) =
      ((SA.card : ℝ)⁻¹ * (SB.card : ℝ)⁻¹) • ∑ x ∈ SA, ∑ y ∈ SB, b (f x) (g y) := by
    rw [vavg, vavg, LinearMap.map_smul₂, map_smul, smul_smul]
    congr 1
    simp only [map_sum, LinearMap.sum_apply]
    exact Finset.sum_comm
  rw [hR, vavg, Finset.sum_product, card_product]
  congr 1
  push_cast
  rw [mul_inv]

/-- The average of a function of the first coordinate over a product set. -/
theorem vavg_prod_fst {α β : Type*} (SA : Finset α) {SB : Finset β} (hB : SB.Nonempty)
    (f : α → V) : vavg (SA ×ˢ SB) (fun ω => f ω.1) = vavg SA f := by
  simp only [vavg, Finset.sum_product, Finset.sum_const, card_product, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have : (SB.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  push_cast; field_simp

theorem vavg_prod_snd {α β : Type*} {SA : Finset α} (hA : SA.Nonempty) (SB : Finset β)
    (g : β → V) : vavg (SA ×ˢ SB) (fun ω => g ω.2) = vavg SB g := by
  simp only [vavg, Finset.sum_product, Finset.sum_const, card_product]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have : (SA.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  push_cast; field_simp

end Avg

/-- `E[f(x) g(y)] = E f · E g` for independent uniform `x, y`. -/
theorem E_unif2_mul (f g : Cube n → ℝ) :
    E (unif2 n) (fun ω => f ω.1 * g ω.2) = avg f * avg g := by
  rw [E_unif2, ← univ_product_univ, avg_eq_vavg, avg_eq_vavg]
  exact vavg_prod_bilin (LinearMap.mul ℝ ℝ) univ univ f g

/-- The coordinatewise product `x ⊙ y` in boolean coordinates (`sgn (x ⊙ y)_i = sgn x_i sgn y_i`). -/
def xp (x y : Cube n) : Cube n := fun i => (x i == y i)

lemma sgn_beq (a b : Bool) : sgn (a == b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

lemma chi_xp (S : Finset (Fin n)) (x y : Cube n) : chi S (xp x y) = chi S x * chi S y := by
  simp only [chi, xp, sgn_beq, Finset.prod_mul_distrib]

/-- The XOR fiber `{(x, y) : x ⊙ y = z}`. -/
def fiber (z : Cube n) : Finset (Omega n) := univ.filter (fun ω => xp ω.1 ω.2 = z)

lemma card_fiber_xp (z : Cube n) : (fiber z).card = 2 ^ n := by
  have hfib : fiber z = univ.image (fun x : Cube n => (x, fun i => (x i == z i))) := by
    ext ⟨x, y⟩
    simp only [fiber, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · rintro rfl
      refine ⟨x, rfl, ?_⟩
      funext i; simp only [xp]; cases x i <;> cases y i <;> rfl
    · rintro ⟨x', rfl, rfl⟩
      funext i; simp only [xp]; cases x' i <;> cases z i <;> rfl
  rw [hfib, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **XOR fiber** `h(z) = E[C(x, y) | x ⊙ y = z]` (average over the fiber, which has `2^n`
points by `card_fiber_xp`). -/
def hfib (C : Omega n → ℝ) (z : Cube n) : ℝ := vavg (fiber z) C

/-- Walsh–Fourier coefficient of `h`: `ĥ(S) = E_z[h(z) χ_S(z)]`. -/
def hhat (C : Omega n → ℝ) (S : Finset (Fin n)) : ℝ := avg (fun z => hfib C z * chi S z)

/-- The diagonal coefficient `E[C(x, y) χ_S(x) χ_S(y)]`. -/
def coef (C : Omega n → ℝ) (S : Finset (Fin n)) : ℝ :=
  E (unif2 n) (fun ω => C ω * (chi S ω.1 * chi S ω.2))

/-- **Paper, Section 1:** `ĥ(S) = E[C(x, y) χ_S(x) χ_S(y)]`. -/
theorem hhat_eq_coef (C : Omega n → ℝ) (S : Finset (Fin n)) : hhat C S = coef C S := by
  rw [hhat, coef, E_unif2, avg_eq_vavg]
  simp only [vavg, hfib, card_fiber_xp, smul_eq_mul]
  rw [card_univ_cube, card_omega]
  have key : ∑ z : Cube n, (∑ ω ∈ fiber z, C ω) * chi S z =
      ∑ ω : Omega n, C ω * (chi S ω.1 * chi S ω.2) := by
    rw [← Finset.sum_fiberwise univ (fun ω : Omega n => xp ω.1 ω.2)
      (fun ω => C ω * (chi S ω.1 * chi S ω.2))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [fiber, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [mem_filter] at hω
    rw [← hω.2, chi_xp]
  rw [← key, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  push_cast
  ring

/-- `L_{1,k} = Σ_{|S| = k} |ĥ(S)|`, written with the diagonal coefficients. -/
def L1k (C : Omega n → ℝ) (k : ℕ) : ℝ := ∑ S ∈ powersetCard k (univ : Finset (Fin n)), |coef C S|

theorem L1k_eq_hhat (C : Omega n → ℝ) (k : ℕ) :
    L1k C k = ∑ S ∈ powersetCard k (univ : Finset (Fin n)), |hhat C S| := by
  simp only [L1k, hhat_eq_coef]

theorem L1k_nonneg (C : Omega n → ℝ) (k : ℕ) : 0 ≤ L1k C k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Linearity of the coefficients in `C`. -/
theorem coef_mix {ι : Type*} (s : Finset ι) (w : ι → ℝ) (Cs : ι → Omega n → ℝ)
    (S : Finset (Fin n)) :
    coef (fun ω => ∑ j ∈ s, w j * Cs j ω) S = ∑ j ∈ s, w j * coef (Cs j) S := by
  simp only [coef]
  have : (fun ω => (∑ j ∈ s, w j * Cs j ω) * (chi S ω.1 * chi S ω.2)) =
      fun ω => ∑ j ∈ s, w j * (Cs j ω * (chi S ω.1 * chi S ω.2)) := by
    funext ω; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, E_sum]
  exact Finset.sum_congr rfl fun j _ => E_mul_left _ _ _

/-- **Convexity of `L_{1,k}` over mixtures:** some component has `L_{1,k}` at least that of the
mixture. -/
theorem L1k_mix_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hw1 : ∑ j ∈ s, w j = 1) (Cs : ι → Omega n → ℝ) (k : ℕ) :
    ∃ j ∈ s, L1k (fun ω => ∑ j ∈ s, w j * Cs j ω) k ≤ L1k (Cs j) k := by
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw1
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun j => L1k (Cs j) k) hs
  refine ⟨j, hj, ?_⟩
  calc L1k (fun ω => ∑ j ∈ s, w j * Cs j ω) k
      ≤ ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ i ∈ s, w i * |coef (Cs i) S| := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [coef_mix]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (hw i hi)]
    _ = ∑ i ∈ s, w i * L1k (Cs i) k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [L1k, Finset.mul_sum]
    _ ≤ ∑ i ∈ s, w i * L1k (Cs j) k :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (hw i hi)
    _ = L1k (Cs j) k := by rw [← Finset.sum_mul, hw1, one_mul]

/-- A randomized protocol: a finite mixture of deterministic protocols (public coins). -/
structure RProto (n : ℕ) (ι : Type) [Fintype ι] where
  w : ι → ℝ
  w_nonneg : ∀ j, 0 ≤ w j
  w_sum : ∑ j, w j = 1
  comp : ι → Proto n

namespace RProto

variable {ι : Type} [Fintype ι]

/-- Worst-case cost at most `d`: every component has depth `≤ d`. -/
def Cost (R : RProto n ι) (d : ℕ) : Prop := ∀ j, (R.comp j).depth ≤ d

/-- `C(x, y)` averaged over the coins. -/
def eval (R : RProto n ι) (ω : Omega n) : ℝ := ∑ j, R.w j * (R.comp j).eval ω.1 ω.2

/-- **Reduction to deterministic protocols** (Section 2, first sentence). -/
theorem L1k_le_comp (R : RProto n ι) (k : ℕ) :
    ∃ j, L1k R.eval k ≤ L1k (fun ω => (R.comp j).eval ω.1 ω.2) k := by
  obtain ⟨j, -, h⟩ := L1k_mix_le univ R.w (fun j _ => R.w_nonneg j) R.w_sum
    (fun j ω => (R.comp j).eval ω.1 ω.2) k
  exact ⟨j, h⟩

theorem abs_eval_le (R : RProto n ι) (ω : Omega n) : |R.eval ω| ≤ 1 := by
  unfold eval
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |R.w j * (R.comp j).eval ω.1 ω.2| = ∑ j, R.w j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, Proto.abs_eval, mul_one, abs_of_nonneg (R.w_nonneg j)]
    _ = 1 := R.w_sum
    _ ≤ 1 := le_rfl

end RProto

/-! ## Part 3. Trivial cases -/

lemma avg_chi_mul_chi_sq (S T : Finset (Fin n)) :
    E (unif2 n) (fun ω => (chi S ω.1 * chi S ω.2) * (chi T ω.1 * chi T ω.2)) =
      if S = T then 1 else 0 := by
  have : (fun ω : Omega n => (chi S ω.1 * chi S ω.2) * (chi T ω.1 * chi T ω.2)) =
      fun ω => (chi S ω.1 * chi T ω.1) * (chi S ω.2 * chi T ω.2) := by
    funext ω; ring
  rw [this, E_unif2_mul (fun x => chi S x * chi T x) (fun x => chi S x * chi T x),
    avg_chi_mul_chi]
  split_ifs <;> norm_num

/-- **`d = 0`:** a protocol of depth `0` is a constant, and `L_{1,k} = 0` for `k ≥ 1`. -/
theorem L1k_depth_zero (p : Proto n) (hp : p.depth = 0) {k : ℕ} (hk : 1 ≤ k) :
    L1k (fun ω => p.eval ω.1 ω.2) k = 0 := by
  cases p with
  | alice f l r => simp [Proto.depth] at hp
  | bob g l r => simp [Proto.depth] at hp
  | leaf b =>
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [mem_powersetCard] at hS
    have hne : S ≠ ∅ := by
      intro h; rw [h] at hS; simp at hS; omega
    have : coef (fun ω => (Proto.leaf b : Proto n).eval ω.1 ω.2) S = 0 := by
      simp only [coef, Proto.eval, Proto.out]
      rw [E_mul_left, E_unif2_mul, avg_chi, ite_eq_right hne]; ring
    rw [this, abs_zero]

/-- **Bessel inequality** for the orthonormal family `χ_S(x) χ_S(y)`. -/
theorem sum_coef_sq_le (C : Omega n → ℝ) (hC : ∀ ω, |C ω| ≤ 1) (T : Finset (Finset (Fin n))) :
    ∑ S ∈ T, coef C S ^ 2 ≤ 1 := by
  set φ : Finset (Fin n) → Omega n → ℝ := fun S ω => chi S ω.1 * chi S ω.2
  set G : Omega n → ℝ := fun ω => ∑ S ∈ T, coef C S * φ S ω
  have hCG : E (unif2 n) (fun ω => C ω * G ω) = ∑ S ∈ T, coef C S ^ 2 := by
    simp only [G, Finset.mul_sum]
    rw [E_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have : (fun ω => C ω * (coef C S * φ S ω)) = fun ω => coef C S * (C ω * φ S ω) := by
      funext ω; ring
    rw [this, E_mul_left]; simp only [coef, φ]; ring
  have hGG : E (unif2 n) (fun ω => G ω * G ω) = ∑ S ∈ T, coef C S ^ 2 := by
    simp only [G, Finset.sum_mul_sum]
    rw [E_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [E_sum]
    have : ∀ U, (fun ω => coef C S * φ S ω * (coef C U * φ U ω)) =
        fun ω => (coef C S * coef C U) * (φ S ω * φ U ω) := by
      intro U; funext ω; ring
    simp_rw [this, E_mul_left]
    simp only [φ, avg_chi_mul_chi_sq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [sq, *]
  have hCC : E (unif2 n) (fun ω => C ω * C ω) ≤ 1 := by
    refine E_le_const _ fun ω => ?_
    have := hC ω
    nlinarith [abs_nonneg (C ω), sq_abs (C ω)]
  have h0 : 0 ≤ E (unif2 n) (fun ω => (C ω - G ω) * (C ω - G ω)) :=
    E_nonneg _ fun ω => mul_self_nonneg _
  have hexp : E (unif2 n) (fun ω => (C ω - G ω) * (C ω - G ω)) =
      E (unif2 n) (fun ω => C ω * C ω) - 2 * E (unif2 n) (fun ω => C ω * G ω) +
        E (unif2 n) (fun ω => G ω * G ω) := by
    rw [← E_mul_left, ← E_sub, ← E_add]
    congr 1; funext ω; ring
  rw [hexp, hCG, hGG] at h0
  linarith

/-- Cauchy–Schwarz with Bessel: `L_{1,k} ≤ √C(n,k)` whenever `|C| ≤ 1`. -/
theorem L1k_le_sqrt_choose (C : Omega n → ℝ) (hC : ∀ ω, |C ω| ≤ 1) (k : ℕ) :
    L1k C k ≤ Real.sqrt (n.choose k) := by
  set T := powersetCard k (univ : Finset (Fin n))
  have hT : (T.card : ℝ) = n.choose k := by
    simp [T, card_powersetCard]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun S => |coef C S|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hb := sum_coef_sq_le C hC T
  rw [L1k, ← hT]
  apply Real.le_sqrt_of_sq_le
  calc (∑ S ∈ T, |coef C S|) ^ 2 ≤ T.card * ∑ S ∈ T, coef C S ^ 2 := hcs
    _ ≤ T.card * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = T.card := mul_one _

theorem sqrt_choose_le (n k : ℕ) : Real.sqrt (n.choose k) ≤ Real.sqrt ((n : ℝ) ^ k) :=
  Real.sqrt_le_sqrt (by exact_mod_cast Nat.choose_le_pow n k)

/-- `n^{k/2} ≤ d^{k-1}` for `k ≥ 2` and `n ≤ d` (the paper assumes `d > n`). -/
theorem sqrt_pow_le {n d k : ℕ} (hk : 2 ≤ k) (hnd : n ≤ d) :
    Real.sqrt ((n : ℝ) ^ k) ≤ (d : ℝ) ^ (k - 1) := by
  rw [Real.sqrt_le_left (by positivity)]
  rw [← pow_mul]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rw [Nat.cast_zero, zero_pow (by omega)]; positivity
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    calc (n : ℝ) ^ k ≤ (n : ℝ) ^ ((k - 1) * 2) := pow_le_pow_right₀ h1 (by omega)
      _ ≤ (d : ℝ) ^ ((k - 1) * 2) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnd) _

/-- **`d ≥ n`, `k ≥ 2`:** `L_{1,k} ≤ √C(n,k) ≤ n^{k/2} ≤ d^{k-1}`. -/
theorem L1k_le_of_large (C : Omega n → ℝ) (hC : ∀ ω, |C ω| ≤ 1) {k d : ℕ} (hk : 2 ≤ k)
    (hnd : n ≤ d) : L1k C k ≤ (d : ℝ) ^ (k - 1) :=
  (L1k_le_sqrt_choose C hC k).trans ((sqrt_choose_le n k).trans (sqrt_pow_le hk hnd))

/-- The same for randomized protocols of cost `d ≥ n`. -/
theorem RProto.L1k_le_large {ι : Type} [Fintype ι] (R : RProto n ι) {k d : ℕ} (hk : 2 ≤ k)
    (hnd : n ≤ d) : L1k R.eval k ≤ (d : ℝ) ^ (k - 1) :=
  L1k_le_of_large R.eval R.abs_eval_le hk hnd

/-- For a randomized protocol of cost `0`, `L_{1,k} = 0` for `k ≥ 1`. -/
theorem RProto.L1k_cost_zero {ι : Type} [Fintype ι] (R : RProto n ι) (hR : R.Cost 0) {k : ℕ}
    (hk : 1 ≤ k) : L1k R.eval k = 0 := by
  obtain ⟨j, hj⟩ := R.L1k_le_comp k
  rw [L1k_depth_zero (R.comp j) (Nat.le_zero.mp (hR j)) hk] at hj
  exact le_antisymm hj (L1k_nonneg _ _)

/-! ## Part 4. The random partition step -/

/-- The set `I_b = {i : b_i = true}` coded by `b ∈ {0,1}^n`. -/
def partI (b : Cube n) : Finset (Fin n) := univ.filter (fun i => b i = true)

/-- Product weight: each coordinate lies in `I` independently with probability `p`. -/
def pwt (p : ℝ) (b : Cube n) : ℝ := ∏ i, (if b i then p else 1 - p)

theorem sum_pwt (p : ℝ) : ∑ b : Cube n, pwt p b = 1 := by
  unfold pwt
  rw [sum_prod_cube (fun _ c => if c then p else 1 - p)]
  simp

theorem pwt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Cube n) : 0 ≤ pwt p b :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

lemma inter_partI_eq_singleton {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) (b : Cube n) :
    S ∩ partI b = {j} ↔ ∀ i ∈ S, b i = decide (i = j) := by
  constructor
  · intro h i hi
    have hmem : i ∈ S ∩ partI b ↔ i = j := by rw [h, mem_singleton]
    simp only [mem_inter, partI, mem_filter, mem_univ, true_and] at hmem
    by_cases hij : i = j
    · subst hij; simp only [decide_true]; exact (hmem.2 rfl).2
    · simp only [hij, decide_false]
      cases hb : b i
      · rfl
      · exact absurd (hmem.1 ⟨hi, hb⟩) hij
  · intro h
    ext i
    simp only [mem_inter, partI, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hi, hb⟩
      have := h i hi
      rw [hb] at this
      exact of_decide_eq_true this.symm
    · rintro rfl
      exact ⟨hj, by rw [h i hj]; simp⟩

/-- `1{|S ∩ I| = 1} = Σ_{j ∈ S} ∏_{i ∈ S} 1{b_i = [i = j]}`. -/
lemma ind_card_inter_one (S : Finset (Fin n)) (b : Cube n) :
    (if (S ∩ partI b).card = 1 then (1 : ℝ) else 0) =
      ∑ j ∈ S, ∏ i ∈ S, (if b i = decide (i = j) then (1 : ℝ) else 0) := by
  have h1 : ∀ j ∈ S, ∏ i ∈ S, (if b i = decide (i = j) then (1 : ℝ) else 0) =
      if S ∩ partI b = {j} then 1 else 0 := by
    intro j hj
    rw [Finset.prod_boole]
    by_cases hc : S ∩ partI b = {j}
    · rw [ite_eq_left hc, ite_eq_left ((inter_partI_eq_singleton hj b).1 hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc ((inter_partI_eq_singleton hj b).2 h))]
  rw [Finset.sum_congr rfl h1]
  by_cases h : (S ∩ partI b).card = 1
  · obtain ⟨a, ha⟩ := card_eq_one.1 h
    have haS : a ∈ S := (mem_inter.1 (ha ▸ mem_singleton_self a)).1
    rw [ite_eq_left h, ha]
    simp only [singleton_inj]
    rw [Finset.sum_ite_eq S a (fun _ => (1 : ℝ)), ite_eq_left haS]
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [ite_eq_right]
    intro hj; rw [hj, card_singleton] at h; exact h rfl

/-- `Pr(|S ∩ I| = 1) = |S| p (1-p)^{|S|-1}` when each coordinate is in `I` with probability `p`. -/
theorem sum_pwt_card_inter_one (p : ℝ) (S : Finset (Fin n)) :
    ∑ b : Cube n, pwt p b * (if (S ∩ partI b).card = 1 then (1 : ℝ) else 0) =
      S.card * (p * (1 - p) ^ (S.card - 1)) := by
  simp_rw [ind_card_inter_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  have inner : ∀ j ∈ S, ∑ b : Cube n, pwt p b *
      ∏ i ∈ S, (if b i = decide (i = j) then (1 : ℝ) else 0) = p * (1 - p) ^ (S.card - 1) := by
    intro j hj
    set g : Fin n → Bool → ℝ := fun i c => (if c then p else 1 - p) *
      (if i ∈ S then (if c = decide (i = j) then 1 else 0) else 1) with hg
    have hprod : ∀ b : Cube n, pwt p b *
        ∏ i ∈ S, (if b i = decide (i = j) then (1 : ℝ) else 0) = ∏ i, g i (b i) := by
      intro b
      rw [pwt, hg]
      simp only
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    simp_rw [hprod]
    rw [sum_prod_cube g]
    have hval : ∀ i, g i true + g i false = if i ∈ S then (if i = j then p else 1 - p) else 1 := by
      intro i
      simp only [hg]
      by_cases hij : i = j
      · subst hij; simp [hj]
      · by_cases hiS : i ∈ S <;> simp [hiS, hij]
    simp_rw [hval]
    rw [Finset.prod_ite_mem, Finset.univ_inter, ← Finset.mul_prod_erase S _ hj, ite_eq_left rfl]
    congr 1
    rw [Finset.prod_congr rfl (fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)), Finset.prod_const,
      card_erase_of_mem hj]
  rw [Finset.sum_congr rfl inner, Finset.sum_const, nsmul_eq_mul]

/-- **Paper, Section 2:** with `p = 1/k` and `|S| = k`, `Pr(|S ∩ I| = 1) = (1 - 1/k)^{k-1}`. -/
theorem prob_card_inter_one {k : ℕ} (hk : 1 ≤ k) {S : Finset (Fin n)} (hS : S.card = k) :
    ∑ b : Cube n, pwt (1 / k) b * (if (S ∩ partI b).card = 1 then (1 : ℝ) else 0) =
      (1 - 1 / k) ^ (k - 1) := by
  rw [sum_pwt_card_inter_one, hS]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp

/-- `(1 - 1/k)^{k-1} ≥ e^{-1}` for every `k ≥ 1`. -/
theorem exp_neg_one_le {k : ℕ} (hk : 1 ≤ k) : Real.exp (-1) ≤ (1 - 1 / (k : ℝ)) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    simp only [zero_add, Nat.sub_self, pow_zero]
    rw [Real.exp_le_one_iff]; norm_num
  · have hm : (0 : ℝ) < m := by exact_mod_cast h
    have h1 : (1 - 1 / ((m + 1 : ℕ) : ℝ)) = (1 + 1 / (m : ℝ))⁻¹ := by
      push_cast; field_simp; ring
    rw [h1, Nat.add_sub_cancel, inv_pow, Real.exp_neg]
    apply inv_anti₀ (by positivity)
    calc (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (1 / m) ^ m := by
          apply pow_le_pow_left₀ (by positivity)
          have := Real.add_one_le_exp (1 / (m : ℝ)); linarith
      _ = Real.exp 1 := by
          rw [← Real.exp_natCast_mul]; congr 1; field_simp

theorem quarter_lt_exp_neg_one : (1 : ℝ) / 4 < Real.exp (-1) := by
  rw [Real.exp_neg, one_div]
  apply inv_strictAnti₀ (Real.exp_pos 1)
  have := Real.exp_one_lt_d9
  linarith

/-- The restricted signed sum `Σ_{|S| = k, |S ∩ I| = 1} η_S ĥ(S)`. -/
def RS (C : Omega n → ℝ) (η : Finset (Fin n) → ℝ) (I : Finset (Fin n)) (k : ℕ) : ℝ :=
  ∑ S ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun S => (S ∩ I).card = 1),
    η S * coef C S

/-- The sign vector attaining `L_{1,k}`. -/
def etaOpt (C : Omega n → ℝ) (S : Finset (Fin n)) : ℝ := if 0 ≤ coef C S then 1 else -1

theorem etaOpt_mul (C : Omega n → ℝ) (S : Finset (Fin n)) : etaOpt C S * coef C S = |coef C S| := by
  unfold etaOpt
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

theorem abs_etaOpt_le (C : Omega n → ℝ) (S : Finset (Fin n)) : |etaOpt C S| ≤ 1 := by
  unfold etaOpt; split_ifs <;> norm_num

/-- Averaging the restricted sum over the random partition. -/
theorem sum_pwt_RS (C : Omega n → ℝ) (η : Finset (Fin n) → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ b : Cube n, pwt (1 / k) b * RS C η (partI b) k =
      (1 - 1 / (k : ℝ)) ^ (k - 1) *
        ∑ S ∈ powersetCard k (univ : Finset (Fin n)), η S * coef C S := by
  simp only [RS, Finset.sum_filter]
  have : ∀ b : Cube n, pwt (1 / k) b * (∑ S ∈ powersetCard k (univ : Finset (Fin n)),
      if (S ∩ partI b).card = 1 then η S * coef C S else 0) =
      ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
        (η S * coef C S) * (pwt (1 / k) b * (if (S ∩ partI b).card = 1 then 1 else 0)) := by
    intro b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [← Finset.mul_sum, prob_card_inter_one hk (mem_powersetCard.1 hS).2]
  ring

/-- **Paper, Section 2, random partition step.** There is a fixed partition `(I, [n] \ I)` whose
restricted signed sum (with the optimal signs) is at least `L_{1,k}(h)/4`. -/
theorem exists_partition (C : Omega n → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ I : Finset (Fin n), L1k C k / 4 ≤ RS C (etaOpt C) I k := by
  obtain ⟨b, -, hb⟩ := (univ : Finset (Cube n)).exists_max_image
    (fun b => RS C (etaOpt C) (partI b) k) univ_nonempty
  refine ⟨partI b, ?_⟩
  have hp0 : (0 : ℝ) ≤ 1 / k := by positivity
  have hp1 : (1 : ℝ) / k ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (by omega : 0 < k))]; exact_mod_cast hk
  have havg := sum_pwt_RS C (etaOpt C) hk
  simp only [etaOpt_mul] at havg
  rw [← L1k] at havg
  have hle : ∑ b' : Cube n, pwt (1 / k) b' * RS C (etaOpt C) (partI b') k ≤
      RS C (etaOpt C) (partI b) k := by
    calc ∑ b' : Cube n, pwt (1 / k) b' * RS C (etaOpt C) (partI b') k
        ≤ ∑ b' : Cube n, pwt (1 / k) b' * RS C (etaOpt C) (partI b) k :=
          Finset.sum_le_sum fun b' _ =>
            mul_le_mul_of_nonneg_left (hb b' (mem_univ _)) (pwt_nonneg hp0 hp1 b')
      _ = RS C (etaOpt C) (partI b) k := by rw [← Finset.sum_mul, sum_pwt, one_mul]
  have hq := (quarter_lt_exp_neg_one.trans_le (exp_neg_one_le hk)).le
  have hL := L1k_nonneg C k
  nlinarith

/-- The same, stated with `|·|`, as in the paper. -/
theorem exists_partition_abs (C : Omega n → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ I : Finset (Fin n), L1k C k / 4 ≤ |RS C (etaOpt C) I k| := by
  obtain ⟨I, hI⟩ := exists_partition C hk
  exact ⟨I, hI.trans (le_abs_self _)⟩

/-! ## Part 5. The vectors `A`, `D` and the kernel `K` -/

section Kernel

open XorFG.Potential XorFG.Contraction

variable (I : Finset (Fin n)) (k : ℕ) (J0 : Finset (Fin n)) (s : ℝ)

lemma Avec_apply (x : Cube n) (i : Fin n) : Avec I x i = if i ∈ I then sgn (x i) else 0 := rfl

lemma Dvec_apply (x : Cube n) (S : DIdx n k J0) : Dvec k J0 s x S = chi S.1 x / s := rfl

/-- The matrix `A(x) D(x)ᵀ` (rows indexed by `Fin n`, zero outside `I`). -/
def ADmat (x : Cube n) : Matrix (Fin n) (DIdx n k J0) ℝ :=
  Matrix.of fun i S => Avec I x i * Dvec k J0 s x S

/-- The sign matrix `η_{{i} ∪ S}`. -/
def etaMat (η : Finset (Fin n) → ℝ) : Matrix (Fin n) (DIdx n k J0) ℝ :=
  Matrix.of fun i S => η (insert i S.1)

/-- `K(x, y) = ⟪A(x) D(x)ᵀ, J_η(A(y) D(y)ᵀ)⟫`. -/
def Kfun (η : Finset (Fin n) → ℝ) (ω : Omega n) : ℝ :=
  frobInner (ADmat I k J0 s ω.1) (J (etaMat k J0 η) (ADmat I k J0 s ω.2))

variable {I k J0 s}

lemma not_mem_of_disj (hIJ : Disjoint I J0) {i : Fin n} (hi : i ∈ I) (S : DIdx n k J0) :
    i ∉ S.1 := fun h => Finset.disjoint_left.mp hIJ hi (S.2.1 h)

/-- Expansion of `K` into characters. -/
theorem Kfun_eq (hIJ : Disjoint I J0) (η : Finset (Fin n) → ℝ) (ω : Omega n) :
    Kfun I k J0 s η ω = ∑ i ∈ I, ∑ S : DIdx n k J0,
      η (insert i S.1) * (chi (insert i S.1) ω.1 * chi (insert i S.1) ω.2) / s ^ 2 := by
  unfold Kfun frobInner
  rw [← Finset.sum_subset (subset_univ I)]
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun S _ => ?_
    simp only [ADmat, etaMat, J_apply, Matrix.of_apply, Avec_apply, Dvec_apply, ite_eq_left hi,
      chi_insert (not_mem_of_disj hIJ hi S)]
    field_simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun S _ => ?_
    simp [ADmat, Avec_apply, hi]

/-- `E[C K] = s^{-2} Σ_{i ∈ I} Σ_S η ĥ({i} ∪ S)`. -/
theorem E_C_Kfun (hIJ : Disjoint I J0) (η : Finset (Fin n) → ℝ) (C : Omega n → ℝ) :
    E (unif2 n) (fun ω => C ω * Kfun I k J0 s η ω) =
      ∑ i ∈ I, ∑ S : DIdx n k J0, η (insert i S.1) * coef C (insert i S.1) / s ^ 2 := by
  simp_rw [Kfun_eq hIJ, Finset.mul_sum]
  rw [E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [E_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have : (fun ω => C ω * (η (insert i S.1) * (chi (insert i S.1) ω.1 * chi (insert i S.1) ω.2) /
      s ^ 2)) = fun ω => (η (insert i S.1) / s ^ 2) *
        (C ω * (chi (insert i S.1) ω.1 * chi (insert i S.1) ω.2)) := by
    funext ω; ring
  rw [this, E_mul_left, coef]; ring

/-- Reindexing `(i, S) ↦ {i} ∪ S` onto the `k`-sets meeting `I` once, for `J₀ = [n] \ I`. -/
theorem sum_insert_reindex (hJ : J0 = univ \ I) (hk : 1 ≤ k) (f : Finset (Fin n) → ℝ) :
    ∑ i ∈ I, ∑ S : DIdx n k J0, f (insert i S.1) =
      ∑ S ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun S => (S ∩ I).card = 1), f S := by
  have hIJ : Disjoint I J0 := by rw [hJ]; exact disjoint_sdiff
  rw [← Finset.sum_product' (f := fun i (S : DIdx n k J0) => f (insert i S.1))]
  refine Finset.sum_bij (fun q _ => insert q.1 q.2.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, S⟩ hq
    have hi : i ∈ I := (mem_product.1 hq).1
    have hiS := not_mem_of_disj hIJ hi S
    have hSI : S.1 ∩ I = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty]
      exact Finset.disjoint_of_subset_left S.2.1 hIJ.symm
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [card_insert_of_notMem hiS, S.2.2]; omega
    · rw [Finset.insert_inter_of_mem hi, hSI]; rfl
  · rintro ⟨i₁, S₁⟩ h₁ ⟨i₂, S₂⟩ h₂ h
    have hi₁ : i₁ ∈ I := (mem_product.1 h₁).1
    have hi₂ : i₂ ∈ I := (mem_product.1 h₂).1
    have hSI : ∀ S : DIdx n k J0, S.1 ∩ I = ∅ := fun S => by
      rw [← Finset.disjoint_iff_inter_eq_empty]
      exact Finset.disjoint_of_subset_left S.2.1 hIJ.symm
    simp only at h
    have hii : i₁ = i₂ := by
      have := congrArg (· ∩ I) h
      simp only [Finset.insert_inter_of_mem hi₁, Finset.insert_inter_of_mem hi₂, hSI] at this
      exact singleton_injective this
    subst hii
    have := congrArg (fun T => T.erase i₁) h
    simp only [erase_insert (not_mem_of_disj hIJ hi₁ S₁),
      erase_insert (not_mem_of_disj hIJ hi₁ S₂)] at this
    exact Prod.ext rfl (Subtype.ext this)
  · intro S hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS
    obtain ⟨a, ha⟩ := card_eq_one.1 hS.2
    have haSI : a ∈ S ∩ I := ha ▸ mem_singleton_self a
    have haS : a ∈ S := (mem_inter.1 haSI).1
    have haI : a ∈ I := (mem_inter.1 haSI).2
    have hsub : S.erase a ⊆ J0 := by
      intro x hx
      rw [hJ, mem_sdiff]
      refine ⟨mem_univ _, fun hxI => ?_⟩
      have : x ∈ S ∩ I := mem_inter.2 ⟨mem_of_mem_erase hx, hxI⟩
      rw [ha, mem_singleton] at this
      exact (ne_of_mem_erase hx) this
    have hcard : (S.erase a).card = k - 1 := by rw [card_erase_of_mem haS, hS.1]
    exact ⟨(a, ⟨S.erase a, hsub, hcard⟩), mem_product.2 ⟨haI, mem_univ _⟩, insert_erase haS⟩

/-- **Paper, Section 2:** the restricted signed sum equals `s² E[C K]` (any `k ≥ 1`,
`J₀ = [n] \ I`, `s ≠ 0`). -/
theorem RS_eq_E_C_Kfun (hJ : J0 = univ \ I) (hk : 1 ≤ k) (hs : s ≠ 0)
    (η : Finset (Fin n) → ℝ) (C : Omega n → ℝ) :
    RS C η I k = s ^ 2 * E (unif2 n) (fun ω => C ω * Kfun I k J0 s η ω) := by
  have hIJ : Disjoint I J0 := by rw [hJ]; exact disjoint_sdiff
  rw [E_C_Kfun hIJ, RS, ← sum_insert_reindex hJ hk (fun S => η S * coef C S), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  field_simp

/-- `|K| ≤ |I| · #D / s²` for signs `|η| ≤ 1`. -/
theorem abs_Kfun_le (hIJ : Disjoint I J0) {η : Finset (Fin n) → ℝ} (hη : ∀ S, |η S| ≤ 1)
    (ω : Omega n) :
    |Kfun I k J0 s η ω| ≤ I.card * Fintype.card (DIdx n k J0) / s ^ 2 := by
  rw [Kfun_eq hIJ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i S, |η (insert i S) * (chi (insert i S) ω.1 * chi (insert i S) ω.2) / s ^ 2|
      ≤ 1 / s ^ 2 := by
    intro i S
    rw [abs_div, abs_mul, abs_mul, abs_chi, abs_chi, abs_of_nonneg (sq_nonneg s)]
    gcongr
    simpa using hη (insert i S)
  calc ∑ i ∈ I, |∑ S : DIdx n k J0, η (insert i S.1) * (chi (insert i S.1) ω.1 *
          chi (insert i S.1) ω.2) / s ^ 2|
      ≤ ∑ i ∈ I, ∑ S : DIdx n k J0, (1 / s ^ 2) :=
        Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun S _ => hterm i S.1)
    _ = I.card * Fintype.card (DIdx n k J0) / s ^ 2 := by
        simp only [Finset.sum_const, card_univ, nsmul_eq_mul]; ring

/-- The number of coordinates of `D` is `C(|J₀|, k-1)`. -/
theorem card_DIdx : Fintype.card (DIdx n k J0) = J0.card.choose (k - 1) := by
  rw [Fintype.card_subtype, ← card_powersetCard]
  congr 1
  ext S
  simp [mem_powersetCard]

/-- **Paper, Section 2:** `|K| ≤ R⁴` when `|I| < R`, `C(|J₀|, k-1) < R` and `s ≥ 1`. -/
theorem abs_Kfun_le_R4 (hIJ : Disjoint I J0) {η : Finset (Fin n) → ℝ} (hη : ∀ S, |η S| ≤ 1)
    (hs : 1 ≤ s) {R : ℝ} (hI : (I.card : ℝ) < R) (hD : (J0.card.choose (k - 1) : ℝ) < R)
    (ω : Omega n) : |Kfun I k J0 s η ω| ≤ R ^ 4 := by
  refine (abs_Kfun_le hIJ hη ω).trans ?_
  rw [card_DIdx]
  set a : ℝ := ((I.card : ℕ) : ℝ) with ha_def
  set c : ℝ := ((J0.card.choose (k - 1) : ℕ) : ℝ) with hc_def
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
  have h1 : a * c / s ^ 2 ≤ a * c := div_le_self (mul_nonneg ha hc) hs2
  refine h1.trans ?_
  by_cases h0 : a * c = 0
  · rw [h0]; have : 0 < R := ha.trans_lt hI; positivity
  · have ha1 : 1 ≤ a := by
      have : a ≠ 0 := fun h => h0 (by rw [h, zero_mul])
      have h' : (I.card) ≠ 0 := by rw [ha_def] at this; exact_mod_cast this
      rw [ha_def]; exact_mod_cast Nat.one_le_iff_ne_zero.2 h'
    have hR : 1 ≤ R := ha1.trans hI.le
    calc a * c ≤ R * R := mul_le_mul hI.le hD.le hc (by linarith)
      _ = R ^ 2 := by ring
      _ ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)

/-- Dimension count of eq (params): with `1 ≤ n < 2^ℓ` and `R = 2^{kℓ}`, `|I| < R` and
`C(|J₀|, k-1) < R`. -/
theorem dims_lt_R (hn : 1 ≤ n) {ℓ : ℕ} (hℓ : n < 2 ^ ℓ) (hk : 1 ≤ k) :
    I.card < 2 ^ (k * ℓ) ∧ J0.card.choose (k - 1) < 2 ^ (k * ℓ) := by
  have hℓ1 : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · subst h; simp at hℓ; omega
    · exact h
  have hIn : I.card ≤ n := by simpa using card_le_univ I
  have hJn : J0.card ≤ n := by simpa using card_le_univ J0
  refine ⟨lt_of_le_of_lt hIn (lt_of_lt_of_le hℓ
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left ℓ (by omega)))), ?_⟩
  calc J0.card.choose (k - 1) ≤ J0.card ^ (k - 1) := Nat.choose_le_pow _ _
    _ ≤ (2 ^ ℓ) ^ (k - 1) := Nat.pow_le_pow_left (hJn.trans hℓ.le) _
    _ = 2 ^ (ℓ * (k - 1)) := by rw [← pow_mul]
    _ < 2 ^ (k * ℓ) := Nat.pow_lt_pow_right (by norm_num) (by
        have : ℓ * (k - 1) + ℓ = k * ℓ := by
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          simp; ring
        omega)

/-- **Paper, Section 2, `|K| ≤ R⁴` at the parameters:** `R = 2^{kℓ}` with `1 ≤ n < 2^ℓ`,
`s ≥ 1`, signs `|η| ≤ 1`, `I ∩ J₀ = ∅`. -/
theorem abs_Kfun_le_params (hIJ : Disjoint I J0) {η : Finset (Fin n) → ℝ} (hη : ∀ S, |η S| ≤ 1)
    (hs : 1 ≤ s) (hn : 1 ≤ n) {ℓ : ℕ} (hℓ : n < 2 ^ ℓ) (hk : 1 ≤ k) (ω : Omega n) :
    |Kfun I k J0 s η ω| ≤ ((2 : ℝ) ^ (k * ℓ)) ^ 4 := by
  obtain ⟨h1, h2⟩ := dims_lt_R (I := I) (J0 := J0) hn hℓ hk
  refine abs_Kfun_le_R4 hIJ hη hs ?_ ?_ ω
  · exact_mod_cast h1
  · exact_mod_cast h2

end Kernel

/-! ## Part 6. Rectangle filtrations and the martingale `Z` -/

section Rect

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Conditional expectation under the uniform law is the plain average over the atom. -/
theorem condE_unif2 (π : Omega n → ℕ) (f : Omega n → V) (ω : Omega n) :
    condE (unif2 n) π f ω = vavg (atom π ω) f := by
  simp only [condE, mass, unif2, vavg, Finset.sum_const, nsmul_eq_mul, ← Finset.smul_sum,
    smul_smul]
  congr 1
  have h1 : ((univ : Finset (Omega n)).card : ℝ) ≠ 0 := by rw [card_omega]; positivity
  have h2 : ((atom π ω).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.2 ⟨ω, self_mem_atom π ω⟩).ne'
  field_simp

/-- Alice's side of the atom of `ω`. -/
def sideA (π : Omega n → ℕ) (ω : Omega n) : Finset (Cube n) := (atom π ω).image Prod.fst

/-- Bob's side of the atom of `ω`. -/
def sideB (π : Omega n → ℕ) (ω : Omega n) : Finset (Cube n) := (atom π ω).image Prod.snd

/-- Every atom of `π` is the product rectangle of its two sides. -/
def IsRect (π : Omega n → ℕ) : Prop := ∀ ω, atom π ω = sideA π ω ×ˢ sideB π ω

/-- A filtration of `Ω = Cube n × Cube n` all of whose atoms are product rectangles. -/
def RectFilt (F : Filt (Omega n)) : Prop := ∀ t, IsRect (F.σ t)

theorem sideA_nonempty (π : Omega n → ℕ) (ω : Omega n) : (sideA π ω).Nonempty :=
  ⟨ω.1, mem_image_of_mem _ (self_mem_atom π ω)⟩

theorem sideB_nonempty (π : Omega n → ℕ) (ω : Omega n) : (sideB π ω).Nonempty :=
  ⟨ω.2, mem_image_of_mem _ (self_mem_atom π ω)⟩

theorem fst_mem_sideA (π : Omega n → ℕ) (ω : Omega n) : ω.1 ∈ sideA π ω :=
  mem_image_of_mem _ (self_mem_atom π ω)

theorem snd_mem_sideB (π : Omega n → ℕ) (ω : Omega n) : ω.2 ∈ sideB π ω :=
  mem_image_of_mem _ (self_mem_atom π ω)

/-- If every atom is some product set, then `IsRect`. -/
theorem isRect_of_prod {π : Omega n → ℕ}
    (h : ∀ ω, ∃ SA SB : Finset (Cube n), atom π ω = SA ×ˢ SB) : IsRect π := by
  intro ω
  obtain ⟨SA, SB, hω⟩ := h ω
  have hne : (SA ×ˢ SB).Nonempty := hω ▸ ⟨ω, self_mem_atom π ω⟩
  rw [sideA, sideB, hω, product_image_fst (nonempty_product.1 hne).2,
    product_image_snd (nonempty_product.1 hne).1]

/-- Sampling a rectangle filtration along a monotone time change keeps it a rectangle filtration. -/
theorem RectFilt.sample {F : Filt (Omega n)} (hF : RectFilt F) (g : ℕ → ℕ) (hg : Monotone g) :
    RectFilt (F.sample g hg) := fun t => hF (g t)

/-- **Independent uniform marginals on a rectangle**: conditional expectation of a bilinear
expression `b(f(x), g(y))` factorizes. -/
theorem condE_rect_bilin {W U : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup U]
    [Module ℝ U] {π : Omega n → ℕ} (hπ : IsRect π) (b : V →ₗ[ℝ] W →ₗ[ℝ] U)
    (f : Cube n → V) (g : Cube n → W) (ω : Omega n) :
    condE (unif2 n) π (fun ω => b (f ω.1) (g ω.2)) ω =
      b (vavg (sideA π ω) f) (vavg (sideB π ω) g) := by
  rw [condE_unif2, hπ ω]
  exact vavg_prod_bilin b _ _ f g

/-- `E[f(x) | atom]` is Alice's average. -/
theorem condE_rect_fst {π : Omega n → ℕ} (hπ : IsRect π) (f : Cube n → V) (ω : Omega n) :
    condE (unif2 n) π (fun ω => f ω.1) ω = vavg (sideA π ω) f := by
  rw [condE_unif2, hπ ω]
  exact vavg_prod_fst _ (sideB_nonempty π ω) f

/-- `E[g(y) | atom]` is Bob's average. -/
theorem condE_rect_snd {π : Omega n → ℕ} (hπ : IsRect π) (g : Cube n → V) (ω : Omega n) :
    condE (unif2 n) π (fun ω => g ω.2) ω = vavg (sideB π ω) g := by
  rw [condE_unif2, hπ ω]
  exact vavg_prod_snd (sideA_nonempty π ω) _ g

/-- Doob martingale: `t ↦ E[f | F_t]` is a martingale for any filtration. -/
theorem isMart_condE {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (F : Filt Ω) (f : Ω → V) :
    IsMart P F (fun t => condE P (F.σ t) f) :=
  ⟨fun t => condE_meas P (F.σ t) f,
    fun t => condE_condE P (F.refines_of_le (Nat.le_succ t)) f⟩

end Rect

section KernelRect

open XorFG.Potential XorFG.Contraction

variable {I : Finset (Fin n)} {k : ℕ} {J0 : Finset (Fin n)} {s : ℝ}

/-- The bilinear form `(M, N) ↦ ⟪M, J_η N⟫`. -/
def frobJ {p q : Type*} [Fintype p] [Fintype q] (η : Matrix p q ℝ) :
    Matrix p q ℝ →ₗ[ℝ] Matrix p q ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun M N => frobInner M (J η N))
    (fun M₁ M₂ N => by
      simp only [frobInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c M N => by
      simp only [frobInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun M N₁ N₂ => by
      simp only [frobInner, J_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c M N => by
      simp only [frobInner, J_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

theorem Kfun_eq_frobJ (η : Finset (Fin n) → ℝ) (ω : Omega n) :
    Kfun I k J0 s η ω = frobJ (etaMat k J0 η) (ADmat I k J0 s ω.1) (ADmat I k J0 s ω.2) := rfl

/-- `U = E[A Dᵀ | Alice's side of the atom]`. -/
def Umat (I : Finset (Fin n)) (k : ℕ) (J0 : Finset (Fin n)) (s : ℝ) (π : Omega n → ℕ)
    (ω : Omega n) : Matrix (Fin n) (DIdx n k J0) ℝ :=
  vavg (sideA π ω) (ADmat I k J0 s)

/-- `V = E[A Dᵀ | Bob's side of the atom]` (Bob's input `y`). -/
def Vmat (I : Finset (Fin n)) (k : ℕ) (J0 : Finset (Fin n)) (s : ℝ) (π : Omega n → ℕ)
    (ω : Omega n) : Matrix (Fin n) (DIdx n k J0) ℝ :=
  vavg (sideB π ω) (ADmat I k J0 s)

theorem Umat_eq_condE {π : Omega n → ℕ} (hπ : IsRect π) (ω : Omega n) :
    Umat I k J0 s π ω = condE (unif2 n) π (fun ω => ADmat I k J0 s ω.1) ω :=
  (condE_rect_fst hπ _ ω).symm

theorem Vmat_eq_condE {π : Omega n → ℕ} (hπ : IsRect π) (ω : Omega n) :
    Vmat I k J0 s π ω = condE (unif2 n) π (fun ω => ADmat I k J0 s ω.2) ω :=
  (condE_rect_snd hπ _ ω).symm

/-- **eq (Z-mart), first part:** on a rectangle atom, `E[K | atom] = ⟪U, J_η V⟫`. -/
theorem condE_Kfun_rect {π : Omega n → ℕ} (hπ : IsRect π) (η : Finset (Fin n) → ℝ)
    (ω : Omega n) :
    condE (unif2 n) π (Kfun I k J0 s η) ω =
      frobInner (Umat I k J0 s π ω) (J (etaMat k J0 η) (Vmat I k J0 s π ω)) :=
  condE_rect_bilin hπ (frobJ (etaMat k J0 η)) _ _ ω

/-- The process `Z_t = E[K | F_t]`. -/
def Zproc (I : Finset (Fin n)) (k : ℕ) (J0 : Finset (Fin n)) (s : ℝ) (η : Finset (Fin n) → ℝ)
    (F : Filt (Omega n)) (t : ℕ) : Omega n → ℝ :=
  condE (unif2 n) (F.σ t) (Kfun I k J0 s η)

/-- **eq (Z-mart):** `Z` is a martingale, and on a rectangle filtration
`Z_t = ⟪U_t, J_η V_t⟫`. -/
theorem Zproc_isMart (η : Finset (Fin n) → ℝ) (F : Filt (Omega n)) :
    IsMart (unif2 n) F (Zproc I k J0 s η F) :=
  isMart_condE (unif2 n) F _

theorem Zproc_eq_UV {F : Filt (Omega n)} (hF : RectFilt F) (η : Finset (Fin n) → ℝ) (t : ℕ)
    (ω : Omega n) :
    Zproc I k J0 s η F t ω =
      frobInner (Umat I k J0 s (F.σ t) ω) (J (etaMat k J0 η) (Vmat I k J0 s (F.σ t) ω)) :=
  condE_Kfun_rect (hF t) η ω

lemma vavg_mat_apply {α p q : Type*} (S : Finset α) (M : α → Matrix p q ℝ) (i : p) (j : q) :
    vavg S M i j = vavg S (fun x => M x i j) := by
  simp [vavg, Matrix.smul_apply, Matrix.sum_apply]

/-- `E[A Dᵀ] = 0` when `I ∩ J₀ = ∅` (`E[x_i χ_S(x)] = 0` for `i ∉ S`). -/
theorem vavg_univ_ADmat (hIJ : Disjoint I J0) :
    vavg (univ : Finset (Cube n)) (ADmat I k J0 s) = 0 := by
  ext i S
  rw [vavg_mat_apply, Matrix.zero_apply, ← avg_eq_vavg]
  simp only [ADmat, Matrix.of_apply, Avec_apply, Dvec_apply]
  by_cases hi : i ∈ I
  · simp only [ite_eq_left hi]
    have : (fun x : Cube n => sgn (x i) * (chi S.1 x / s)) =
        fun x => (1 / s) * chi (insert i S.1) x := by
      funext x; rw [chi_insert (not_mem_of_disj hIJ hi S)]; ring
    rw [this, avg_mul_left, avg_chi, ite_eq_right (Finset.insert_nonempty _ _).ne_empty, mul_zero]
  · simp only [ite_eq_right hi, zero_mul, avg_const]

/-- **eq (Z-mart), `Z₀ = 0`:** if `F₀` is trivial and `I ∩ J₀ = ∅`, then `Z₀ = 0`. -/
theorem Zproc_zero (hIJ : Disjoint I J0) (η : Finset (Fin n) → ℝ) {F : Filt (Omega n)}
    (h0 : ∀ ω ω', F.σ 0 ω = F.σ 0 ω') : Zproc I k J0 s η F 0 = 0 := by
  funext ω
  have hatom : atom (F.σ 0) ω = univ ×ˢ univ := by
    rw [univ_product_univ]; ext ω'; simp [mem_atom, h0 ω' ω]
  rw [Zproc, condE_unif2, hatom, Pi.zero_apply]
  show vavg (univ ×ˢ univ) (fun ω => frobJ (etaMat k J0 η) (ADmat I k J0 s ω.1)
    (ADmat I k J0 s ω.2)) = 0
  rw [vavg_prod_bilin, vavg_univ_ADmat hIJ, map_zero]

end KernelRect

/-! ### The transcript filtration of a protocol -/

namespace Proto

/-- The transcript filtration: `F_t` is generated by the first `t` bits sent. -/
def transFilt (p : Proto n) : Filt (Omega n) where
  σ t ω := Encodable.encode ((p.trans ω.1 ω.2).take t)
  refines t ω ω' h := by
    have h' := Encodable.encode_injective h
    have := congrArg (List.take t) h'
    simp only [List.take_take, min_eq_left (Nat.le_succ t)] at this
    rw [this]

open Classical in
/-- Alice's side of the cylinder of the prefix `τ` of length `t`. -/
def rectA (p : Proto n) (t : ℕ) (τ : List Bool) : Finset (Cube n) := univ.filter (p.okA t τ)

open Classical in
/-- Bob's side of the cylinder of the prefix `τ` of length `t`. -/
def rectB (p : Proto n) (t : ℕ) (τ : List Bool) : Finset (Cube n) := univ.filter (p.okB t τ)

theorem transFilt_atom (p : Proto n) (t : ℕ) (ω : Omega n) :
    atom ((transFilt p).σ t) ω = p.rectA t ((p.trans ω.1 ω.2).take t) ×ˢ
      p.rectB t ((p.trans ω.1 ω.2).take t) := by
  ext ⟨x, y⟩
  simp only [mem_atom, transFilt, mem_product, rectA, rectB, mem_filter, mem_univ, true_and]
  rw [Encodable.encode_inj, take_trans_eq_iff]

/-- **The transcript filtration is a rectangle filtration.** -/
theorem transFilt_rect (p : Proto n) : RectFilt (transFilt p) := fun t =>
  isRect_of_prod fun ω => ⟨_, _, transFilt_atom p t ω⟩

/-- `F_0` is trivial. -/
theorem transFilt_root (p : Proto n) (ω ω' : Omega n) :
    (transFilt p).σ 0 ω = (transFilt p).σ 0 ω' := by
  simp [transFilt]

/-- The output is `F_t`-measurable once `t ≥ depth`. -/
theorem eval_meas (p : Proto n) {t : ℕ} (ht : p.depth ≤ t) :
    Meas ((transFilt p).σ t) (fun ω : Omega n => p.eval ω.1 ω.2) := by
  intro ω ω' h
  have h' := Encodable.encode_injective h
  rw [List.take_of_length_le ((length_trans_le p _ _).trans ht),
    List.take_of_length_le ((length_trans_le p _ _).trans ht)] at h'
  simp only [eval, out_eq_of_trans_eq p h']

end Proto

/-- **Section 2, assembled for the transcript filtration of a deterministic protocol:**
`Z_t = E[K | F_t] = ⟪U_t, J_η V_t⟫` is a martingale with `Z₀ = 0`, and
`Z_d = E[K | F_d]` satisfies `E[C · Z_d] = E[C K]`. -/
theorem transcript_Z (p : Proto n) {I J0 : Finset (Fin n)} {k : ℕ} {s : ℝ}
    (hIJ : Disjoint I J0) (η : Finset (Fin n) → ℝ) :
    IsMart (unif2 n) p.transFilt (Zproc I k J0 s η p.transFilt) ∧
    Zproc I k J0 s η p.transFilt 0 = 0 ∧
    (∀ t ω, Zproc I k J0 s η p.transFilt t ω =
      XorFG.Potential.frobInner (Umat I k J0 s (p.transFilt.σ t) ω)
        (XorFG.Contraction.J (etaMat k J0 η) (Vmat I k J0 s (p.transFilt.σ t) ω))) ∧
    E (unif2 n) (fun ω => p.eval ω.1 ω.2 * Zproc I k J0 s η p.transFilt p.depth ω) =
      E (unif2 n) (fun ω => p.eval ω.1 ω.2 * Kfun I k J0 s η ω) :=
  ⟨Zproc_isMart η _, Zproc_zero hIJ η p.transFilt_root,
    fun t ω => Zproc_eq_UV p.transFilt_rect η t ω,
    E_mul_condE (unif2 n) (p.eval_meas le_rfl) _⟩

/-! ### Section 2 reduction, assembled -/

/-- **Section 2 reduction.** For every `C` and `k ≥ 1`, `s ≠ 0`, there is `I ⊆ [n]` such that,
with `J₀ = [n] \ I` and the optimal signs, `L_{1,k}(h) ≤ 4 s² |E[C K]|`. -/
theorem L1k_le_four_s_sq_E_CK (C : Omega n → ℝ) {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : s ≠ 0) :
    ∃ I : Finset (Fin n), L1k C k ≤
      4 * (s ^ 2 * |E (unif2 n) (fun ω => C ω * Kfun I k (univ \ I) s (etaOpt C) ω)|) := by
  obtain ⟨I, hI⟩ := exists_partition_abs C hk
  refine ⟨I, ?_⟩
  rw [RS_eq_E_C_Kfun rfl hk hs, abs_mul, abs_of_nonneg (sq_nonneg s)] at hI
  linarith

/-- **Section 2 reduction for randomized protocols:** some deterministic component `p_j` and some
partition `I` give `L_{1,k}(h) ≤ 4 s² |E[C_j K]|`. -/
theorem RProto.L1k_le_four_s_sq_E_CK {ι : Type} [Fintype ι] (R : RProto n ι) {k : ℕ}
    (hk : 1 ≤ k) {s : ℝ} (hs : s ≠ 0) :
    ∃ j, ∃ I : Finset (Fin n), L1k R.eval k ≤
      4 * (s ^ 2 * |E (unif2 n) (fun ω => (R.comp j).eval ω.1 ω.2 *
        Kfun I k (univ \ I) s (etaOpt (fun ω => (R.comp j).eval ω.1 ω.2)) ω)|) := by
  obtain ⟨j, hj⟩ := R.L1k_le_comp k
  obtain ⟨I, hI⟩ := _root_.XorFG.Protocol.L1k_le_four_s_sq_E_CK (fun ω => (R.comp j).eval ω.1 ω.2) hk hs
  exact ⟨j, I, hj.trans hI⟩

end XorFG.Protocol

/-! ## Axiom audit -/

#print axioms XorFG.Protocol.Proto.take_trans_eq_iff
#print axioms XorFG.Protocol.Proto.leaf_rect
#print axioms XorFG.Protocol.Proto.out_eq_of_trans_eq
#print axioms XorFG.Protocol.card_fiber_xp
#print axioms XorFG.Protocol.hhat_eq_coef
#print axioms XorFG.Protocol.L1k_eq_hhat
#print axioms XorFG.Protocol.coef_mix
#print axioms XorFG.Protocol.L1k_mix_le
#print axioms XorFG.Protocol.RProto.L1k_le_comp
#print axioms XorFG.Protocol.L1k_depth_zero
#print axioms XorFG.Protocol.RProto.L1k_cost_zero
#print axioms XorFG.Protocol.sum_coef_sq_le
#print axioms XorFG.Protocol.L1k_le_sqrt_choose
#print axioms XorFG.Protocol.sqrt_pow_le
#print axioms XorFG.Protocol.L1k_le_of_large
#print axioms XorFG.Protocol.RProto.L1k_le_large
#print axioms XorFG.Protocol.sum_pwt_card_inter_one
#print axioms XorFG.Protocol.prob_card_inter_one
#print axioms XorFG.Protocol.exp_neg_one_le
#print axioms XorFG.Protocol.quarter_lt_exp_neg_one
#print axioms XorFG.Protocol.sum_pwt_RS
#print axioms XorFG.Protocol.exists_partition
#print axioms XorFG.Protocol.exists_partition_abs
#print axioms XorFG.Protocol.Kfun_eq
#print axioms XorFG.Protocol.sum_insert_reindex
#print axioms XorFG.Protocol.RS_eq_E_C_Kfun
#print axioms XorFG.Protocol.abs_Kfun_le
#print axioms XorFG.Protocol.card_DIdx
#print axioms XorFG.Protocol.abs_Kfun_le_R4
#print axioms XorFG.Protocol.dims_lt_R
#print axioms XorFG.Protocol.abs_Kfun_le_params
#print axioms XorFG.Protocol.vavg_prod_bilin
#print axioms XorFG.Protocol.condE_unif2
#print axioms XorFG.Protocol.isRect_of_prod
#print axioms XorFG.Protocol.condE_rect_bilin
#print axioms XorFG.Protocol.condE_rect_fst
#print axioms XorFG.Protocol.condE_rect_snd
#print axioms XorFG.Protocol.isMart_condE
#print axioms XorFG.Protocol.condE_Kfun_rect
#print axioms XorFG.Protocol.Zproc_isMart
#print axioms XorFG.Protocol.Zproc_eq_UV
#print axioms XorFG.Protocol.vavg_univ_ADmat
#print axioms XorFG.Protocol.Zproc_zero
#print axioms XorFG.Protocol.Proto.transFilt_rect
#print axioms XorFG.Protocol.Proto.transFilt_root
#print axioms XorFG.Protocol.Proto.eval_meas
#print axioms XorFG.Protocol.transcript_Z
#print axioms XorFG.Protocol.L1k_le_four_s_sq_E_CK
#print axioms XorFG.Protocol.RProto.L1k_le_four_s_sq_E_CK
