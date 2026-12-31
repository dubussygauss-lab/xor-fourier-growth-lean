import XorFG.Choi.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Finite entropy for the refinement lemma (Choi, Section 3)

Finite Shannon entropy of the law of `g(X)` for `X` uniform on a cell `S ⊆ Cube n`, conditional
entropy, mutual information, the divergence of the retained marginal `X_T` to uniform, the potential
`Ψ = θ⁻¹ E_{T₀} D(μ_{X_{T₀}} ‖ unif)`, and the binary-entropy facts used in eq. (13) and before (16).

Everything is built from two facts: the chain rule `Hn_pair` (from `negMulLog_mul`) and the concave
Jensen inequality for `negMulLog`.
-/

noncomputable section

open Finset

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

variable {n : ℕ}

section Entropy

/-- Shannon entropy (nats) of a finitely supported array. -/
def ent {α : Type*} [Fintype α] (p : α → ℝ) : ℝ := ∑ a, Real.negMulLog (p a)

/-- Law of `g(X)` for `X` uniform on `S`. -/
def lawOn {β : Type*} [Fintype β] [DecidableEq β] (S : Finset (Cube n)) (g : Cube n → β) (b : β) :
    ℝ := ((S.filter (fun x => g x = b)).card : ℝ) / S.card

/-- `H(g(X))`, `X` uniform on `S`. -/
def Hn {β : Type*} [Fintype β] [DecidableEq β] (S : Finset (Cube n)) (g : Cube n → β) : ℝ :=
  ent (lawOn S g)

/-- `H(g(X) | g'(X)) = H(g, g') - H(g')`. -/
def Hc {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (S : Finset (Cube n)) (g : Cube n → β) (g' : Cube n → γ) : ℝ :=
  Hn S (fun x => (g x, g' x)) - Hn S g'

/-- `I(g(X) : g'(X))`. -/
def MI {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (S : Finset (Cube n)) (g : Cube n → β) (g' : Cube n → γ) : ℝ :=
  Hn S g + Hn S g' - Hn S (fun x => (g x, g' x))

/-- Restriction of a cube point to the retained sites `T`. -/
def resT (T : Finset (Fin n)) (x : Cube n) : T → Bool := fun i => x i

/-- `D(μ_{X_T} ‖ unif_T) = |T| ln 2 - H(X_T)`. -/
def divT (S : Finset (Cube n)) (T : Finset (Fin n)) : ℝ := T.card * Real.log 2 - Hn S (resT T)

/-- Law of the retention set `T₀`: every site retained independently with probability `θ`. -/
def ret (θ : ℝ) (T : Finset (Fin n)) : ℝ := θ ^ T.card * (1 - θ) ^ (n - T.card)

/-- The potential `Ψ = θ⁻¹ E_{T₀} D(μ_{X_{T₀}} ‖ unif)`. -/
def Psi (θ : ℝ) (S : Finset (Cube n)) : ℝ := θ⁻¹ * ∑ T : Finset (Fin n), ret θ T * divT S T

/-- `m_i(x) = E[X_i | X_{<i} = x_{<i}]` under the uniform law on `S`. -/
def cmean (S : Finset (Cube n)) (i : Fin n) (x : Cube n) : ℝ :=
  avgOn (S.filter (fun x' => ∀ j < i, x' j = x j)) (fun x' => sgn (x' i))

variable {β γ δ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype δ] [DecidableEq δ]

/-! ### Laws -/

lemma lawOn_nonneg (S : Finset (Cube n)) (g : Cube n → β) (b : β) : 0 ≤ lawOn S g b :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma lawOn_le_one (S : Finset (Cube n)) (g : Cube n → β) (b : β) : lawOn S g b ≤ 1 := by
  unfold lawOn
  rcases Nat.eq_zero_or_pos S.card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast card_filter_le _ _

lemma lawOn_mem (S : Finset (Cube n)) (g : Cube n → β) (b : β) :
    lawOn S g b ∈ Set.Icc (0 : ℝ) 1 := ⟨lawOn_nonneg S g b, lawOn_le_one S g b⟩

lemma sum_lawOn {S : Finset (Cube n)} (hS : S.Nonempty) (g : Cube n → β) :
    ∑ b, lawOn S g b = 1 := by
  unfold lawOn
  rw [← sum_div, div_eq_one_iff_eq (by exact_mod_cast hS.card_pos.ne')]
  rw [card_eq_sum_card_fiberwise (f := g) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  push_cast; rfl

lemma lawOn_empty (g : Cube n → β) (b : β) : lawOn (∅ : Finset (Cube n)) g b = 0 := by
  simp [lawOn]

/-- The joint law factors through the law of the second coordinate. -/
lemma lawOn_pair (S : Finset (Cube n)) (g : Cube n → β) (g' : Cube n → γ) (b : β) (c : γ) :
    lawOn S (fun x => (g x, g' x)) (b, c)
      = lawOn S g' c * lawOn (S.filter (fun x => g' x = c)) g b := by
  unfold lawOn
  rw [filter_filter]
  have hset : S.filter (fun x => (g x, g' x) = (b, c)) = S.filter (fun x => g' x = c ∧ g x = b) := by
    ext x; simp [and_comm]
  rw [hset]
  rcases Nat.eq_zero_or_pos (S.filter (fun x => g' x = c)).card with h | h
  · have : (S.filter (fun x => g' x = c ∧ g x = b)).card = 0 := by
      apply Nat.eq_zero_of_le_zero
      calc _ ≤ (S.filter (fun x => g' x = c)).card :=
            card_le_card (fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩)
        _ = 0 := h
    simp [this, h]
  · have hc : ((S.filter (fun x => g' x = c)).card : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [div_mul_div_comm, mul_comm ((S.filter (fun x => g' x = c)).card : ℝ),
      mul_div_mul_right _ _ hc]

/-- The joint law factors through the law of the first coordinate. -/
lemma lawOn_pair' (S : Finset (Cube n)) (g : Cube n → β) (g' : Cube n → γ) (b : β) (c : γ) :
    lawOn S (fun x => (g x, g' x)) (b, c)
      = lawOn S g b * lawOn (S.filter (fun x => g x = b)) g' c := by
  have h := lawOn_pair S g' g c b
  have e : lawOn S (fun x => (g x, g' x)) (b, c) = lawOn S (fun x => (g' x, g x)) (c, b) := by
    unfold lawOn; congr 3; ext x; simp [and_comm]
  rw [e, h]

/-- Marginal of the joint law. -/
lemma sum_lawOn_pair (S : Finset (Cube n)) (g : Cube n → β) (g' : Cube n → γ) (b : β) :
    ∑ c, lawOn S (fun x => (g x, g' x)) (b, c) = lawOn S g b := by
  unfold lawOn
  rw [← sum_div]
  congr 1
  have := card_eq_sum_card_fiberwise (f := g') (t := univ)
    (s := S.filter (fun x => g x = b)) (fun _ _ => mem_coe.2 (mem_univ _))
  rw [this]; push_cast
  refine sum_congr rfl (fun c _ => ?_)
  rw [filter_filter]; congr 2

/-! ### Entropy: nonnegativity, chain rule, relabelling -/

lemma Hn_nonneg' (S : Finset (Cube n)) (g : Cube n → β) : 0 ≤ Hn S g :=
  sum_nonneg (fun b _ => Real.negMulLog_nonneg (lawOn_nonneg S g b) (lawOn_le_one S g b))

theorem Hn_nonneg {S : Finset (Cube n)} (hS : S.Nonempty) (g : Cube n → β) : 0 ≤ Hn S g :=
  Hn_nonneg' S g

/-- Chain rule: `H(g, g') = H(g') + ∑_c P(g' = c) H(g | g' = c)`. -/
lemma Hn_pair (S : Finset (Cube n)) (g : Cube n → β) (g' : Cube n → γ) :
    Hn S (fun x => (g x, g' x))
      = Hn S g' + ∑ c, lawOn S g' c * Hn (S.filter (fun x => g' x = c)) g := by
  unfold Hn ent
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [lawOn_pair, Real.negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum]
  congr 1
  refine sum_congr rfl (fun c _ => ?_)
  rcases (S.filter (fun x => g' x = c)).eq_empty_or_nonempty with h | h
  · have : lawOn S g' c = 0 := by unfold lawOn; simp [h]
    simp [this]
  · rw [sum_lawOn h, one_mul]

lemma Hc_fiber (S : Finset (Cube n)) (g : Cube n → β) (g' : Cube n → γ) :
    Hc S g g' = ∑ c, lawOn S g' c * Hn (S.filter (fun x => g' x = c)) g := by
  unfold Hc; rw [Hn_pair]; ring

lemma Hc_nonneg (S : Finset (Cube n)) (g : Cube n → β) (g' : Cube n → γ) : 0 ≤ Hc S g g' := by
  rw [Hc_fiber]
  exact sum_nonneg (fun c _ => mul_nonneg (lawOn_nonneg _ _ _) (Hn_nonneg' _ _))

/-- Entropy of a function graph. -/
lemma Hn_graph (S : Finset (Cube n)) (g : Cube n → β) (φ : β → γ) :
    Hn S (fun x => (g x, φ (g x))) = Hn S g := by
  unfold Hn ent
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun b _ => ?_)
  have : ∀ c, lawOn S (fun x => (g x, φ (g x))) (b, c) = if φ b = c then lawOn S g b else 0 := by
    intro c
    unfold lawOn
    split_ifs with h
    · congr 3; ext x; simp only [mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, h1, _⟩; exact ⟨hx, h1⟩
      · rintro ⟨hx, h1⟩; exact ⟨hx, h1, by rw [h1, h]⟩
    · have : S.filter (fun x => (g x, φ (g x)) = (b, c)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx; simp only [Prod.mk.injEq] at hx; exact h (hx.1 ▸ hx.2)
      rw [this]; simp
  simp_rw [this, apply_ite Real.negMulLog, Real.negMulLog_zero]
  simp

theorem Hn_comp_le {S : Finset (Cube n)} (hS : S.Nonempty) (g : Cube n → β) (φ : β → γ) :
    Hn S (φ ∘ g) ≤ Hn S g := by
  have h := Hn_graph S g φ
  have h2 : Hn S (fun x => (g x, φ (g x))) = Hc S g (φ ∘ g) + Hn S (φ ∘ g) := by
    unfold Hc; simp only [Function.comp]; ring
  have := Hc_nonneg S g (φ ∘ g)
  linarith

/-- Entropy is invariant under injective relabelling. -/
lemma Hn_comp_inj (S : Finset (Cube n)) (g : Cube n → β) {φ : β → γ}
    (hφ : Function.Injective φ) : Hn S (φ ∘ g) = Hn S g := by
  rcases S.eq_empty_or_nonempty with h | h
  · subst h; simp [Hn, ent, lawOn_empty]
  have : Nonempty β := ⟨g (fun _ => false)⟩
  apply le_antisymm (Hn_comp_le h g φ)
  have e : g = Function.invFun φ ∘ (φ ∘ g) := by
    funext x; simp [Function.leftInverse_invFun hφ (g x)]
  calc Hn S g = Hn S (Function.invFun φ ∘ (φ ∘ g)) := by rw [← e]
    _ ≤ Hn S (φ ∘ g) := Hn_comp_le h _ _

lemma Hn_congr_inj (S : Finset (Cube n)) (g : Cube n → β) (g₂ : Cube n → γ) {φ : β → γ}
    (hφ : Function.Injective φ) (he : ∀ x, g₂ x = φ (g x)) : Hn S g₂ = Hn S g := by
  have : g₂ = φ ∘ g := funext he
  rw [this, Hn_comp_inj S g hφ]

/-- Conditional entropy is invariant under injective relabelling of the condition. -/
lemma Hc_cond_inj (S : Finset (Cube n)) (g : Cube n → β) (g' : Cube n → γ) {φ : γ → δ}
    (hφ : Function.Injective φ) : Hc S g (φ ∘ g') = Hc S g g' := by
  unfold Hc
  rw [Hn_comp_inj S g' hφ]
  congr 1
  exact Hn_congr_inj S (fun x => (g x, g' x)) _ (φ := Prod.map id φ)
    (by intro a b h; simp only [Prod.map, Prod.mk.injEq] at h; exact Prod.ext h.1 (hφ h.2))
    (fun x => rfl)

/-! ### Jensen: conditioning reduces entropy, Gibbs -/

/-- `H(g | g') ≤ H(g)`. -/
lemma Hc_le_Hn {S : Finset (Cube n)} (hS : S.Nonempty) (g : Cube n → β) (g' : Cube n → γ) :
    Hc S g g' ≤ Hn S g := by
  rw [Hc_fiber]
  unfold Hn ent
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum (fun b _ => ?_)
  have hmarg : lawOn S g b = ∑ c, lawOn S g' c * lawOn (S.filter (fun x => g' x = c)) g b := by
    rw [← sum_lawOn_pair S g g' b]
    exact sum_congr rfl (fun c _ => lawOn_pair S g g' b c)
  rw [hmarg]
  have := Real.concaveOn_negMulLog.le_map_sum (t := univ) (w := fun c => lawOn S g' c)
    (p := fun c => lawOn (S.filter (fun x => g' x = c)) g b)
    (fun c _ => lawOn_nonneg _ _ _) (sum_lawOn hS g') (fun c _ => lawOn_nonneg _ _ _)
  simpa [smul_eq_mul] using this

theorem Hn_le_log_card {S : Finset (Cube n)} (hS : S.Nonempty) (g : Cube n → β) :
    Hn S g ≤ Real.log (Fintype.card β) := by
  have : Nonempty β := ⟨g (fun _ => false)⟩
  have hN : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have := Real.concaveOn_negMulLog.le_map_sum (t := univ) (w := fun _ : β => (Fintype.card β : ℝ)⁻¹)
    (p := lawOn S g) (fun _ _ => inv_nonneg.2 hN.le)
    (by simp [card_univ, hN.ne']) (fun b _ => lawOn_nonneg _ _ _)
  simp only [smul_eq_mul, ← mul_sum, sum_lawOn hS g, mul_one] at this
  unfold Hn ent
  have e : Real.negMulLog (Fintype.card β : ℝ)⁻¹ = (Fintype.card β : ℝ)⁻¹ * Real.log (Fintype.card β) := by
    simp [Real.negMulLog, Real.log_inv]
  rw [e] at this
  have := mul_le_mul_of_nonneg_left this hN.le
  rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, one_mul] at this

theorem Hc_mono {S : Finset (Cube n)} (hS : S.Nonempty) (g : Cube n → β) (g' : Cube n → γ)
    (g'' : Cube n → δ) : Hc S g (fun x => (g' x, g'' x)) ≤ Hc S g g' := by
  rw [Hc_fiber, Hc_fiber, Fintype.sum_prod_type]
  refine sum_le_sum (fun c _ => ?_)
  simp_rw [lawOn_pair', mul_assoc, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (lawOn_nonneg _ _ _)
  rcases (S.filter (fun x => g' x = c)).eq_empty_or_nonempty with h | h
  · rw [h]; simp [Hn, ent, lawOn_empty]
  · have e : ∀ d, S.filter (fun x => (g' x, g'' x) = (c, d))
        = (S.filter (fun x => g' x = c)).filter (fun x => g'' x = d) := by
      intro d; rw [filter_filter]; congr 1; ext x; simp
    simp_rw [e]
    rw [← Hc_fiber]
    exact Hc_le_Hn h g g''

/-- Conditioning on more information reduces conditional entropy. -/
lemma Hc_le_of_det {S : Finset (Cube n)} (hS : S.Nonempty) (g : Cube n → β) (g₁ : Cube n → γ)
    (g₂ : Cube n → δ) (φ : γ → δ) (he : ∀ x, g₂ x = φ (g₁ x)) : Hc S g g₁ ≤ Hc S g g₂ := by
  have h := Hc_mono hS g g₂ g₁
  have e : (fun x => (g₂ x, g₁ x)) = (fun c => (φ c, c)) ∘ g₁ := by
    funext x; simp [he]
  rw [e, Hc_cond_inj S g g₁ (φ := fun c => (φ c, c)) (fun a b h => (Prod.mk.inj h).2)] at h
  exact h

/-! ### Coordinate chain rule and the full divergence -/

lemma Hn_resT_empty {S : Finset (Cube n)} (hS : S.Nonempty) :
    Hn S (resT (∅ : Finset (Fin n))) = 0 := by
  apply le_antisymm _ (Hn_nonneg' _ _)
  have := Hn_le_log_card hS (resT (∅ : Finset (Fin n)))
  simpa using this

theorem Hn_resT_chain {S : Finset (Cube n)} (hS : S.Nonempty) (T : Finset (Fin n)) :
    Hn S (resT T) = ∑ i ∈ T, Hc S (fun x => x i) (resT (T.filter (· < i))) := by
  induction T using Finset.induction_on_max with
  | empty => rw [sum_empty]; exact Hn_resT_empty hS
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha]
    have e1 : (insert a s).filter (· < a) = s := by
      ext j; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨h | h, hj⟩
        · exact absurd (h ▸ hj) (lt_irrefl a)
        · exact h
      · intro h; exact ⟨Or.inr h, hlt j h⟩
    have e2 : ∀ i ∈ s, (insert a s).filter (· < i) = s.filter (· < i) := by
      intro i hi; ext j; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨h | h, hj⟩
        · exact absurd (h ▸ hj) (not_lt.2 (hlt i hi).le)
        · exact ⟨h, hj⟩
      · rintro ⟨h, hj⟩; exact ⟨Or.inr h, hj⟩
    have hsum : ∑ i ∈ s, Hc S (fun x => x i) (resT ((insert a s).filter (· < i)))
        = ∑ i ∈ s, Hc S (fun x => x i) (resT (s.filter (· < i))) :=
      sum_congr rfl (fun i hi => by rw [e2 i hi])
    rw [hsum, ← ih, e1]
    let φ : Bool × (s → Bool) → ({j // j ∈ insert a s} → Bool) :=
      fun p j => if h : (j : Fin n) ∈ s then p.2 ⟨j, h⟩ else p.1
    have hφ : Function.Injective φ := by
      intro p q h
      have h1 := congr_fun h ⟨a, mem_insert_self a s⟩
      simp only [φ, ha, dite_false] at h1
      refine Prod.ext h1 (funext fun j => ?_)
      have := congr_fun h ⟨j, mem_insert_of_mem j.2⟩
      simpa [φ] using this
    have : Hn S (resT (insert a s)) = Hn S (fun x => (x a, resT s x)) := by
      refine Hn_congr_inj S _ _ hφ (fun x => funext fun j => ?_)
      simp only [φ, resT]
      split_ifs with h
      · rfl
      · rcases mem_insert.1 j.2 with h' | h'
        · simp [h']
        · exact absurd h' h
    rw [this]; unfold Hc; ring

lemma resT_univ_inj : Function.Injective (resT (univ : Finset (Fin n))) := by
  intro x y h; funext i; exact congr_fun h ⟨i, mem_univ i⟩

lemma Hn_id (S : Finset (Cube n)) : Hn S id = Real.log S.card := by
  unfold Hn ent lawOn
  have : ∀ b : Cube n, ((S.filter (fun x => id x = b)).card : ℝ) / S.card
      = if b ∈ S then (S.card : ℝ)⁻¹ else 0 := by
    intro b; simp only [id]; rw [filter_eq']; split_ifs <;> simp
  simp_rw [this, apply_ite Real.negMulLog, Real.negMulLog_zero]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos S.card with h | h
  · simp [h]
  · have : (S.card : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [Real.negMulLog, Real.log_inv]
    field_simp

lemma Hn_resT_univ (S : Finset (Cube n)) : Hn S (resT (univ : Finset (Fin n))) = Real.log S.card := by
  rw [← Hn_id S]; exact Hn_congr_inj S id _ resT_univ_inj (fun x => rfl)

theorem divT_univ {S : Finset (Cube n)} (hS : S.Nonempty) : divT S univ = info S := by
  unfold divT info
  rw [Hn_resT_univ, Real.log_div (by positivity) (by exact_mod_cast hS.card_pos.ne'), Real.log_pow]
  simp

lemma divT_nonneg {S : Finset (Cube n)} (hS : S.Nonempty) (T : Finset (Fin n)) : 0 ≤ divT S T := by
  unfold divT
  have := Hn_le_log_card hS (resT T)
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow] at this
  linarith

/-! ### The retention law -/

theorem sum_ret {θ : ℝ} : ∑ T : Finset (Fin n), ret θ T = 1 := by
  unfold ret
  rw [Fin.sum_pow_mul_eq_add_pow]; simp

lemma ret_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (T : Finset (Fin n)) : 0 ≤ ret θ T :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

/-- Each site is retained with probability `θ`. -/
lemma sum_ret_mem (θ : ℝ) (i : Fin n) :
    ∑ T : Finset (Fin n), ret θ T * (if i ∈ T then 1 else 0) = θ := by
  set s : Finset (Fin n) := univ.erase i
  have hi : i ∉ s := by simp [s]
  have hu : (univ : Finset (Finset (Fin n))) = (insert i s).powerset := by
    rw [insert_erase (mem_univ i), powerset_univ]
  have htot := (sum_ret (n := n) (θ := θ))
  rw [hu, sum_powerset_insert hi] at htot
  rw [hu, sum_powerset_insert hi]
  have h0 : ∀ t ∈ s.powerset, ret θ t * (if i ∈ t then 1 else 0) = 0 := by
    intro t ht
    have : i ∉ t := fun h => hi (mem_powerset.1 ht h)
    simp [this]
  rw [sum_congr rfl h0, sum_const_zero, zero_add]
  simp only [mem_insert_self, ite_true, mul_one]
  have hn : 0 < n := Fin.pos i
  have key : ∀ t ∈ s.powerset, (1 - θ) * ret θ (insert i t) = θ * ret θ t := by
    intro t ht
    have hit : i ∉ t := fun h => hi (mem_powerset.1 ht h)
    have hcard : t.card < n := by
      calc t.card ≤ s.card := card_le_card (mem_powerset.1 ht)
        _ < n := by simp [s, card_erase_of_mem]; omega
    unfold ret
    rw [card_insert_of_notMem hit]
    have : n - t.card = (n - (t.card + 1)) + 1 := by omega
    rw [this]; ring
  have hk : (1 - θ) * ∑ t ∈ s.powerset, ret θ (insert i t) = θ * ∑ t ∈ s.powerset, ret θ t := by
    rw [mul_sum, mul_sum]; exact sum_congr rfl key
  have e : ∑ t ∈ s.powerset, ret θ (insert i t)
      = θ * (∑ t ∈ s.powerset, ret θ t + ∑ t ∈ s.powerset, ret θ (insert i t)) := by
    linear_combination hk
  rw [e, htot, mul_one]

theorem Psi_nonneg {S : Finset (Cube n)} (hS : S.Nonempty) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    0 ≤ Psi θ S :=
  mul_nonneg (inv_nonneg.2 h0.le)
    (sum_nonneg (fun T _ => mul_nonneg (ret_nonneg h0.le h1 T) (divT_nonneg hS T)))

/-- Per-site divergence with the full earlier prefix in the conditioning. -/
def dSite (S : Finset (Cube n)) (i : Fin n) : ℝ :=
  Real.log 2 - Hc S (fun x => x i) (resT (univ.filter (· < i)))

lemma sum_dSite {S : Finset (Cube n)} (hS : S.Nonempty) : ∑ i, dSite S i = info S := by
  rw [← divT_univ hS]
  unfold dSite divT
  rw [sum_sub_distrib, Hn_resT_chain hS univ]
  simp

lemma divT_le_sum_dSite {S : Finset (Cube n)} (hS : S.Nonempty) (T : Finset (Fin n)) :
    divT S T ≤ ∑ i ∈ T, dSite S i := by
  unfold divT dSite
  rw [Hn_resT_chain hS T, sum_sub_distrib, sum_const, nsmul_eq_mul]
  refine sub_le_sub_left (sum_le_sum (fun i _ => ?_)) _
  refine Hc_le_of_det hS _ _ _
    (fun f j => f ⟨j, mem_filter.2 ⟨mem_univ _, (mem_filter.1 j.2).2⟩⟩) (fun x => rfl)

theorem Psi_le_info {S : Finset (Cube n)} (hS : S.Nonempty) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    Psi θ S ≤ info S := by
  unfold Psi
  have hle : ∑ T : Finset (Fin n), ret θ T * divT S T
      ≤ ∑ T : Finset (Fin n), ret θ T * ∑ i ∈ T, dSite S i :=
    sum_le_sum (fun T _ => mul_le_mul_of_nonneg_left (divT_le_sum_dSite hS T)
      (ret_nonneg h0.le h1 T))
  have heq : ∑ T : Finset (Fin n), ret θ T * ∑ i ∈ T, dSite S i = θ * info S := by
    have : ∀ T : Finset (Fin n), ret θ T * ∑ i ∈ T, dSite S i
        = ∑ i, dSite S i * (ret θ T * (if i ∈ T then 1 else 0)) := by
      intro T
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_ite_mem, univ_inter, mul_sum]
      exact sum_congr rfl (fun i _ => mul_comm _ _)
    rw [sum_congr rfl (fun T _ => this T), sum_comm]
    simp_rw [← mul_sum, sum_ret_mem]
    rw [← sum_mul, sum_dSite hS]; ring
  calc θ⁻¹ * ∑ T : Finset (Fin n), ret θ T * divT S T
      ≤ θ⁻¹ * (θ * info S) := by rw [← heq]; exact mul_le_mul_of_nonneg_left hle (inv_nonneg.2 h0.le)
    _ = info S := by field_simp

/-! ### Splitting a cell by a bit -/

lemma filter_decide_true {S S1 : Finset (Cube n)} (h1 : S1 ⊆ S) :
    S.filter (fun x => decide (x ∈ S1) = true) = S1 := by
  ext x; simp only [mem_filter, decide_eq_true_eq]; exact ⟨fun h => h.2, fun h => ⟨h1 h, h⟩⟩

lemma filter_decide_false (S S1 : Finset (Cube n)) :
    S.filter (fun x => decide (x ∈ S1) = false) = S \ S1 := by
  ext x; simp [mem_sdiff]

theorem split_info {S S1 : Finset (Cube n)} (h1 : S1 ⊆ S) (hne1 : S1.Nonempty)
    (hne2 : (S \ S1).Nonempty) :
    ((S1.card : ℝ) * info S1 + ((S \ S1).card : ℝ) * info (S \ S1)) / S.card - info S
      = Real.binEntropy ((S1.card : ℝ) / S.card) := by
  have hc := card_sdiff_add_card_eq_card h1
  have ha : (0 : ℝ) < S1.card := by exact_mod_cast hne1.card_pos
  have hb : (0 : ℝ) < (S \ S1).card := by exact_mod_cast hne2.card_pos
  have hcR : (S.card : ℝ) = (S \ S1).card + S1.card := by exact_mod_cast hc.symm
  have hS : (0 : ℝ) < S.card := by rw [hcR]; linarith
  unfold info
  rw [Real.log_div (by positivity) ha.ne', Real.log_div (by positivity) hb.ne',
    Real.log_div (by positivity) hS.ne', Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have h1p : 1 - (S1.card : ℝ) / S.card = (S \ S1).card / S.card := by
    field_simp; linarith
  rw [h1p]
  simp only [Real.negMulLog]
  rw [Real.log_div ha.ne' hS.ne', Real.log_div hb.ne' hS.ne', hcR]
  field_simp
  ring

lemma split_divT {S S1 : Finset (Cube n)} (h1 : S1 ⊆ S) (hS : S.Nonempty) (T : Finset (Fin n)) :
    ((S1.card : ℝ) * divT S1 T + ((S \ S1).card : ℝ) * divT (S \ S1) T) / S.card - divT S T
      = MI S (fun x => decide (x ∈ S1)) (resT T) := by
  have hc := card_sdiff_add_card_eq_card h1
  have hcR : (S.card : ℝ) = (S \ S1).card + S1.card := by exact_mod_cast hc.symm
  have hS' : ((S \ S1).card + S1.card : ℝ) ≠ 0 := by rw [← hcR]; exact_mod_cast hS.card_pos.ne'
  have hsw : Hn S (fun x => (decide (x ∈ S1), resT T x))
      = Hn S (fun x => (resT T x, decide (x ∈ S1))) :=
    Hn_congr_inj S (fun x => (resT T x, decide (x ∈ S1))) _ (φ := Prod.swap)
      Prod.swap_injective (fun x => rfl)
  unfold MI
  rw [hsw, Hn_pair, Fintype.sum_bool, filter_decide_true h1, filter_decide_false]
  unfold lawOn
  rw [filter_decide_true h1, filter_decide_false]
  unfold divT
  rw [hcR]
  field_simp
  ring

theorem split_Psi {S S1 : Finset (Cube n)} (h1 : S1 ⊆ S) (hne1 : S1.Nonempty)
    (hne2 : (S \ S1).Nonempty) {θ : ℝ} (h0 : 0 < θ) :
    ((S1.card : ℝ) * Psi θ S1 + ((S \ S1).card : ℝ) * Psi θ (S \ S1)) / S.card - Psi θ S
      = θ⁻¹ * ∑ T : Finset (Fin n), ret θ T * MI S (fun x => decide (x ∈ S1)) (resT T) := by
  have hS : S.Nonempty := hne1.mono h1
  unfold Psi
  simp_rw [← split_divT h1 hS]
  have e : ∀ T : Finset (Fin n), ret θ T * (((S1.card : ℝ) * divT S1 T
      + ((S \ S1).card : ℝ) * divT (S \ S1) T) / S.card - divT S T)
      = (S1.card : ℝ) / S.card * (ret θ T * divT S1 T)
        + ((S \ S1).card : ℝ) / S.card * (ret θ T * divT (S \ S1) T) - ret θ T * divT S T := by
    intro T; ring
  simp_rw [e, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  ring

/-! ### Fano plus concavity, eq. (13) -/

lemma frac_mem (S : Finset (Cube n)) (P : Cube n → Prop) [DecidablePred P] :
    ((S.filter P).card : ℝ) / S.card ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos S.card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast card_filter_le _ _

lemma Hn_decide {S : Finset (Cube n)} (hS : S.Nonempty) (P : Cube n → Prop) [DecidablePred P] :
    Hn S (fun x => decide (P x)) = Real.binEntropy (((S.filter P).card : ℝ) / S.card) := by
  have hsum := sum_lawOn hS (fun x => decide (P x))
  rw [Fintype.sum_bool] at hsum
  have ht : lawOn S (fun x => decide (P x)) true = ((S.filter P).card : ℝ) / S.card := by
    simp [lawOn]
  unfold Hn ent
  rw [Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← ht]
  congr 2; linarith

lemma fano_T {S S1 : Finset (Cube n)} (h1 : S1 ⊆ S) (hS : S.Nonempty) (T : Finset (Fin n))
    (Bh : (T → Bool) → Bool) :
    Real.binEntropy ((S1.card : ℝ) / S.card)
      - Real.binEntropy (((S.filter (fun x => decide (x ∈ S1) ≠ Bh (resT T x))).card : ℝ) / S.card)
      ≤ MI S (fun x => decide (x ∈ S1)) (resT T) := by
  have hB : Hn S (fun x => decide (x ∈ S1)) = Real.binEntropy ((S1.card : ℝ) / S.card) := by
    rw [Hn_decide hS, filter_mem_eq_inter, inter_eq_right.2 h1]
  have hE := Hn_decide hS (fun x => decide (x ∈ S1) ≠ Bh (resT T x))
  have hBE : Hn S (fun x => (decide (x ∈ S1), resT T x))
      ≤ Hn S (fun x => (decide (decide (x ∈ S1) ≠ Bh (resT T x)), resT T x)) := by
    have := Hn_comp_le hS (fun x => (decide (decide (x ∈ S1) ≠ Bh (resT T x)), resT T x))
      (fun p => (xor (Bh p.2) p.1, p.2))
    convert this using 2
    funext x
    simp only [Function.comp, Prod.mk.injEq, and_true]
    generalize decide (x ∈ S1) = u
    generalize Bh (resT T x) = v
    cases u <;> cases v <;> rfl
  have hcE := Hc_le_Hn hS (fun x => decide (decide (x ∈ S1) ≠ Bh (resT T x))) (resT T)
  unfold Hc at hcE
  unfold MI
  linarith

theorem fano_avg {S S1 : Finset (Cube n)} (h1 : S1 ⊆ S) (hS : S.Nonempty) {θ : ℝ} (h0 : 0 < θ)
    (h1' : θ < 1) (Bhat : (T : Finset (Fin n)) → (T → Bool) → Bool)
    (he : ∑ T : Finset (Fin n), ret θ T *
      (((S.filter (fun x => decide (x ∈ S1) ≠ Bhat T (resT T x))).card : ℝ) / S.card) ≤ 1 / 2) :
    Real.binEntropy ((S1.card : ℝ) / S.card) - Real.binEntropy (∑ T : Finset (Fin n), ret θ T *
      (((S.filter (fun x => decide (x ∈ S1) ≠ Bhat T (resT T x))).card : ℝ) / S.card))
      ≤ ∑ T : Finset (Fin n), ret θ T * MI S (fun x => decide (x ∈ S1)) (resT T) := by
  have hconc := Real.strictConcave_binEntropy.concaveOn.le_map_sum (t := univ) (w := ret θ)
    (p := fun T => ((S.filter (fun x => decide (x ∈ S1) ≠ Bhat T (resT T x))).card : ℝ) / S.card)
    (fun T _ => ret_nonneg h0.le h1'.le T) sum_ret (fun T _ => frac_mem _ _)
  simp only [smul_eq_mul] at hconc
  have hT := fun T : Finset (Fin n) => mul_le_mul_of_nonneg_left (fano_T h1 hS T (Bhat T))
    (ret_nonneg h0.le h1'.le T)
  have hsum := sum_le_sum (fun T (_ : T ∈ (univ : Finset (Finset (Fin n)))) => hT T)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_ret, one_mul] at hsum
  linarith

/-! ### Binary entropy facts -/

lemma binEntropy_le_mul_one_sub_log {q : ℝ} (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (1 - Real.log q) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have := Real.negMulLog_le_one_sub_self (x := 1 - q) (by linarith)
  simp only [Real.negMulLog] at *
  linarith

theorem binEntropy_hundredth {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1 / 2) :
    Real.binEntropy p / 2 ≤ Real.binEntropy p - Real.binEntropy (p / 100) := by
  have hq := binEntropy_le_mul_one_sub_log (q := p / 100) (by linarith)
  rw [Real.log_div h0.ne' (by norm_num)] at hq
  have hp : -p * Real.log p ≤ Real.binEntropy p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have := Real.negMulLog_nonneg (x := 1 - p) (by linarith) (by linarith)
    simp only [Real.negMulLog] at *; linarith
  have hL : Real.log 2 ≤ -Real.log p := by
    have : Real.log p ≤ Real.log (1 / 2) := Real.log_le_log h0 h1
    rw [one_div, Real.log_inv] at this; linarith
  have h100 : Real.log 100 ≤ 7 * Real.log 2 := by
    have : Real.log 100 ≤ Real.log (2 ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have h2 := Real.log_two_gt_d9
  have key : 1 + Real.log 100 ≤ 49 * -Real.log p := by linarith
  have key' := mul_le_mul_of_nonneg_left key h0.le
  nlinarith

lemma mul_log_two_mul {q : ℝ} (hq : 0 ≤ q) :
    q * Real.log (2 * q) = q * Real.log 2 + q * Real.log q := by
  rcases hq.eq_or_lt with h | h
  · subst h; simp
  · rw [Real.log_mul two_ne_zero h.ne']; ring

/-- `F(v) = (1+v) ln(1+v) + (1-v) ln(1-v) - v²` is monotone on `[0, 1]`. -/
lemma klv_mono : MonotoneOn
    (fun v : ℝ => (1 + v) * Real.log (1 + v) + (1 - v) * Real.log (1 - v) - v ^ 2)
    (Set.Icc 0 1) := by
  have hcont : Continuous
      (fun v : ℝ => (1 + v) * Real.log (1 + v) + (1 - v) * Real.log (1 - v) - v ^ 2) := by
    have h := Real.continuous_mul_log
    exact ((h.comp (continuous_const.add continuous_id)).add
      (h.comp (continuous_const.sub continuous_id))).sub (continuous_pow 2)
  have hd : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt
      (fun v : ℝ => (1 + v) * Real.log (1 + v) + (1 - v) * Real.log (1 - v) - v ^ 2)
      ((Real.log (1 + v) + 1) * 1 + (Real.log (1 - v) + 1) * (-1) - (2 : ℕ) * v ^ (2 - 1)) v := by
    intro v hv
    have h1 : (1 + v) ≠ 0 := by linarith [hv.1]
    have h2 : (1 - v) ≠ 0 := by linarith [hv.2]
    have a1 := (Real.hasDerivAt_mul_log h1).comp v ((hasDerivAt_id v).const_add 1)
    have a2 := (Real.hasDerivAt_mul_log h2).comp v ((hasDerivAt_id v).const_sub 1)
    exact (a1.add a2).sub (hasDerivAt_pow 2 v)
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont.continuousOn
  · rw [interior_Icc]
    exact fun v hv => (hd v hv).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro v hv
    rw [(hd v hv).deriv]
    have hs := Real.hasSum_log_sub_log_of_abs_lt_one (x := v)
      (by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2])
    have h0 := le_hasSum hs 0 (fun j _ => by
      have : 0 ≤ v := hv.1.le
      positivity)
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one, pow_one, mul_one] at h0
    push_cast
    simp only [pow_one]
    linarith

theorem bin_kl_ge {v : ℝ} (hv : |v| ≤ 1) :
    v ^ 2 / 2 ≤ (1 + v) / 2 * Real.log (1 + v) + (1 - v) / 2 * Real.log (1 - v) := by
  have hF : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      w ^ 2 ≤ (1 + w) * Real.log (1 + w) + (1 - w) * Real.log (1 - w) := by
    intro w hw
    have := klv_mono ⟨le_refl (0 : ℝ), zero_le_one⟩ hw hw.1
    simp only [add_zero, sub_zero, Real.log_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at this
    linarith
  rcases le_total 0 v with h | h
  · have := hF v ⟨h, (abs_le.1 hv).2⟩
    linarith
  · have := hF (-v) ⟨by linarith, by linarith [(abs_le.1 hv).1]⟩
    simp only [sub_neg_eq_add, neg_sq] at this
    rw [← sub_eq_add_neg] at this
    linarith

/-! ### Conditional means, the bound before (16) -/

lemma avgOn_comp (S : Finset (Cube n)) (g : Cube n → β) (F : β → ℝ) :
    avgOn S (fun x => F (g x)) = ∑ b, lawOn S g b * F b := by
  unfold avgOn lawOn
  rw [← sum_fiberwise S g (fun x => F (g x)), sum_div]
  refine sum_congr rfl (fun b _ => ?_)
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const, nsmul_eq_mul]
  ring

lemma bin_fiber {S : Finset (Cube n)} (hS : S.Nonempty) (i : Fin n) :
    avgOn S (fun x => sgn (x i)) ^ 2 / 2 ≤ Real.log 2 - Hn S (fun x => x i) := by
  have hsum := sum_lawOn hS (fun x => x i)
  rw [Fintype.sum_bool] at hsum
  have hav : avgOn S (fun x => sgn (x i)) = ∑ b, lawOn S (fun x => x i) b * sgn b :=
    avgOn_comp S (fun x => x i) sgn
  rw [Fintype.sum_bool] at hav
  simp only [sgn_true, sgn_false] at hav
  have hq0 := lawOn_nonneg S (fun x => x i) true
  have hq1 := lawOn_le_one S (fun x => x i) true
  have hf : lawOn S (fun x => x i) false = 1 - lawOn S (fun x => x i) true := by linarith
  unfold Hn ent
  rw [Fintype.sum_bool, hf, hav, hf]
  generalize lawOn S (fun x => x i) true = q at hq0 hq1 ⊢
  have hv : |2 * q - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have := bin_kl_ge hv
  rw [show 1 + (2 * q - 1) = 2 * q by ring, show 1 - (2 * q - 1) = 2 * (1 - q) by ring,
    show 2 * q / 2 = q by ring, show 2 * (1 - q) / 2 = 1 - q by ring,
    mul_log_two_mul hq0, mul_log_two_mul (by linarith : (0 : ℝ) ≤ 1 - q)] at this
  simp only [Real.negMulLog]
  nlinarith

lemma cmean_eq (S : Finset (Cube n)) (i : Fin n) (x : Cube n) :
    cmean S i x = avgOn (S.filter (fun x' => resT (univ.filter (· < i)) x'
      = resT (univ.filter (· < i)) x)) (fun x' => sgn (x' i)) := by
  unfold cmean
  congr 1
  apply filter_congr
  intro x' _
  constructor
  · intro h; funext j; exact h j (mem_filter.1 j.2).2
  · intro h j hj; exact congr_fun h ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩

lemma site_bound {S : Finset (Cube n)} (hS : S.Nonempty) (i : Fin n) :
    avgOn S (fun x => cmean S i x ^ 2) ≤ 2 * dSite S i := by
  have e1 : (fun x => cmean S i x ^ 2) = fun x =>
      (fun c => (avgOn (S.filter (fun x' => resT (univ.filter (· < i)) x' = c))
        (fun x' => sgn (x' i))) ^ 2) (resT (univ.filter (· < i)) x) := by
    funext x; rw [cmean_eq]
  rw [e1, avgOn_comp S (resT (univ.filter (· < i))) (fun c => (avgOn (S.filter
    (fun x' => resT (univ.filter (· < i)) x' = c)) (fun x' => sgn (x' i))) ^ 2)]
  unfold dSite
  rw [Hc_fiber]
  have hl : Real.log 2 = ∑ c, lawOn S (resT (univ.filter (· < i))) c * Real.log 2 := by
    rw [← sum_mul, sum_lawOn hS, one_mul]
  rw [hl, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum (fun c _ => ?_)
  rcases (S.filter (fun x' => resT (univ.filter (· < i)) x' = c)).eq_empty_or_nonempty with h | h
  · have : lawOn S (resT (univ.filter (· < i))) c = 0 := by unfold lawOn; rw [h]; simp
    rw [this]; simp
  · have hb := bin_fiber h i
    have := mul_le_mul_of_nonneg_left hb (lawOn_nonneg S (resT (univ.filter (· < i))) c)
    beta_reduce
    nlinarith

theorem sum_cmean_sq_le {S : Finset (Cube n)} (hS : S.Nonempty) :
    ∑ i, avgOn S (fun x => cmean S i x ^ 2) ≤ 2 * info S :=
  calc ∑ i, avgOn S (fun x => cmean S i x ^ 2) ≤ ∑ i, 2 * dSite S i :=
        sum_le_sum (fun i _ => site_bound hS i)
    _ = 2 * info S := by rw [← mul_sum, sum_dSite hS]

end Entropy

end XorFG.Choi

#print axioms XorFG.Choi.Hn_nonneg
#print axioms XorFG.Choi.Hn_le_log_card
#print axioms XorFG.Choi.Hn_comp_le
#print axioms XorFG.Choi.Hc_mono
#print axioms XorFG.Choi.Hn_resT_chain
#print axioms XorFG.Choi.divT_univ
#print axioms XorFG.Choi.sum_ret
#print axioms XorFG.Choi.Psi_nonneg
#print axioms XorFG.Choi.Psi_le_info
#print axioms XorFG.Choi.split_info
#print axioms XorFG.Choi.split_Psi
#print axioms XorFG.Choi.fano_avg
#print axioms XorFG.Choi.binEntropy_hundredth
#print axioms XorFG.Choi.bin_kl_ge
#print axioms XorFG.Choi.sum_cmean_sq_le
#print axioms XorFG.Choi.Hn_pair
#print axioms XorFG.Choi.Hc_le_Hn
#print axioms XorFG.Choi.Hn_comp_inj
#print axioms XorFG.Choi.sum_ret_mem
