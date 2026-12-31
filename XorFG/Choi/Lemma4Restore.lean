import XorFG.Choi.Lemma4Join

/-!
# Lemma 4 of Choi, part 3: restoring an equality pattern (colouring average)

The paper (p. 9, "Restoring the equality pattern", and the colouring step before (18)):
equalities within one side of a split restrict rows or columns, equalities across the split are
block diagonal, and the exact pattern is isolated by an average over colourings of the sites.

* `flat_rowcol`, `flat_eq`, `flat_slots`: multiplying by these factors keeps a bilinear bound.
* `colour_identity` (exact): for `p : σ → σ` with `a` values and `κ : Fin n → σ`,
  `(Σ_κ Π_q 1[κ(t q) = p q]) · Π_{p q = p q'} 1[t q = t q'] = 1[ker t = ker p] · |σ|^{n − a}`.
* `restore_flat`: `FlatLe G U D` gives `FlatLe (1[ker t = ker p] G) U (|σ|^{|σ|} D)`.
-/

noncomputable section

open Finset

namespace XorFG.Choi.L4

variable {n : ℕ}

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ## 1. Factors that cost nothing -/

lemma flat_rowcol {A : (σ → Fin n) → ℝ} {U : Finset σ} {D : ℝ} (h : FlatLe A U D) (hD : 0 ≤ D)
    (ρ : (U → Fin n) → ℝ) (γ : ((Uᶜ : Finset σ) → Fin n) → ℝ) (hρ : ∀ r, |ρ r| ≤ 1)
    (hγ : ∀ c, |γ c| ≤ 1) :
    FlatLe (fun t : σ → Fin n => ρ (fun q : U => t q) * γ (fun q : (Uᶜ : Finset σ) => t q) * A t)
      U D := by
  rw [flat_iff_op] at h ⊢
  refine (h.rowcol ρ γ hρ hγ hD).congr fun r c => ?_
  simp only [restr_glue_left, restr_glue_right]

lemma flat_eq {A : (σ → Fin n) → ℝ} {U : Finset σ} {D : ℝ} (h : FlatLe A U D) (hD : 0 ≤ D)
    (q q' : σ) : FlatLe (fun t => (if t q = t q' then (1 : ℝ) else 0) * A t) U D := by
  have hb : ∀ {P : Prop} [Decidable P], |(if P then (1 : ℝ) else 0)| ≤ 1 := by
    intro P _; split_ifs <;> simp
  by_cases hq : q ∈ U <;> by_cases hq' : q' ∈ U
  · refine flat_congr (flat_rowcol h hD (fun r => if r ⟨q, hq⟩ = r ⟨q', hq'⟩ then 1 else 0)
      (fun _ => 1) (fun _ => hb) (fun _ => by simp)) fun t => by simp
  · -- block diagonal across the split
    rw [flat_iff_op] at h ⊢
    have hq'c : q' ∈ Uᶜ := mem_compl.2 hq'
    refine (opLe_block (fun r c => A (glue U r c)) (fun r => r ⟨q, hq⟩) (fun c => c ⟨q', hq'c⟩)
      hD fun k => ?_).congr fun r c => ?_
    · have := h.restrict (fun r => r ⟨q, hq⟩ = k) (fun c => c ⟨q', hq'c⟩ = k) hD
      exact this
    · simp only [glue_of_mem _ _ _ hq, glue_of_not_mem _ _ _ hq']
      split_ifs <;> simp
  · rw [flat_iff_op] at h ⊢
    have hqc : q ∈ Uᶜ := mem_compl.2 hq
    refine (opLe_block (fun r c => A (glue U r c)) (fun r => r ⟨q', hq'⟩) (fun c => c ⟨q, hqc⟩)
      hD fun k => ?_).congr fun r c => ?_
    · exact h.restrict (fun r => r ⟨q', hq'⟩ = k) (fun c => c ⟨q, hqc⟩ = k) hD
    · simp only [glue_of_mem _ _ _ hq', glue_of_not_mem _ _ _ hq]
      by_cases h' : c ⟨q, hqc⟩ = r ⟨q', hq'⟩
      · simp [h']
      · simp [h', Ne.symm h']
  · have hqc : q ∈ Uᶜ := mem_compl.2 hq
    have hq'c : q' ∈ Uᶜ := mem_compl.2 hq'
    refine flat_congr (flat_rowcol h hD (fun _ => 1)
      (fun c => if c ⟨q, hqc⟩ = c ⟨q', hq'c⟩ then 1 else 0) (fun _ => by simp) (fun _ => hb))
      fun t => by simp

/-- The factor enforcing `t q = t q'` when `p q = p q'`. -/
def eqf {β : Type*} [DecidableEq β] (p : σ → β) (x : σ × σ) (t : σ → Fin n) : ℝ :=
  if p x.1 = p x.2 then (if t x.1 = t x.2 then 1 else 0) else 1

lemma flat_prod_eq {β : Type*} [DecidableEq β] {A : (σ → Fin n) → ℝ} {U : Finset σ} {D : ℝ}
    (h : FlatLe A U D) (hD : 0 ≤ D) (p : σ → β) (F : Finset (σ × σ)) :
    FlatLe (fun t => (∏ x ∈ F, eqf p x t) * A t) U D := by
  induction F using Finset.induction_on with
  | empty => simpa using h
  | insert x F hx ih =>
    by_cases hp : p x.1 = p x.2
    · refine flat_congr (flat_eq ih hD x.1 x.2) fun t => ?_
      simp only [prod_insert hx, eqf, hp, ite_true]
      ring
    · refine flat_congr ih fun t => ?_
      simp only [prod_insert hx, eqf, hp, ite_false, one_mul]

lemma abs_prod_le_one {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, |g i| ≤ 1) :
    |∏ i, g i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => hg i

lemma flat_slots {A : (σ → Fin n) → ℝ} {U : Finset σ} {D : ℝ} (h : FlatLe A U D) (hD : 0 ≤ D)
    (f : σ → Fin n → ℝ) (hf : ∀ q k, |f q k| ≤ 1) :
    FlatLe (fun t => (∏ q, f q (t q)) * A t) U D := by
  have e : ∀ t : σ → Fin n, ∏ q, f q (t q) =
      (∏ q : U, f q (t q)) * ∏ q : (Uᶜ : Finset σ), f q (t q) := by
    intro t
    rw [prod_coe_sort U (fun q => f q (t q)), prod_coe_sort Uᶜ (fun q => f q (t q)),
      prod_mul_prod_compl]
  have h2 := flat_rowcol h hD (fun r => ∏ q : U, f q (r q))
    (fun c => ∏ q : (Uᶜ : Finset σ), f q (c q)) (fun r => abs_prod_le_one _ fun i => hf _ _)
    (fun c => abs_prod_le_one _ fun i => hf _ _)
  refine flat_congr h2 fun t => ?_
  rw [e t]

/-! ## 2. The colouring identity -/

/-- Same kernel: `t q = t q' ↔ p q = p q'`. -/
def KerEq {β : Type*} (t : σ → Fin n) (p : σ → β) : Prop := ∀ q q', t q = t q' ↔ p q = p q'

instance {β : Type*} [DecidableEq β] (t : σ → Fin n) (p : σ → β) : Decidable (KerEq t p) := by
  unfold KerEq; infer_instance

lemma colsum_eq (p : σ → σ) (t : σ → Fin n) :
    ∑ κ : Fin n → σ, ∏ q, (if κ (t q) = p q then (1 : ℝ) else 0) =
      ∏ x : Fin n, ∑ c : σ, ∏ q ∈ univ.filter (fun q => t q = x), (if c = p q then (1 : ℝ) else 0) := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun κ _ => ?_
  rw [← prod_fiberwise univ t (fun q => if κ (t q) = p q then (1 : ℝ) else 0)]
  refine prod_congr rfl fun x _ => prod_congr rfl fun q hq => ?_
  rw [(mem_filter.1 hq).2]

lemma fiber_sum (p : σ → σ) (F : Finset σ) :
    ∑ c : σ, ∏ q ∈ F, (if c = p q then (1 : ℝ) else 0) =
      if F = ∅ then (Fintype.card σ : ℝ) else
        if ∀ q ∈ F, ∀ q' ∈ F, p q = p q' then 1 else 0 := by
  split_ifs with h0 h1
  · subst h0; simp
  · obtain ⟨q0, hq0⟩ := nonempty_iff_ne_empty.2 h0
    have hc : ∀ c, ∏ q ∈ F, (if c = p q then (1 : ℝ) else 0) = if c = p q0 then 1 else 0 := by
      intro c
      by_cases hc : c = p q0
      · rw [if_pos hc]
        exact prod_eq_one fun q hq => by rw [if_pos (hc.trans (h1 q0 hq0 q hq))]
      · rw [if_neg hc]
        exact prod_eq_zero hq0 (if_neg hc)
    simp_rw [hc]
    simp
  · push Not at h1
    obtain ⟨q, hq, q', hq', hne⟩ := h1
    refine sum_eq_zero fun c _ => ?_
    by_cases hc : c = p q
    · exact prod_eq_zero hq' (if_neg fun h => hne (hc.symm.trans h))
    · exact prod_eq_zero hq (if_neg hc)

lemma eqp_eq {β : Type*} [DecidableEq β] (p : σ → β) (t : σ → Fin n) :
    ∏ x : σ × σ, eqf p x t = if ∀ q q', p q = p q' → t q = t q' then 1 else 0 := by
  have e : ∀ x : σ × σ, eqf p x t = if (p x.1 = p x.2 → t x.1 = t x.2) then 1 else 0 := by
    intro x
    unfold eqf
    by_cases h1 : p x.1 = p x.2 <;> by_cases h2 : t x.1 = t x.2 <;> simp [h1, h2]
  simp_rw [e]
  rw [prod_boole]
  congr 1
  exact propext ⟨fun h q q' => h (q, q') (mem_univ _), fun h x _ => h x.1 x.2⟩

lemma card_image_of_kerEq {β : Type*} [DecidableEq β] {t : σ → Fin n} {p : σ → β}
    (h : KerEq t p) : (univ.image t).card = (univ.image p).card := by
  have h1 : univ.image t = (univ.image (fun q => (t q, p q))).image Prod.fst := by
    rw [image_image]; rfl
  have h2 : univ.image p = (univ.image (fun q => (t q, p q))).image Prod.snd := by
    rw [image_image]; rfl
  have hfst : Set.InjOn Prod.fst ((univ.image (fun q => (t q, p q)) : Finset _) : Set (Fin n × β)) := by
    intro x hx y hy hxy
    obtain ⟨q, _, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨q', _, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    simp only at hxy
    simp [hxy, (h q q').1 hxy]
  have hsnd : Set.InjOn Prod.snd ((univ.image (fun q => (t q, p q)) : Finset _) : Set (Fin n × β)) := by
    intro x hx y hy hxy
    obtain ⟨q, _, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨q', _, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    simp only at hxy
    simp [hxy, (h q q').2 hxy]
  rw [h1, h2, card_image_of_injOn hfst, card_image_of_injOn hsnd]

theorem colour_identity (p : σ → σ) (t : σ → Fin n) :
    (∑ κ : Fin n → σ, ∏ q, (if κ (t q) = p q then (1 : ℝ) else 0)) * ∏ x : σ × σ, eqf p x t =
      if KerEq t p then (Fintype.card σ : ℝ) ^ (n - (univ.image p).card) else 0 := by
  rw [colsum_eq, eqp_eq]
  simp_rw [fiber_sum]
  by_cases hk : KerEq t p
  · rw [if_pos hk, if_pos fun q q' hqq' => (hk q q').2 hqq', mul_one]
    have hgood : ∀ x : Fin n, (if univ.filter (fun q => t q = x) = ∅ then (Fintype.card σ : ℝ)
        else if ∀ q ∈ univ.filter (fun q => t q = x), ∀ q' ∈ univ.filter (fun q => t q = x),
          p q = p q' then 1 else 0) =
        if x ∈ univ.image t then 1 else (Fintype.card σ : ℝ) := by
      intro x
      by_cases hx : x ∈ univ.image t
      · have hne : univ.filter (fun q => t q = x) ≠ ∅ := by
          obtain ⟨q, _, hq⟩ := mem_image.1 hx
          exact nonempty_iff_ne_empty.1 ⟨q, mem_filter.2 ⟨mem_univ _, hq⟩⟩
        rw [if_neg hne, if_pos hx, if_pos]
        intro q hq q' hq'
        exact (hk q q').1 ((mem_filter.1 hq).2.trans (mem_filter.1 hq').2.symm)
      · have he : univ.filter (fun q => t q = x) = ∅ := by
          ext q
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro hq
          exact hx (mem_image.2 ⟨q, mem_univ _, hq⟩)
        rw [if_pos he, if_neg hx]
    simp_rw [hgood]
    rw [prod_ite, prod_const_one, one_mul, prod_const, ← card_image_of_kerEq hk]
    congr 1
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin]
    congr 1
    rw [filter_mem_eq_inter, univ_inter]
  · rw [if_neg hk]
    by_cases hpt : ∀ q q', p q = p q' → t q = t q'
    · rw [if_pos hpt, mul_one]
      -- some fibre of `t` meets two classes of `p`
      have : ∃ q q', t q = t q' ∧ p q ≠ p q' := by
        by_contra hc
        push Not at hc
        exact hk fun q q' => ⟨hc q q', hpt q q'⟩
      obtain ⟨q, q', htq, hpq⟩ := this
      refine prod_eq_zero (mem_univ (t q)) ?_
      have hne : univ.filter (fun r => t r = t q) ≠ ∅ :=
        nonempty_iff_ne_empty.1 ⟨q, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
      rw [if_neg hne, if_neg]
      push Not
      exact ⟨q, mem_filter.2 ⟨mem_univ _, rfl⟩, q', mem_filter.2 ⟨mem_univ _, htq.symm⟩, hpq⟩
    · rw [if_neg hpt, mul_zero]

/-! ## 3. Restoring the pattern -/

theorem restore_flat {G : (σ → Fin n) → ℝ} {U : Finset σ} {D : ℝ} (hG : FlatLe G U D)
    (hD : 0 ≤ D) (hσ : 0 < Fintype.card σ) (p : σ → σ) :
    FlatLe (fun t => if KerEq t p then G t else 0) U ((Fintype.card σ : ℝ) ^ Fintype.card σ * D) := by
  set s := Fintype.card σ with hs
  set a := (univ.image p).card with ha
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hσ
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hσ
  set w : ℝ := ((s : ℝ) ^ (n - a))⁻¹ with hw
  have hterm : ∀ κ : Fin n → σ, FlatLe (fun t => (∏ q, (if κ (t q) = p q then (1 : ℝ) else 0)) *
      ((∏ x : σ × σ, eqf p x t) * G t)) U D := fun κ =>
    flat_slots (flat_prod_eq hG hD p univ) hD (fun q k => if κ k = p q then 1 else 0)
      fun q k => by split_ifs <;> simp
  have hsum := flat_sum univ _ U (fun _ => D) fun κ _ => hterm κ
  have hsm := flat_smul hsum w
  refine flat_mono (flat_congr hsm fun t => ?_) ?_
  · have hci := colour_identity (n := n) p t
    rw [← hs, ← ha] at hci
    have e : ∑ κ : Fin n → σ, (∏ q, (if κ (t q) = p q then (1 : ℝ) else 0)) *
        ((∏ x : σ × σ, eqf p x t) * G t) =
        ((∑ κ : Fin n → σ, ∏ q, (if κ (t q) = p q then (1 : ℝ) else 0)) *
          ∏ x : σ × σ, eqf p x t) * G t := by
      rw [sum_mul, sum_mul]; exact sum_congr rfl fun _ _ => by ring
    rw [e, hci]
    split_ifs
    · rw [hw, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs0.ne'), one_mul]
    · simp
  · rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, abs_of_pos
      (inv_pos.2 (pow_pos hs0 _)), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hD
    push_cast
    rw [← hs, mul_comm, ← pow_sub₀ _ hs0.ne' (Nat.sub_le n a)]
    refine pow_le_pow_right₀ hs1 ?_
    have : a ≤ s := by rw [ha, hs]; exact (card_image_le).trans (by simp)
    omega

lemma frob_restore (G : (σ → Fin n) → ℝ) (p : σ → σ) :
    frob (fun t => if KerEq t p then G t else 0) ≤ frob G :=
  frob_le_of_abs fun t => by split_ifs <;> simp

end XorFG.Choi.L4
