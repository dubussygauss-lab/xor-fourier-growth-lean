import XorFG.Choi.Lemma4Kbar

/-!
# Lemma 4 of Choi (eq. (15)): cumulant tensors with repeated indices

Source: K. Choi, Zenodo 10.5281/zenodo.25145088, Section 4, pp. 7–10. Blueprint Section 4.4.

* `cumT_repeat`: the binary form of (19). If two slots carry the same site,
  `K(t) = − Σ_{X ∋ a, X ∌ b} K(t|X) K(t|Xᶜ)`.
* `expand`: the expansion-tree induction. For every equality pattern there is a tensor on all
  tuples with `Bdd` constant `(s−1)! (2 s₀³ Q)^s` that agrees with the cumulant on that pattern.
* `count_le`: the paper's count `2^{5s+1} s^{7s} ≤ (64 s⁷)^s`.
* `lemma4_frob`, `lemma4_flat`, `lemma4_frobT`, `lemma4_flatT`: eq. (15).
-/

noncomputable section

open Finset MvPowerSeries

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

variable {n : ℕ}

namespace L4

/-! ## 1. The binary repeat identity -/

section Repeat

local notation "𝔸" => MvPowerSeries (Fin n) ℝ

variable {γ : Type*} [DecidableEq γ]

/-- Leibniz rule for a product of two factors along a set of slots. -/
lemma dSet_mul (t : γ → Fin n) (P : Finset γ) (F G : 𝔸) :
    dSet t P (F * G) = ∑ Y ∈ P.powerset, dSet t Y F * dSet t (P \ Y) G := by
  induction P using Finset.induction_on with
  | empty => simp [dSet_empty]
  | insert q P hq ih =>
    rw [dSet_insert t hq, ih, map_sum, sum_powerset_insert hq, ← sum_add_distrib]
    refine sum_congr rfl fun Y hY => ?_
    have hqY : q ∉ Y := fun h => hq (mem_powerset.1 hY h)
    have hqPY : q ∉ P \ Y := fun h => hq (mem_sdiff.1 h).1
    have e1 : insert q P \ Y = insert q (P \ Y) := by
      ext x; simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, h1 ▸ hqY⟩
        · exact ⟨Or.inr h1, h2⟩
    have e2 : insert q P \ insert q Y = P \ Y := by
      ext x; simp only [mem_sdiff, mem_insert, not_or]
      constructor
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact absurd h1 h2
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, fun h => hq (h ▸ h1), h2⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dSet_insert t hqY, e1, e2,
      dSet_insert t hqPY]
    ring

lemma cumT_equiv {S : Finset (Cube n)} (hS : S.Nonempty) {τ σ' : Type*} [Fintype τ]
    [DecidableEq τ] [Fintype σ'] [DecidableEq σ'] (e : τ ≃ σ') (u : σ' → Fin n) :
    cumT S (fun q => u (e q)) = cumT S u := by
  set e' := Fintype.equivFin σ'
  rw [cumT_eq_Kten hS (e.trans e') (fun q => u (e q)), cumT_eq_Kten hS e' u]
  congr 1
  funext j
  simp

lemma cum_insert {S : Finset (Cube n)} (hS : S.Nonempty) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (t : σ → Fin n) {a : σ} {Y : Finset σ} (ha : a ∉ Y) :
    cum S (t a :: Y.toList.map t) = cumT S (fun q : (insert a Y : Finset σ) => t q) := by
  rw [cumT_eq_cum hS]
  apply cum_perm hS
  have := ((toList_insert ha).map t).symm
  simpa using this

/-- Binary form of (19): two slots with the same site. -/
theorem cumT_repeat {S : Finset (Cube n)} (hS : S.Nonempty) {σ : Type*} [Fintype σ]
    [DecidableEq σ] (t : σ → Fin n) {a b : σ} (hab : a ≠ b) (ht : t a = t b) :
    cumT S t = - ∑ X ∈ (univ : Finset (Finset σ)).filter (fun X => a ∈ X ∧ b ∉ X),
      cumT S (fun q : {q // q ∈ X} => t q) * cumT S (fun q : {q // q ∉ X} => t q) := by
  set R := (univ.erase a).erase b with hR
  have haR : a ∉ R := by simp [hR]
  have hbR : b ∉ R := by simp [hR]
  have huniv : (univ : Finset σ).toList.Perm (a :: b :: R.toList) := by
    rw [List.perm_ext_iff_of_nodup (nodup_toList _)]
    · intro x
      simp only [mem_toList, mem_univ, true_iff, List.mem_cons, hR, mem_erase]
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr (Or.inl hxb)
        · exact Or.inr (Or.inr ⟨hxb, hxa, trivial⟩)
    · simp only [List.nodup_cons, List.mem_cons, mem_toList, not_or]
      exact ⟨⟨hab, haR⟩, hbR, nodup_toList _⟩
  -- the cumulant with two leading copies of the repeated site
  have h1 : cumT S t = cum S (t a :: t a :: R.toList.map t) := by
    unfold cumT
    apply cum_perm hS
    have := huniv.map t
    rw [List.map_cons, List.map_cons, ← ht] at this
    exact this
  have h2 : cum S (t a :: t a :: R.toList.map t) =
      - ∑ Y ∈ R.powerset, cum S (t a :: Y.toList.map t) * cum S (t a :: (R \ Y).toList.map t) := by
    show constantCoeff (dList (t a :: R.toList.map t) (lam S (t a))) = _
    rw [dList_cons, pderiv_dList, pderiv_lam_self, dList_neg, sq]
    rw [show dList (R.toList.map t) (lam S (t a) * lam S (t a)) =
      dSet t R (lam S (t a) * lam S (t a)) from rfl, dSet_mul, map_neg, map_sum]
    congr 1
    refine sum_congr rfl fun Y _ => ?_
    rw [map_mul]
    rfl
  rw [h1, h2]
  congr 1
  -- reindex `Y ↦ insert a Y`
  refine sum_nbij' (fun Y => insert a Y) (fun X => X.erase a) ?_ ?_ ?_ ?_ ?_
  · intro Y hY
    simp only [mem_coe, mem_filter, mem_univ, true_and, mem_insert, true_or]
    refine fun h => h.elim (fun h' => hab h'.symm) fun h' => hbR (mem_powerset.1 hY h')
  · intro X hX
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hX
    simp only [mem_coe, mem_powerset]
    intro x hx
    simp only [hR, mem_erase, mem_univ, and_true]
    exact ⟨fun h => hX.2 (h ▸ (mem_erase.1 hx).2), (mem_erase.1 hx).1⟩
  · intro Y hY
    exact erase_insert fun h => haR (mem_powerset.1 hY h)
  · intro X hX
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hX
    exact insert_erase hX.1
  · intro Y hY
    have haY : a ∉ Y := fun h => haR (mem_powerset.1 hY h)
    have hbY : b ∉ R \ Y := fun h => hbR (mem_sdiff.1 h).1
    rw [cum_insert hS t haY, ht, cum_insert hS t hbY]
    congr 1
    have hc : (insert b (R \ Y) : Finset σ) = (insert a Y)ᶜ := by
      ext x
      simp only [mem_insert, mem_sdiff, hR, mem_erase, mem_univ, and_true, mem_compl, not_or]
      constructor
      · rintro (rfl | ⟨⟨hxb, hxa⟩, hxY⟩)
        · exact ⟨fun h => hab h.symm, fun h => hbR (mem_powerset.1 hY h)⟩
        · exact ⟨hxa, hxY⟩
      · rintro ⟨hxa, hxY⟩
        by_cases hxb : x = b
        · exact Or.inl hxb
        · exact Or.inr ⟨⟨hxb, hxa⟩, hxY⟩
    rw [hc]
    exact (cumT_equiv hS (Equiv.subtypeEquivRight (p := fun x => x ∉ insert a Y)
      (q := fun x => x ∈ (insert a Y)ᶜ) fun x => mem_compl.symm)
      (fun q : ((insert a Y)ᶜ : Finset σ) => t q)).symm

end Repeat

/-! ## 2. The sum of the coefficient magnitudes -/

lemma sum_fact_split {σ : Type*} [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) :
    ∑ X ∈ (univ : Finset (Finset σ)).filter (fun X => a ∈ X ∧ b ∉ X),
      (X.card - 1).factorial * (Fintype.card σ - X.card - 1).factorial =
      (Fintype.card σ - 1).factorial := by
  set R := (univ.erase a).erase b with hR
  have haR : a ∉ R := by simp [hR]
  have hbR : b ∉ R := by simp [hR]
  have hRc : R.card + 2 = Fintype.card σ := by
    rw [hR, card_erase_of_mem (by simp [Ne.symm hab]), card_erase_of_mem (mem_univ _), card_univ]
    have : 2 ≤ Fintype.card σ := by
      rw [← card_univ]
      exact le_of_eq_of_le (card_pair hab).symm (card_le_univ _)
    omega
  have e1 : ∑ X ∈ (univ : Finset (Finset σ)).filter (fun X => a ∈ X ∧ b ∉ X),
      (X.card - 1).factorial * (Fintype.card σ - X.card - 1).factorial =
      ∑ Y ∈ R.powerset, Y.card.factorial * (R.card - Y.card).factorial := by
    symm
    refine sum_nbij' (fun Y => insert a Y) (fun X => X.erase a) ?_ ?_ ?_ ?_ ?_
    · intro Y hY
      simp only [mem_coe, mem_filter, mem_univ, true_and, mem_insert, true_or]
      exact fun h => h.elim (fun h' => hab h'.symm) fun h' => hbR (mem_powerset.1 hY h')
    · intro X hX
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hX
      simp only [mem_coe, mem_powerset]
      intro x hx
      simp only [hR, mem_erase, mem_univ, and_true]
      exact ⟨fun h => hX.2 (h ▸ (mem_erase.1 hx).2), (mem_erase.1 hx).1⟩
    · intro Y hY
      exact erase_insert fun h => haR (mem_powerset.1 hY h)
    · intro X hX
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hX
      exact insert_erase hX.1
    · intro Y hY
      have haY : a ∉ Y := fun h => haR (mem_powerset.1 hY h)
      rw [card_insert_of_notMem haY]
      congr 2
      omega
  rw [e1, sum_powerset_apply_card (fun m => m.factorial * (R.card - m).factorial)]
  have e2 : ∀ m ∈ range (R.card + 1), R.card.choose m • (m.factorial * (R.card - m).factorial) =
      R.card.factorial := by
    intro m hm
    rw [smul_eq_mul, ← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (mem_range.1 hm))
  rw [sum_congr rfl e2, sum_const, card_range, smul_eq_mul, ← hRc]
  rw [show R.card + 2 - 1 = R.card + 1 by omega, Nat.factorial_succ]

/-! ## 3. The expansion-tree induction -/

lemma bdd_leaf {S : Finset (Cube n)} {h : ℕ} {Q : ℝ} (hS : S.Nonempty) (hQ : 1 ≤ Q)
    (hc : CleanTo S h Q) {k : ℕ} (hk : 1 ≤ k) (hkh : k ≤ h + 1) :
    Bdd (Kbar S k) ((2 * (k : ℝ) ^ 3 * Q) ^ k) (info S) := by
  have hQ0 : (0 : ℝ) ≤ Q := le_trans zero_le_one hQ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hle : (k : ℝ) ^ (3 * k) * Q ^ k ≤ (2 * (k : ℝ) ^ 3 * Q) ^ k := by
    rw [mul_pow, mul_pow, ← pow_mul]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ (k : ℝ) ^ (3 * k) * Q ^ k := by positivity
    nlinarith
  refine ⟨?_, fun U h1 h2 => flat_mono (kbar_flat hS hQ hc hk hkh U h1 h2) hle,
    fun a i => (kbar_slice hS hQ hc hk hkh a i).trans hle⟩
  refine (kbar_frob hS hQ hc hk hkh).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  -- `√(2k) Q^{k−1} ≤ (2k³Q)^k`
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h2 : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
    have h3 : (1 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by linarith
    calc Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) ≤ Real.sqrt ((2 * ((m + 1 : ℕ) : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := Real.sqrt_sq (by linarith)
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  have h4 : (2 * ((m + 1 : ℕ) : ℝ)) * 1 ≤ (2 * ((m + 1 : ℕ) : ℝ) ^ 3 * Q) := by
    have : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := by
      calc ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith
  have h5 : Q ^ m ≤ (2 * ((m + 1 : ℕ) : ℝ) ^ 3 * Q) ^ m := by
    refine pow_le_pow_left₀ hQ0 ?_ _
    have : (1 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 3 := by
      have := one_le_pow₀ (n := 3) hk1; linarith
    nlinarith
  calc Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * Q ^ m
      ≤ (2 * ((m + 1 : ℕ) : ℝ)) * 1 * (2 * ((m + 1 : ℕ) : ℝ) ^ 3 * Q) ^ m := by
        rw [mul_one]
        exact mul_le_mul h2 h5 (pow_nonneg hQ0 _) (by positivity)
    _ ≤ (2 * ((m + 1 : ℕ) : ℝ) ^ 3 * Q) * (2 * ((m + 1 : ℕ) : ℝ) ^ 3 * Q) ^ m :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by ring

universe u v

/-- The expansion-tree induction (binary form of the paper's tree, p. 8–9). -/
theorem expand {S : Finset (Cube n)} {h : ℕ} {Q : ℝ} (hS : S.Nonempty) (hQ : 1 ≤ Q)
    (hc : CleanTo S h Q) (s0 : ℕ) (hs0 : s0 ≤ h + 1) :
    ∀ (k : ℕ) (σ : Type u) [Fintype σ] [DecidableEq σ], Fintype.card σ = k → 1 ≤ k → k ≤ s0 →
    ∀ {β : Type v} [DecidableEq β] (t0 : σ → β), ∃ G : (σ → Fin n) → ℝ,
      Bdd G (((k - 1).factorial : ℝ) * (2 * (s0 : ℝ) ^ 3 * Q) ^ k) (info S) ∧
      ∀ t, KerEq t t0 → G t = cumT S t := by
  have hQ0 : (0 : ℝ) ≤ Q := le_trans zero_le_one hQ
  set B : ℝ := 2 * (s0 : ℝ) ^ 3 * Q with hB
  have hB0 : 0 ≤ B := by positivity
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro σ _ _ hcard hk hks β _ t0
  by_cases hinj : Function.Injective t0
  · -- a leaf: the tensor on distinct tuples
    set e : σ ≃ Fin k := (Fintype.equivFin σ).trans (finCongr hcard)
    refine ⟨fun t => if Function.Injective t then cumT S t else 0, ?_, ?_⟩
    · have hl := (bdd_leaf hS hQ hc hk (hks.trans hs0)).equiv e.symm
      refine (hl.congr fun t => ?_).mono ?_
      · simp only [Kbar]
        have hi : Function.Injective (fun q => t (e.symm q)) ↔ Function.Injective t :=
          ⟨fun h' a b hab => e.injective (h' (by simp [hab])), fun h' => h'.comp e.symm.injective⟩
        rw [cumT_eq_Kten hS e t]
        simp only [hi]
        rfl
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have h1 : (2 * (k : ℝ) ^ 3 * Q) ^ k ≤ B ^ k := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : (k : ℝ) ^ 3 ≤ (s0 : ℝ) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hks) 3
          rw [hB]; nlinarith
        have h2 : (1 : ℝ) ≤ ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        nlinarith [pow_nonneg hB0 k]
    · intro t ht
      have : Function.Injective t := fun a b hab => hinj ((ht a b).1 hab)
      simp [this]
  · -- a node: two slots with the same label
    obtain ⟨a, b, hab0, hab⟩ : ∃ a b, t0 a = t0 b ∧ a ≠ b := by
      unfold Function.Injective at hinj; push Not at hinj; exact hinj
    set filt := (univ : Finset (Finset σ)).filter (fun X => a ∈ X ∧ b ∉ X) with hfilt
    have hex : ∀ X : Finset σ, ∃ (G0 : ({q // q ∈ X} → Fin n) → ℝ)
        (G1 : ({q // q ∉ X} → Fin n) → ℝ), a ∈ X ∧ b ∉ X →
        Bdd G0 (((X.card - 1).factorial : ℝ) * B ^ X.card) (info S) ∧
        (∀ t, KerEq t (fun q : {q // q ∈ X} => t0 q) → G0 t = cumT S t) ∧
        Bdd G1 (((k - X.card - 1).factorial : ℝ) * B ^ (k - X.card)) (info S) ∧
        (∀ t, KerEq t (fun q : {q // q ∉ X} => t0 q) → G1 t = cumT S t) := by
      intro X
      by_cases hX : a ∈ X ∧ b ∉ X
      · have hc0 : Fintype.card {q // q ∈ X} = X.card := Fintype.card_coe X
        have hc1 : Fintype.card {q // q ∉ X} = k - X.card := by
          rw [Fintype.card_subtype, ← hcard]
          have : univ.filter (fun q => q ∉ X) = Xᶜ := by ext; simp
          rw [this, card_compl]
        have hXk : X.card < k := by
          rw [← hcard, ← card_univ]
          exact card_lt_card ⟨subset_univ _, fun h' => hX.2 (h' (mem_univ b))⟩
        have hX1 : 1 ≤ X.card := card_pos.2 ⟨a, hX.1⟩
        obtain ⟨G0, hG0, hG0'⟩ := ih X.card hXk {q // q ∈ X} hc0 hX1 (by omega)
          (fun q : {q // q ∈ X} => t0 q)
        obtain ⟨G1, hG1, hG1'⟩ := ih (k - X.card) (by omega) {q // q ∉ X} hc1 (by omega)
          (by omega) (fun q : {q // q ∉ X} => t0 q)
        exact ⟨G0, G1, fun _ => ⟨hG0, hG0', hG1, hG1'⟩⟩
      · exact ⟨fun _ => 0, fun _ => 0, fun h' => absurd h' hX⟩
    choose G0 G1 hG using hex
    -- the node tensor
    let term : Finset σ → (σ → Fin n) → ℝ := fun X t =>
      if h' : a ∈ X ∧ b ∉ X then
        join (G0 X) (G1 X) ⟨a, h'.1⟩ ⟨b, h'.2⟩ (fun q => t (Equiv.sumCompl (· ∈ X) q))
      else 0
    refine ⟨fun t => (-1) * ∑ X ∈ filt, term X t, ?_, ?_⟩
    · have hterm : ∀ X ∈ filt, Bdd (term X) (((X.card - 1).factorial : ℝ) * B ^ X.card *
          (((k - X.card - 1).factorial : ℝ) * B ^ (k - X.card))) (info S) := by
        intro X hX
        have hX' : a ∈ X ∧ b ∉ X := (mem_filter.1 hX).2
        obtain ⟨h0, -, h1, -⟩ := hG X hX'
        have hj := (join_bdd h0 h1 (by positivity) (by positivity) ⟨a, hX'.1⟩ ⟨b, hX'.2⟩).equiv
          (Equiv.sumCompl (· ∈ X))
        refine hj.congr fun t => ?_
        simp only [term, dif_pos hX']
      have hsum := (Bdd.sum filt term _ hterm).smul (-1)
      refine hsum.mono ?_
      rw [abs_neg, abs_one, one_mul]
      have e : ∀ X ∈ filt, ((X.card - 1).factorial : ℝ) * B ^ X.card *
          (((k - X.card - 1).factorial : ℝ) * B ^ (k - X.card)) =
          (((X.card - 1).factorial * (k - X.card - 1).factorial : ℕ) : ℝ) * B ^ k := by
        intro X hX
        have hXk : X.card ≤ k := by
          rw [← hcard, ← card_univ]; exact card_le_univ _
        push_cast
        rw [show B ^ k = B ^ X.card * B ^ (k - X.card) by rw [← pow_add]; congr 1; omega]
        ring
      rw [sum_congr rfl e, ← sum_mul, ← Nat.cast_sum, hfilt]
      have := sum_fact_split (σ := σ) hab
      rw [hcard] at this
      rw [this]
    · intro t ht
      have htab : t a = t b := (ht a b).2 hab0
      show (-1 : ℝ) * ∑ X ∈ filt, term X t = cumT S t
      rw [cumT_repeat hS t hab htab, neg_one_mul]
      congr 1
      refine sum_congr rfl fun X hX => ?_
      have hX' : a ∈ X ∧ b ∉ X := (mem_filter.1 hX).2
      obtain ⟨-, h0', -, h1'⟩ := hG X hX'
      simp only [term, dif_pos hX']
      show (if t a = t b then G0 X (fun x => t x) * G1 X (fun x => t x) else 0) = _
      rw [if_pos htab, h0' _ (fun q q' => ht q q'), h1' _ (fun q q' => ht q q')]


/-! ## 4. Canonical equality patterns -/

section Canon

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A canonical element of a nonempty finite set (the least one in a fixed enumeration). -/
def minE (A : Finset σ) (hA : A.Nonempty) : σ :=
  (Fintype.equivFin σ).symm ((A.image (Fintype.equivFin σ)).min' (hA.image _))

lemma minE_mem (A : Finset σ) (hA : A.Nonempty) : minE A hA ∈ A := by
  obtain ⟨x, hx, hex⟩ := mem_image.1 (min'_mem (A.image (Fintype.equivFin σ)) (hA.image _))
  unfold minE
  rw [← hex, Equiv.symm_apply_apply]
  exact hx

lemma minE_congr {A A' : Finset σ} (hA : A.Nonempty) (hA' : A'.Nonempty) (h : A = A') :
    minE A hA = minE A' hA' := by
  subst h; rfl

/-- The canonical representative of the equality pattern of `t`. -/
def canon (t : σ → Fin n) : σ → σ := fun q =>
  minE (univ.filter (fun q' => t q' = t q)) ⟨q, by simp⟩

lemma canon_spec (t : σ → Fin n) (q : σ) : t (canon t q) = t q :=
  (mem_filter.1 (minE_mem (univ.filter (fun q' => t q' = t q)) ⟨q, by simp⟩)).2

lemma kerEq_canon (t : σ → Fin n) : KerEq t (canon t) := by
  intro q q'
  constructor
  · intro h
    exact minE_congr _ _ (filter_congr fun x _ => by rw [h])
  · intro h
    rw [← canon_spec t q, ← canon_spec t q', h]

lemma canon_congr {t t' : σ → Fin n} (h : ∀ q q', t q = t q' ↔ t' q = t' q') :
    canon t = canon t' := by
  funext q
  exact minE_congr _ _ (filter_congr fun x _ => h x q)

end Canon

/-! ## 5. Constants -/

lemma const_le {s : ℕ} (hs : 1 ≤ s) {Q : ℝ} (hQ : 0 ≤ Q) :
    (s : ℝ) ^ s * ((s : ℝ) ^ s * (((s - 1).factorial : ℝ) * (2 * (s : ℝ) ^ 3 * Q) ^ s)) ≤
      (64 * (s : ℝ) ^ 7 * Q) ^ s := by
  have hf : (((s - 1).factorial : ℕ) : ℝ) ≤ (s : ℝ) ^ s := fact_le_pow_self (Nat.sub_le s 1)
  have hx : (1 : ℝ) ≤ (s : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast hs)
  have h2 : (2 : ℝ) ^ s ≤ 64 ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
  set x := (s : ℝ) ^ s with hxdef
  have e1 : (2 * (s : ℝ) ^ 3 * Q) ^ s = 2 ^ s * x ^ 3 * Q ^ s := by
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm 3 s, pow_mul]
  have e2 : (64 * (s : ℝ) ^ 7 * Q) ^ s = 64 ^ s * x ^ 7 * Q ^ s := by
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm 7 s, pow_mul]
  rw [e1, e2]
  have hq : 0 ≤ Q ^ s := pow_nonneg hQ s
  have h2' : 0 ≤ (2 : ℝ) ^ s := by positivity
  have hx0 : 0 ≤ x := by linarith
  have hfac0 : (0 : ℝ) ≤ ((s - 1).factorial : ℝ) := Nat.cast_nonneg _
  calc x * (x * (((s - 1).factorial : ℝ) * (2 ^ s * x ^ 3 * Q ^ s)))
      ≤ x * (x * (x * (2 ^ s * x ^ 3 * Q ^ s))) := by
        gcongr
    _ = 2 ^ s * x ^ 6 * Q ^ s := by ring
    _ ≤ 64 ^ s * x ^ 7 * Q ^ s := by
        have : x ^ 6 ≤ x ^ 7 := pow_le_pow_right₀ hx (by norm_num)
        gcongr

end L4

/-! ## 6. Lemma 4 -/

/-- The paper's count `(2s³)^s s^s (2^{4s+1} s^s) s^s s^s = 2^{5s+1} s^{7s} ≤ (64 s⁷)^s`. -/
theorem count_le {s : ℕ} (hs : 1 ≤ s) :
    (2 : ℝ) ^ (5 * s + 1) * (s : ℝ) ^ (7 * s) ≤ (64 * (s : ℝ) ^ 7) ^ s := by
  rw [mul_pow, ← pow_mul, show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul, mul_comm 7 s]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

/-- The paper's count with the leaf constant `(2s³Q)^s` and the colouring cost included. -/
theorem count_eq {s : ℕ} (Q : ℝ) :
    (2 * (s : ℝ) ^ 3 * Q) ^ s * (s : ℝ) ^ s * ((2 : ℝ) ^ (4 * s + 1) * (s : ℝ) ^ s) *
      (s : ℝ) ^ s * (s : ℝ) ^ s = (2 : ℝ) ^ (5 * s + 1) * (s : ℝ) ^ (7 * s) * Q ^ s := by
  rw [mul_pow, mul_pow, ← pow_mul]
  rw [show 5 * s + 1 = s + (4 * s + 1) by ring, show 7 * s = 3 * s + s + s + s + s by ring]
  simp only [pow_add]
  ring

variable {S : Finset (Cube n)} {h : ℕ} {Q : ℝ}

open L4 in
theorem lemma4_frobT (hS : S.Nonempty) (hQ : 1 ≤ Q) (hc : CleanTo S h Q) {σ : Type*} [Fintype σ]
    [DecidableEq σ] (hs : 1 ≤ Fintype.card σ) (hsh : Fintype.card σ ≤ h + 1) :
    frob (fun u : σ → Fin n => cumT S u)
      ≤ (64 * (Fintype.card σ : ℝ) ^ 7 * Q) ^ Fintype.card σ * Real.sqrt (info S) := by
  set s := Fintype.card σ with hsdef
  have hQ0 : (0 : ℝ) ≤ Q := le_trans zero_le_one hQ
  set P : ℝ := ((s - 1).factorial : ℝ) * (2 * (s : ℝ) ^ 3 * Q) ^ s with hP
  have hP0 : 0 ≤ P := by positivity
  have hex : ∀ p : σ → σ, ∃ G : (σ → Fin n) → ℝ, Bdd G P (info S) ∧
      ∀ t, KerEq t p → G t = cumT S t := fun p =>
    expand hS hQ hc s hsh s σ rfl hs le_rfl p
  choose G hG using hex
  set Pset : Finset (σ → σ) := univ.image (canon (n := n) (σ := σ)) with hPset
  have hdec : ∀ t, cumT S t = ∑ p ∈ Pset, (if KerEq t p then G p t else 0) := by
    intro t
    rw [sum_eq_single (canon t)]
    · rw [if_pos (kerEq_canon t), (hG (canon t)).2 t (kerEq_canon t)]
    · intro p hp hne
      rw [if_neg]
      intro hk
      obtain ⟨t', _, rfl⟩ := mem_image.1 hp
      apply hne
      refine canon_congr fun q q' => ?_
      rw [hk q q', ← kerEq_canon t' q q']
    · intro h'
      exact absurd (mem_image_of_mem _ (mem_univ t)) h'
  have hcard : (Pset.card : ℝ) ≤ (s : ℝ) ^ s := by
    have := card_image_le (s := (univ : Finset (σ → Fin n))) (f := canon (n := n) (σ := σ))
    have h2 : Pset.card ≤ Fintype.card (σ → σ) := card_le_univ _
    rw [Fintype.card_fun] at h2
    exact_mod_cast h2
  rw [show (fun u : σ → Fin n => cumT S u) = fun t => ∑ p ∈ Pset,
    (if KerEq t p then G p t else 0) from funext hdec]
  refine (frob_sum_le Pset _).trans ?_
  calc ∑ p ∈ Pset, frob (fun t => if KerEq t p then G p t else 0)
      ≤ ∑ _p ∈ Pset, P * Real.sqrt (info S) :=
        sum_le_sum fun p _ => (frob_restore (G p) p).trans (hG p).1.fr
    _ = Pset.card * (P * Real.sqrt (info S)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (s : ℝ) ^ s * (P * Real.sqrt (info S)) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hP0 (Real.sqrt_nonneg _))
    _ = ((s : ℝ) ^ s * P) * Real.sqrt (info S) := by ring
    _ ≤ (64 * (s : ℝ) ^ 7 * Q) ^ s * Real.sqrt (info S) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        refine le_trans ?_ (const_le hs hQ0)
        have hx : (1 : ℝ) ≤ (s : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast hs)
        have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hP0 hx)
          (pow_nonneg (Nat.cast_nonneg s) s)
        exact this

open L4 in
theorem lemma4_flatT (hS : S.Nonempty) (hQ : 1 ≤ Q) (hc : CleanTo S h Q) {σ : Type*} [Fintype σ]
    [DecidableEq σ] (hs : 1 ≤ Fintype.card σ) (hsh : Fintype.card σ ≤ h + 1) (U : Finset σ)
    (hU : U.Nonempty) (hU' : U ≠ univ) :
    FlatLe (fun u : σ → Fin n => cumT S u) U ((64 * (Fintype.card σ : ℝ) ^ 7 * Q) ^ Fintype.card σ) := by
  set s := Fintype.card σ with hsdef
  have hQ0 : (0 : ℝ) ≤ Q := le_trans zero_le_one hQ
  set P : ℝ := ((s - 1).factorial : ℝ) * (2 * (s : ℝ) ^ 3 * Q) ^ s with hP
  have hP0 : 0 ≤ P := by positivity
  have hex : ∀ p : σ → σ, ∃ G : (σ → Fin n) → ℝ, Bdd G P (info S) ∧
      ∀ t, KerEq t p → G t = cumT S t := fun p =>
    expand hS hQ hc s hsh s σ rfl hs le_rfl p
  choose G hG using hex
  set Pset : Finset (σ → σ) := univ.image (canon (n := n) (σ := σ)) with hPset
  have hdec : ∀ t, ∑ p ∈ Pset, (if KerEq t p then G p t else 0) = cumT S t := by
    intro t
    rw [sum_eq_single (canon t)]
    · rw [if_pos (kerEq_canon t), (hG (canon t)).2 t (kerEq_canon t)]
    · intro p hp hne
      rw [if_neg]
      intro hk
      obtain ⟨t', _, rfl⟩ := mem_image.1 hp
      apply hne
      refine canon_congr fun q q' => ?_
      rw [hk q q', ← kerEq_canon t' q q']
    · intro h'
      exact absurd (mem_image_of_mem _ (mem_univ t)) h'
  have hcard : (Pset.card : ℝ) ≤ (s : ℝ) ^ s := by
    have h2 : Pset.card ≤ Fintype.card (σ → σ) := card_le_univ _
    rw [Fintype.card_fun] at h2
    exact_mod_cast h2
  have hterm : ∀ p ∈ Pset, FlatLe (fun t => if KerEq t p then G p t else 0) U ((s : ℝ) ^ s * P) :=
    fun p _ => restore_flat ((hG p).1.fl U hU hU') hP0 hs p
  refine flat_congr (flat_mono (flat_sum Pset _ U _ hterm) ?_) hdec
  rw [sum_const, nsmul_eq_mul]
  calc (Pset.card : ℝ) * ((s : ℝ) ^ s * P) ≤ (s : ℝ) ^ s * ((s : ℝ) ^ s * P) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hP0)
    _ ≤ _ := const_le hs hQ0

theorem lemma4_frob (hS : S.Nonempty) (hQ : 1 ≤ Q) (hc : CleanTo S h Q) {s : ℕ} (hs : 1 ≤ s)
    (hsh : s ≤ h + 1) :
    frob (Kten S s) ≤ (64 * (s : ℝ) ^ 7 * Q) ^ s * Real.sqrt (info S) := by
  have h1 := lemma4_frobT hS hQ hc (σ := Fin s) (by rw [Fintype.card_fin]; exact hs)
    (by rw [Fintype.card_fin]; exact hsh)
  rw [Fintype.card_fin] at h1
  have e : (fun u : Fin s → Fin n => cumT S u) = Kten S s := by
    funext u
    rw [cumT_eq_Kten hS (Equiv.refl _) u]
    rfl
  rwa [e] at h1

theorem lemma4_flat (hS : S.Nonempty) (hQ : 1 ≤ Q) (hc : CleanTo S h Q) {s : ℕ} (hs : 1 ≤ s)
    (hsh : s ≤ h + 1) (U : Finset (Fin s)) (hU : U.Nonempty) (hU' : U ≠ univ) :
    FlatLe (Kten S s) U ((64 * (s : ℝ) ^ 7 * Q) ^ s) := by
  have h1 := lemma4_flatT hS hQ hc (σ := Fin s) (by rw [Fintype.card_fin]; exact hs)
    (by rw [Fintype.card_fin]; exact hsh) U hU hU'
  rw [Fintype.card_fin] at h1
  have e : (fun u : Fin s → Fin n => cumT S u) = Kten S s := by
    funext u
    rw [cumT_eq_Kten hS (Equiv.refl _) u]
    rfl
  rwa [e] at h1

end XorFG.Choi

#print axioms XorFG.Choi.kbar_frob
#print axioms XorFG.Choi.kbar_flat
#print axioms XorFG.Choi.kbar_slice
#print axioms XorFG.Choi.lemma4_frob
#print axioms XorFG.Choi.lemma4_flat
#print axioms XorFG.Choi.lemma4_frobT
#print axioms XorFG.Choi.lemma4_flatT
#print axioms XorFG.Choi.count_le
#print axioms XorFG.Choi.count_eq
#print axioms XorFG.Choi.L4.expand
#print axioms XorFG.Choi.L4.join_bdd
#print axioms XorFG.Choi.L4.cumT_repeat
#print axioms XorFG.Choi.L4.sum_fact_split
#print axioms XorFG.Choi.L4.colour_identity
#print axioms XorFG.Choi.L4.restore_flat
#print axioms XorFG.Choi.L4.Pt_flat
