import XorFG.Choi.Main4

/-!
# Choi, Theorem 1, assembly part 5: from block tests to the whole level

Blueprint section 4.7, `level_from_blocks`. Source: K. Choi, Zenodo 10.5281/zenodo.25145088,
Section 6, paragraph "From a block test to the whole level".

Colour the sites by `κ : Fin n → Fin k`. Blocks are the colour classes, and the array is the
sign of the desired coefficient. Exact double counting:
* `∑_κ ∑_i 1[κ ∘ i = id] g(i) = k^{n−k} ∑_{i injective} g(i)` (`main_card_good`),
* `∑_{i injective} |ĥ(im i)| = k! L_k` (`main_card_inj_image`),
* every colouring contributes at most `X` (a colouring with an empty block contributes `0`).
Hence `k^{n−k} k! L_k ≤ k^n X`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

variable {n : ℕ}

/-- `k!` injective tuples have a given image of size `k`. -/
lemma main_card_inj_image {k : ℕ} (T : Finset (Fin n)) (hT : T.card = k) :
    (univ.filter (fun i : Fin k → Fin n => Function.Injective i ∧ univ.image i = T)).card =
      k.factorial := by
  classical
  rw [← Fintype.card_subtype]
  have e : {i : Fin k → Fin n // Function.Injective i ∧ univ.image i = T} ≃ (Fin k ≃ T) :=
    { toFun := fun i => Equiv.ofBijective
        (fun a => (⟨i.1 a, by
          have h := mem_image_of_mem i.1 (mem_univ a); rw [i.2.2] at h; exact h⟩ : T))
        ⟨fun a b hab => i.2.1 (congrArg Subtype.val hab), fun t => by
          have ht : t.1 ∈ univ.image i.1 := by rw [i.2.2]; exact t.2
          obtain ⟨a, -, ha⟩ := mem_image.1 ht
          exact ⟨a, Subtype.ext ha⟩⟩
      invFun := fun e => ⟨fun a => (e a : Fin n), Subtype.val_injective.comp e.injective, by
          ext j
          simp only [mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨a, rfl⟩; exact (e a).2
          · intro hj; exact ⟨e.symm ⟨j, hj⟩, by simp⟩⟩
      left_inv := fun i => by ext a; rfl
      right_inv := fun e => by ext a; rfl }
  rw [Fintype.card_congr e]
  have e2 : Fin k ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])).symm
  rw [Fintype.card_equiv e2, Fintype.card_fin]

/-- `k^{n−k}` colourings make an injective `k`-tuple rainbow in order. -/
lemma main_card_good {k : ℕ} (hkn : k ≤ n) (i : Fin k → Fin n) (hi : Function.Injective i) :
    (univ.filter (fun κ : Fin n → Fin k => ∀ a, κ (i a) = a)).card = k ^ (n - k) := by
  classical
  set φ : Fin n → Fin k → ℕ := fun j c => if j ∈ univ.image i then (if i c = j then 1 else 0) else 1
  have hprod : ∀ κ : Fin n → Fin k, ∏ j, φ j (κ j) = if ∀ a, κ (i a) = a then 1 else 0 := by
    intro κ
    have h1 : ∏ j, φ j (κ j) = ∏ j ∈ univ.filter (fun j => j ∈ univ.image i),
        (if i (κ j) = j then 1 else 0) := by
      rw [prod_filter]
    rw [h1, filter_mem_eq_inter, univ_inter, prod_image (fun a _ b _ h => hi h)]
    simp only [hi.eq_iff]
    rw [prod_boole]
    simp
  have hsum : ∀ j, ∑ c, φ j c = if j ∈ univ.image i then 1 else k := by
    intro j
    by_cases hj : j ∈ univ.image i
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hj
      simp only [φ, if_pos hj, hi.eq_iff]
      rw [sum_ite_eq']; simp
    · simp only [φ, if_neg hj, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [card_eq_sum_ones, sum_filter]
  rw [show ∑ κ : Fin n → Fin k, (if ∀ a, κ (i a) = a then 1 else 0) = ∑ κ : Fin n → Fin k, ∏ j, φ j (κ j)
    from sum_congr rfl fun κ _ => (hprod κ).symm]
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin k))) φ
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, prod_congr rfl fun j _ => hsum j, prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

/-- **Block tests to the whole level**: the colouring average with `k!/k^k`. -/
theorem level_from_blocks (f : Omega n → ℝ) {k : ℕ} (hk : 1 ≤ k) (X : ℝ) (hX0 : 0 ≤ X)
    (hX : ∀ (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ), (∀ i, |e i| ≤ 1) →
      |E (unif2 n) (fun ω => f ω * ∑ i ∈ Fintype.piFinset Bk.blk,
          e i * ∏ a, (sgn (ω.1 (i a)) * sgn (ω.2 (i a))))| ≤ X) :
    L1k f k ≤ (k : ℝ) ^ k / k.factorial * X := by
  classical
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  by_cases hkn : n < k
  · have : powersetCard k (univ : Finset (Fin n)) = ∅ :=
      powersetCard_eq_empty.2 (by rw [card_univ, Fintype.card_fin]; exact hkn)
    rw [L1k, this, sum_empty]
    positivity
  push Not at hkn
  set g : (Fin k → Fin n) → ℝ := fun i => |coef f (univ.image i)| with hg
  -- Step 1: one colouring
  have h1 : ∀ κ : Fin n → Fin k, ∑ i, (if ∀ a, κ (i a) = a then g i else 0) ≤ X := by
    intro κ
    set blk : Fin k → Finset (Fin n) := fun a => univ.filter (fun j => κ j = a)
    have hgood_inj : ∀ i : Fin k → Fin n, (∀ a, κ (i a) = a) → Function.Injective i := by
      intro i hi a b hab
      rw [← hi a, ← hi b, hab]
    by_cases hne : ∀ a, (blk a).Nonempty
    · let Bk : Blocks n k := ⟨blk, hne, fun a b hab => by
        refine disjoint_filter.2 fun j _ h1 h2 => hab ?_
        rw [← h1, ← h2]⟩
      set e : (Fin k → Fin n) → ℝ := fun i => etaOpt f (univ.image i)
      have hE := hX Bk e (fun i => abs_etaOpt_le f _)
      have hmem : ∀ i, i ∈ Fintype.piFinset Bk.blk ↔ ∀ a, κ (i a) = a := by
        intro i
        rw [Fintype.mem_piFinset]
        exact forall_congr' fun a => by simp [Bk, blk]
      have hval : E (unif2 n) (fun ω => f ω * ∑ i ∈ Fintype.piFinset Bk.blk,
          e i * ∏ a, (sgn (ω.1 (i a)) * sgn (ω.2 (i a)))) =
          ∑ i, (if ∀ a, κ (i a) = a then g i else 0) := by
        have hfun : (fun ω : Omega n => f ω * ∑ i ∈ Fintype.piFinset Bk.blk,
            e i * ∏ a, (sgn (ω.1 (i a)) * sgn (ω.2 (i a)))) =
            fun ω => ∑ i ∈ Fintype.piFinset Bk.blk,
              e i * (f ω * ∏ a, (sgn (ω.1 (i a)) * sgn (ω.2 (i a)))) := by
          funext ω; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        rw [hfun, E_sum]
        have hterm : ∀ i ∈ Fintype.piFinset Bk.blk,
            E (unif2 n) (fun ω => e i * (f ω * ∏ a, (sgn (ω.1 (i a)) * sgn (ω.2 (i a))))) = g i := by
          intro i hi
          have hinj := hgood_inj i ((hmem i).1 hi)
          rw [E_mul_left]
          have hc : E (unif2 n) (fun ω => f ω * ∏ a, (sgn (ω.1 (i a)) * sgn (ω.2 (i a)))) =
              coef f (univ.image i) := by
            unfold coef
            congr 1; funext ω
            congr 1
            unfold chi
            rw [prod_image (fun a _ b _ h => hinj h), prod_image (fun a _ b _ h => hinj h),
              prod_mul_distrib]
          rw [hc]
          exact etaOpt_mul f _
        rw [sum_congr rfl hterm, ← sum_filter]
        congr 1
        ext i; rw [mem_filter, hmem]; simp
      rw [← hval]
      exact (le_abs_self _).trans hE
    · push Not at hne
      obtain ⟨a, ha⟩ := hne
      refine le_of_eq_of_le (sum_eq_zero fun i _ => ?_) hX0
      rw [if_neg]
      intro hi
      have : i a ∈ blk a := mem_filter.2 ⟨mem_univ _, hi a⟩
      rw [ha] at this
      exact notMem_empty _ this
  -- Step 2: swap and count colourings
  have h2 : ∑ κ : Fin n → Fin k, ∑ i, (if ∀ a, κ (i a) = a then g i else 0) =
      (k : ℝ) ^ (n - k) * ∑ i, (if Function.Injective i then g i else 0) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hi : Function.Injective i
    · rw [main_card_good hkn i hi, if_pos hi]; push_cast; ring
    · rw [if_neg hi, mul_zero]
      have : univ.filter (fun κ : Fin n → Fin k => ∀ a, κ (i a) = a) = ∅ := by
        refine filter_eq_empty_iff.2 fun κ _ hκ => hi ?_
        intro a b hab; rw [← hκ a, ← hκ b, hab]
      rw [this, card_empty, Nat.cast_zero, zero_mul]
  -- Step 3: injective tuples and sets
  have h3 : ∑ i, (if Function.Injective i then g i else 0) = (k.factorial : ℝ) * L1k f k := by
    rw [← sum_filter]
    have hmaps : ∀ i ∈ univ.filter (fun i : Fin k → Fin n => Function.Injective i),
        univ.image i ∈ powersetCard k (univ : Finset (Fin n)) := by
      intro i hi
      rw [mem_filter] at hi
      rw [mem_powersetCard, card_image_of_injective _ hi.2, card_univ, Fintype.card_fin]
      exact ⟨subset_univ _, rfl⟩
    rw [← sum_fiberwise_of_maps_to hmaps, L1k, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [mem_powersetCard] at hT
    have hfib : ∀ i ∈ (univ.filter (fun i : Fin k → Fin n => Function.Injective i)).filter
        (fun i => univ.image i = T), g i = |coef f T| := by
      intro i hi
      rw [mem_filter] at hi
      simp only [hg, hi.2]
    rw [sum_congr rfl hfib, sum_const, nsmul_eq_mul, filter_filter,
      main_card_inj_image T hT.2]
  -- combine
  have hk0 : (0 : ℝ) < (k : ℝ) ^ (n - k) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  have htot : (k : ℝ) ^ (n - k) * ((k.factorial : ℝ) * L1k f k) ≤ (k : ℝ) ^ n * X := by
    rw [← h3, ← h2]
    calc ∑ κ : Fin n → Fin k, ∑ i, (if ∀ a, κ (i a) = a then g i else 0)
        ≤ ∑ _κ : Fin n → Fin k, X := sum_le_sum fun κ _ => h1 κ
      _ = (k : ℝ) ^ n * X := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]; push_cast; ring
  have hkn' : (k : ℝ) ^ n = (k : ℝ) ^ (n - k) * (k : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [hkn', mul_assoc] at htot
  have h4 := le_of_mul_le_mul_left htot hk0
  rw [div_mul_eq_mul_div, le_div_iff₀ hfac]
  linarith

end XorFG.Choi

#print axioms XorFG.Choi.level_from_blocks
