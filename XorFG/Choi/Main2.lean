import XorFG.Choi.Main1

/-!
# Choi, Theorem 1, assembly part 2: the refined family and eq. (20)

Blueprint section 4.7. Source: K. Choi, Zenodo 10.5281/zenodo.25145088, Section 5, eq. (20).

Both sides of every rectangle of positive weight are refined with `refinement_lemma`.
The refined cells are indexed by `Σ j : {j // 0 < w j}, cellsA j × cellsB j` and keep the
labels. The moment bound uses `ℓ ≤ 1 + 4 ln W + 4 V₀ + 4 U₁ + 4 U₂`, where
`V₀ = (L₀ − ln W)₊` and `U_i` are the excesses of (11), each with tail `≤ e^{-u}`,
Minkowski, and `rmom_le_of_tail` (`‖X‖_q ≤ 6q`). This gives `‖ℓ‖_q ≤ 4c + 72q`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

variable {n : ℕ}

/-- The cell law `w |R| / 4^n` of a family with positive weights. -/
def CleanFrac.law {κ : Type} [Fintype κ] {h : ℕ} {Q : ℝ} (Pc : CleanFrac n κ h Q) : FinProb κ where
  μ := Pc.rho
  pos := fun c => by
    unfold FracPart.rho
    have h1 := Pc.w_pos c
    have h2 : (0 : ℝ) < (Pc.A c).card := by exact_mod_cast (Pc.A_ne c).card_pos
    have h3 : (0 : ℝ) < (Pc.B c).card := by exact_mod_cast (Pc.B_ne c).card_pos
    positivity
  sum_one := sum_rho Pc.toFracPart

section Refined

variable {ι : Type} [Fintype ι]

/-- Indices of rectangles with positive weight. -/
abbrev main_J (P : FracPart n ι) := {j : ι // 0 < P.w j}

/-- The chosen refinement of the `A`-side of rectangle `j`. -/
def main_RA (P : FracPart n ι) {h : ℕ} (hh : 1 ≤ h) (j : ι) : SideRef (P.A j) h (Qpar h) :=
  Classical.choice (refinement_lemma (P.A_ne j) hh)

/-- The chosen refinement of the `B`-side of rectangle `j`. -/
def main_RB (P : FracPart n ι) {h : ℕ} (hh : 1 ≤ h) (j : ι) : SideRef (P.B j) h (Qpar h) :=
  Classical.choice (refinement_lemma (P.B_ne j) hh)

/-- Index type of the refined cells. -/
abbrev main_K (P : FracPart n ι) {h : ℕ} (hh : 1 ≤ h) :=
  Σ j : main_J P, {a // a ∈ (main_RA P hh j.1).P.parts} × {b // b ∈ (main_RB P hh j.1).P.parts}

lemma main_sum_parts_ind {A : Finset (Cube n)} (Pt : Finpartition A) (x : Cube n) :
    ∑ a : {a // a ∈ Pt.parts}, (if x ∈ a.1 then (1 : ℝ) else 0) = if x ∈ A then 1 else 0 := by
  rw [Finset.sum_coe_sort Pt.parts (fun a => if x ∈ a then (1 : ℝ) else 0)]
  have h1 : ∀ a ∈ Pt.parts, (if x ∈ a then (1 : ℝ) else 0) = ∑ x' ∈ a, if x' = x then 1 else 0 :=
    fun a _ => by rw [Finset.sum_ite_eq']
  have h2 := Finset.sum_biUnion (f := fun x' => if x' = x then (1 : ℝ) else 0) Pt.disjoint
  rw [Pt.biUnion_parts] at h2
  simp only [id] at h2
  rw [sum_congr rfl h1, ← h2, Finset.sum_ite_eq']

lemma main_sum_parts_card {A : Finset (Cube n)} (Pt : Finpartition A) :
    ∑ a : {a // a ∈ Pt.parts}, ((a.1.card : ℕ) : ℝ) = A.card := by
  rw [Finset.sum_coe_sort Pt.parts (fun a => ((a.card : ℕ) : ℝ))]
  exact_mod_cast Pt.sum_card_parts

lemma main_sum_J (P : FracPart n ι) (g : ι → ℝ) (hg : ∀ j, P.w j = 0 → g j = 0) :
    ∑ j : main_J P, g j.1 = ∑ j, g j := by
  rw [← Finset.sum_subtype (univ.filter (fun j => 0 < P.w j)) (fun j => by simp) g]
  refine Finset.sum_filter_of_ne fun j _ hj => ?_
  by_contra hc
  exact hj (hg j (le_antisymm (not_lt.1 hc) (P.w_nonneg j)))

lemma main_rind_eq (A B : Finset (Cube n)) (ω : Omega n) :
    rind A B ω = (if ω.1 ∈ A then 1 else 0) * (if ω.2 ∈ B then 1 else 0) := by
  unfold rind
  by_cases h1 : ω.1 ∈ A <;> by_cases h2 : ω.2 ∈ B <;> simp [h1, h2]

lemma main_sum_K (P : FracPart n ι) {h : ℕ} (hh : 1 ≤ h) (F : main_K P hh → ℝ) :
    ∑ c, F c = ∑ j : main_J P, ∑ a : {a // a ∈ (main_RA P hh j.1).P.parts},
      ∑ b : {b // b ∈ (main_RB P hh j.1).P.parts}, F ⟨j, (a, b)⟩ := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]

/-- `∑_{cells} w 1_R = ∑_j w_j 1_{R_j}` and the same with labels. -/
lemma main_sum_cells (P : FracPart n ι) {h : ℕ} (hh : 1 ≤ h) (v : ι → ℝ) (ω : Omega n) :
    ∑ c : main_K P hh, v c.1.1 * rind c.2.1.1 c.2.2.1 ω = ∑ j : main_J P, v j.1 * rind (P.A j) (P.B j) ω := by
  rw [main_sum_K]
  refine sum_congr rfl fun j _ => ?_
  rw [main_rind_eq, ← main_sum_parts_ind (main_RA P hh j.1).P ω.1,
    ← main_sum_parts_ind (main_RB P hh j.1).P ω.2, sum_mul, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [main_rind_eq]

/-- The refined family. -/
def main_refined (P : FracPart n ι) {h : ℕ} (hh : 1 ≤ h) : CleanFrac n (main_K P hh) h (Qpar h) where
  A c := c.2.1.1
  B c := c.2.2.1
  w c := P.w c.1.1
  a c := P.a c.1.1
  A_ne c := (main_RA P hh c.1.1).P.nonempty_of_mem_parts c.2.1.2
  B_ne c := (main_RB P hh c.1.1).P.nonempty_of_mem_parts c.2.2.2
  w_nonneg c := P.w_nonneg _
  a_abs c := P.a_abs _
  cover ω := by
    rw [main_sum_cells P hh P.w ω, main_sum_J P (fun j => P.w j * rind (P.A j) (P.B j) ω)
      (fun j hj => by rw [hj, zero_mul])]
    exact P.cover ω
  w_pos c := c.1.2
  cleanA c := (main_RA P hh c.1.1).clean _ c.2.1.2
  cleanB c := (main_RB P hh c.1.1).clean _ c.2.2.2

lemma main_refined_fn (P : FracPart n ι) {h : ℕ} (hh : 1 ≤ h) :
    (main_refined P hh).toFracPart.fn = P.fn := by
  funext ω
  unfold FracPart.fn
  have := main_sum_cells P hh (fun j => P.w j * P.a j) ω
  change ∑ c : main_K P hh, P.w c.1.1 * P.a c.1.1 * rind c.2.1.1 c.2.2.1 ω = _
  rw [this, main_sum_J P (fun j => P.w j * P.a j * rind (P.A j) (P.B j) ω)
    (fun j hj => by rw [hj, zero_mul, zero_mul])]

/-- Expectations under the cell law, decomposed along the refinement. -/
lemma main_E_law (P : FracPart n ι) {h : ℕ} (hh : 1 ≤ h) (G : main_K P hh → ℝ) :
    E (main_refined P hh).law G = ∑ j : main_J P, P.w j.1 / 4 ^ n *
      ∑ a : {a // a ∈ (main_RA P hh j.1).P.parts}, ∑ b : {b // b ∈ (main_RB P hh j.1).P.parts},
        (((a.1.card : ℕ) : ℝ) * ((b.1.card : ℕ) : ℝ)) * G ⟨j, (a, b)⟩ := by
  rw [E_real, main_sum_K]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  change P.w j.1 * (((a.1.card : ℕ) : ℝ) * ((b.1.card : ℕ) : ℝ)) / 4 ^ n * G ⟨j, (a, b)⟩ = _
  ring

lemma main_markov {Ω : Type*} [Fintype Ω] (Pr : FinProb Ω) {Y : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω) {t : ℝ}
    (ht : 0 < t) : ∑ ω, Pr.μ ω * (if t < Y ω then 1 else 0) ≤ E Pr Y / t := by
  rw [E_real, sum_div]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Pr.nonneg ω)
  split_ifs with h
  · rw [le_div_iff₀ ht, one_mul]; exact h.le
  · exact div_nonneg (hY ω) ht.le

/-- The tail of the excess of the `A`-side, from (11). -/
lemma main_tail_U1 (P : FracPart n ι) {h : ℕ} (hh : 1 ≤ h) (m : ℕ) :
    ∑ c, (main_refined P hh).law.μ c *
      (if (m : ℝ) < max (info c.2.1.1 / 4 - info (P.A c.1.1)) 0 then 1 else 0) ≤ Real.exp (-m) := by
  have h := main_E_law P hh (fun c => if (m : ℝ) < max (info c.2.1.1 / 4 - info (P.A c.1.1)) 0
    then 1 else 0)
  rw [E_real] at h
  rw [h]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : ∀ j : main_J P,
      ∑ a : {a // a ∈ (main_RA P hh j.1).P.parts}, ∑ b : {b // b ∈ (main_RB P hh j.1).P.parts},
        (((a.1.card : ℕ) : ℝ) * ((b.1.card : ℕ) : ℝ)) *
          (if (m : ℝ) < max (info a.1 / 4 - info (P.A j.1)) 0 then 1 else 0)
      ≤ Real.exp (-m) * (((P.A j.1).card : ℝ) * (P.B j.1).card) := by
    intro j
    have hcond : ∀ a : Finset (Cube n), ((m : ℝ) < max (info a / 4 - info (P.A j.1)) 0) ↔
        4 * (info (P.A j.1) + m) < info a := by
      intro a
      constructor
      · intro h1
        have : (m : ℝ) < info a / 4 - info (P.A j.1) := by
          rcases le_or_gt (info a / 4 - info (P.A j.1)) 0 with h2 | h2
          · rw [max_eq_right h2] at h1; linarith
          · rwa [max_eq_left h2.le] at h1
        linarith
      · intro h1
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hsum : ∑ a : {a // a ∈ (main_RA P hh j.1).P.parts}, ∑ b : {b // b ∈ (main_RB P hh j.1).P.parts},
        (((a.1.card : ℕ) : ℝ) * ((b.1.card : ℕ) : ℝ)) *
          (if (m : ℝ) < max (info a.1 / 4 - info (P.A j.1)) 0 then 1 else 0)
        = (∑ a ∈ (main_RA P hh j.1).P.parts.filter (fun c => 4 * (info (P.A j.1) + m) < info c),
            ((a.card : ℕ) : ℝ)) * (P.B j.1).card := by
      rw [← main_sum_parts_card (main_RB P hh j.1).P, sum_filter,
        ← Finset.sum_coe_sort (main_RA P hh j.1).P.parts
          (fun a => if 4 * (info (P.A j.1) + m) < info a then ((a.card : ℕ) : ℝ) else 0), sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      by_cases hc : 4 * (info (P.A j.1) + m) < info a.1
      · rw [if_pos ((hcond a.1).2 hc), if_pos hc]; ring
      · rw [if_neg (fun h' => hc ((hcond a.1).1 h')), if_neg hc]; ring
    rw [hsum]
    have ht := (main_RA P hh j.1).tail m hm0
    calc (∑ a ∈ (main_RA P hh j.1).P.parts.filter (fun c => 4 * (info (P.A j.1) + m) < info c),
            ((a.card : ℕ) : ℝ)) * (P.B j.1).card
        ≤ Real.exp (-m) * (P.A j.1).card * (P.B j.1).card :=
          mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
      _ = _ := by ring
  calc ∑ j : main_J P, P.w j.1 / 4 ^ n * ∑ a : {a // a ∈ (main_RA P hh j.1).P.parts},
          ∑ b : {b // b ∈ (main_RB P hh j.1).P.parts},
            (((a.1.card : ℕ) : ℝ) * ((b.1.card : ℕ) : ℝ)) *
              (if (m : ℝ) < max (info a.1 / 4 - info (P.A j.1)) 0 then 1 else 0)
      ≤ ∑ j : main_J P, P.w j.1 / 4 ^ n * (Real.exp (-m) * (((P.A j.1).card : ℝ) * (P.B j.1).card)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (key j) (div_nonneg (P.w_nonneg _) (by positivity))
    _ = Real.exp (-m) * ∑ j : main_J P, P.rho j.1 := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        unfold FracPart.rho; ring
    _ ≤ Real.exp (-m) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [main_sum_J P P.rho (fun j hj => by unfold FracPart.rho; rw [hj]; ring), sum_rho]
    _ = Real.exp (-m) := mul_one _

/-- The tail of the excess of the `B`-side, from (11). -/
lemma main_tail_U2 (P : FracPart n ι) {h : ℕ} (hh : 1 ≤ h) (m : ℕ) :
    ∑ c, (main_refined P hh).law.μ c *
      (if (m : ℝ) < max (info c.2.2.1 / 4 - info (P.B c.1.1)) 0 then 1 else 0) ≤ Real.exp (-m) := by
  have h := main_E_law P hh (fun c => if (m : ℝ) < max (info c.2.2.1 / 4 - info (P.B c.1.1)) 0
    then 1 else 0)
  rw [E_real] at h
  rw [h]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : ∀ j : main_J P,
      ∑ a : {a // a ∈ (main_RA P hh j.1).P.parts}, ∑ b : {b // b ∈ (main_RB P hh j.1).P.parts},
        (((a.1.card : ℕ) : ℝ) * ((b.1.card : ℕ) : ℝ)) *
          (if (m : ℝ) < max (info b.1 / 4 - info (P.B j.1)) 0 then 1 else 0)
      ≤ Real.exp (-m) * (((P.A j.1).card : ℝ) * (P.B j.1).card) := by
    intro j
    have hcond : ∀ b : Finset (Cube n), ((m : ℝ) < max (info b / 4 - info (P.B j.1)) 0) ↔
        4 * (info (P.B j.1) + m) < info b := by
      intro b
      constructor
      · intro h1
        have : (m : ℝ) < info b / 4 - info (P.B j.1) := by
          rcases le_or_gt (info b / 4 - info (P.B j.1)) 0 with h2 | h2
          · rw [max_eq_right h2] at h1; linarith
          · rwa [max_eq_left h2.le] at h1
        linarith
      · intro h1
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hsum : ∑ a : {a // a ∈ (main_RA P hh j.1).P.parts}, ∑ b : {b // b ∈ (main_RB P hh j.1).P.parts},
        (((a.1.card : ℕ) : ℝ) * ((b.1.card : ℕ) : ℝ)) *
          (if (m : ℝ) < max (info b.1 / 4 - info (P.B j.1)) 0 then 1 else 0)
        = ((P.A j.1).card : ℝ) *
          (∑ b ∈ (main_RB P hh j.1).P.parts.filter (fun c => 4 * (info (P.B j.1) + m) < info c),
            ((b.card : ℕ) : ℝ)) := by
      rw [← main_sum_parts_card (main_RA P hh j.1).P, sum_filter,
        ← Finset.sum_coe_sort (main_RB P hh j.1).P.parts
          (fun b => if 4 * (info (P.B j.1) + m) < info b then ((b.card : ℕ) : ℝ) else 0), sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      by_cases hc : 4 * (info (P.B j.1) + m) < info b.1
      · rw [if_pos ((hcond b.1).2 hc), if_pos hc]; ring
      · rw [if_neg (fun h' => hc ((hcond b.1).1 h')), if_neg hc]; ring
    rw [hsum]
    have ht := (main_RB P hh j.1).tail m hm0
    calc ((P.A j.1).card : ℝ) *
          (∑ b ∈ (main_RB P hh j.1).P.parts.filter (fun c => 4 * (info (P.B j.1) + m) < info c),
            ((b.card : ℕ) : ℝ))
        ≤ (P.A j.1).card * (Real.exp (-m) * (P.B j.1).card) :=
          mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
      _ = _ := by ring
  calc ∑ j : main_J P, P.w j.1 / 4 ^ n * ∑ a : {a // a ∈ (main_RA P hh j.1).P.parts},
          ∑ b : {b // b ∈ (main_RB P hh j.1).P.parts},
            (((a.1.card : ℕ) : ℝ) * ((b.1.card : ℕ) : ℝ)) *
              (if (m : ℝ) < max (info b.1 / 4 - info (P.B j.1)) 0 then 1 else 0)
      ≤ ∑ j : main_J P, P.w j.1 / 4 ^ n * (Real.exp (-m) * (((P.A j.1).card : ℝ) * (P.B j.1).card)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (key j) (div_nonneg (P.w_nonneg _) (by positivity))
    _ = Real.exp (-m) * ∑ j : main_J P, P.rho j.1 := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        unfold FracPart.rho; ring
    _ ≤ Real.exp (-m) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [main_sum_J P P.rho (fun j hj => by unfold FracPart.rho; rw [hj]; ring), sum_rho]
    _ = Real.exp (-m) := mul_one _

/-- `E e^{L₀} = W`. -/
lemma main_E_exp_L0 (P : FracPart n ι) {h : ℕ} (hh : 1 ≤ h) :
    E (main_refined P hh).law (fun c => Real.exp (info (P.A c.1.1) + info (P.B c.1.1))) = P.W := by
  rw [main_E_law]
  unfold FracPart.W
  rw [← main_sum_J P P.w (fun j hj => hj)]
  refine sum_congr rfl fun j _ => ?_
  have hA : (0 : ℝ) < (P.A j.1).card := by exact_mod_cast (P.A_ne j.1).card_pos
  have hB : (0 : ℝ) < (P.B j.1).card := by exact_mod_cast (P.B_ne j.1).card_pos
  dsimp only
  simp only [Real.exp_add, exp_info (P.A_ne j.1), exp_info (P.B_ne j.1)]
  have hs : ∑ a : {a // a ∈ (main_RA P hh j.1).P.parts}, ∑ b : {b // b ∈ (main_RB P hh j.1).P.parts},
      (((a.1.card : ℕ) : ℝ) * ((b.1.card : ℕ) : ℝ)) * (2 ^ n / ((P.A j.1).card : ℝ) *
        (2 ^ n / ((P.B j.1).card : ℝ)))
      = ((P.A j.1).card : ℝ) * (P.B j.1).card * (2 ^ n / ((P.A j.1).card : ℝ) *
        (2 ^ n / ((P.B j.1).card : ℝ))) := by
    rw [← main_sum_parts_card (main_RA P hh j.1).P, ← main_sum_parts_card (main_RB P hh j.1).P,
      sum_mul, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, sum_mul]
  rw [hs]
  field_simp
  rw [four_pow]; ring

/-- The tail of `V₀ = (L₀ − ln W)₊`, by Markov on `e^{L₀}`. -/
lemma main_tail_V0 (P : FracPart n ι) {h : ℕ} (hh : 1 ≤ h) (m : ℕ) :
    ∑ c, (main_refined P hh).law.μ c *
      (if (m : ℝ) < max (info (P.A c.1.1) + info (P.B c.1.1) - Real.log P.W) 0 then 1 else 0)
      ≤ Real.exp (-m) := by
  have hW := W_ge_one P
  have hW0 : 0 < P.W := lt_of_lt_of_le one_pos hW
  have ht : 0 < P.W * Real.exp m := by positivity
  have hmk := main_markov (main_refined P hh).law
    (Y := fun c => Real.exp (info (P.A c.1.1) + info (P.B c.1.1))) (fun _ => (Real.exp_pos _).le) ht
  rw [main_E_exp_L0] at hmk
  have hval : P.W / (P.W * Real.exp m) = Real.exp (-m) := by
    rw [Real.exp_neg]; field_simp
  rw [hval] at hmk
  refine le_trans (sum_le_sum fun c _ => ?_) hmk
  refine mul_le_mul_of_nonneg_left ?_ ((main_refined P hh).law.nonneg c)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    apply h2
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h3 : (m : ℝ) < info (P.A c.1.1) + info (P.B c.1.1) - Real.log P.W := by
      rcases le_or_gt (info (P.A c.1.1) + info (P.B c.1.1) - Real.log P.W) 0 with h4 | h4
      · rw [max_eq_right h4] at h1; linarith
      · rwa [max_eq_left h4.le] at h1
    have h5 : Real.log P.W + m < info (P.A c.1.1) + info (P.B c.1.1) := by linarith
    have h6 := Real.exp_lt_exp.2 h5
    rwa [Real.exp_add, Real.exp_log hW0] at h6
  · exact zero_le_one
  · exact le_rfl

/-- **Eq. (20).** A refinement of a fractional rectangle partition into cells clean through
order `h`, with the same represented function and `‖ℓ‖_q ≤ 4c + 120q` under the cell law. -/
theorem exists_refined (P : FracPart n ι) {h : ℕ} (hh : 1 ≤ h) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (Pc : CleanFrac n κ h (Qpar h)),
      Pc.toFracPart.fn = P.fn ∧
      ∀ q : ℝ, 1 ≤ q → rmom Pc.law q Pc.toFracPart.ell ≤ 4 * P.c + 120 * q := by
  classical
  refine ⟨main_K P hh, inferInstance, inferInstance, main_refined P hh, main_refined_fn P hh, ?_⟩
  intro q hq
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  set Pc := main_refined P hh
  set Lw := Real.log P.W
  have hLw : 0 ≤ Lw := Real.log_nonneg (W_ge_one P)
  set V0 : main_K P hh → ℝ := fun c => max (info (P.A c.1.1) + info (P.B c.1.1) - Lw) 0
  set U1 : main_K P hh → ℝ := fun c => max (info c.2.1.1 / 4 - info (P.A c.1.1)) 0
  set U2 : main_K P hh → ℝ := fun c => max (info c.2.2.1 / 4 - info (P.B c.1.1)) 0
  have hV0 : rmom Pc.law q V0 ≤ 6 * q :=
    rmom_le_of_tail Pc.law (fun _ => le_max_right _ _) (main_tail_V0 P hh) hq
  have hU1 : rmom Pc.law q U1 ≤ 6 * q :=
    rmom_le_of_tail Pc.law (fun _ => le_max_right _ _) (main_tail_U1 P hh) hq
  have hU2 : rmom Pc.law q U2 ≤ 6 * q :=
    rmom_le_of_tail Pc.law (fun _ => le_max_right _ _) (main_tail_U2 P hh) hq
  have hpt : ∀ c, |Pc.toFracPart.ell c| ≤
      |(1 + 4 * Lw) + (4 * V0 c + (4 * U1 c + 4 * U2 c))| := by
    intro c
    have hA : 0 ≤ info c.2.1.1 := info_nonneg (Pc.A_ne c)
    have hB : 0 ≤ info c.2.2.1 := info_nonneg (Pc.B_ne c)
    have hA0 := info_nonneg (P.A_ne c.1.1)
    have hB0 := info_nonneg (P.B_ne c.1.1)
    have h1 : info c.2.1.1 / 4 - info (P.A c.1.1) ≤ U1 c := le_max_left _ _
    have h2 : info c.2.2.1 / 4 - info (P.B c.1.1) ≤ U2 c := le_max_left _ _
    have h3 : info (P.A c.1.1) + info (P.B c.1.1) - Lw ≤ V0 c := le_max_left _ _
    have hV : 0 ≤ V0 c := le_max_right _ _
    have hU1' : 0 ≤ U1 c := le_max_right _ _
    have hU2' : 0 ≤ U2 c := le_max_right _ _
    have hell : Pc.toFracPart.ell c = 1 + info c.2.1.1 + info c.2.2.1 := rfl
    rw [hell, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  calc rmom Pc.law q Pc.toFracPart.ell
      ≤ rmom Pc.law q (fun c => (1 + 4 * Lw) + (4 * V0 c + (4 * U1 c + 4 * U2 c))) :=
        rmom_mono Pc.law hq0.le hpt
    _ ≤ rmom Pc.law q (fun _ => 1 + 4 * Lw) +
          (rmom Pc.law q (fun c => 4 * V0 c) +
            (rmom Pc.law q (fun c => 4 * U1 c) + rmom Pc.law q (fun c => 4 * U2 c))) := by
        refine (rmom_add_le Pc.law hq _ _).trans (add_le_add le_rfl ?_)
        refine (rmom_add_le Pc.law hq _ _).trans (add_le_add le_rfl ?_)
        exact rmom_add_le Pc.law hq _ _
    _ = (1 + 4 * Lw) + (4 * rmom Pc.law q V0 + (4 * rmom Pc.law q U1 + 4 * rmom Pc.law q U2)) := by
        rw [rmom_const Pc.law hq0, rmom_const_mul Pc.law hq0, rmom_const_mul Pc.law hq0,
          rmom_const_mul Pc.law hq0, abs_of_nonneg (by linarith), abs_of_pos (by norm_num : (0:ℝ) < 4)]
    _ ≤ 4 * P.c + 120 * q := by
        unfold FracPart.c
        linarith

end Refined

end XorFG.Choi

#print axioms XorFG.Choi.exists_refined
