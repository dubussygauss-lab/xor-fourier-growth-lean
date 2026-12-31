import XorFG.Choi.Main2

/-!
# Choi, Theorem 1, assembly part 3: the score moment, eq. (25)

Blueprint section 4.7. Source: K. Choi, Zenodo 10.5281/zenodo.25145088, Section 6, eq. (25).

Lemma 4 (eq. (15), blueprint section 4.4, the general-slot forms `lemma4_frobT`,
`lemma4_flatT`) enters as the hypothesis `hL4 : Lemma4Stmt`.

Route of `score_moment`:
1. `formalPow_vanish` and `regroupL`: `E_cells Z^p = −E_cells ∑_{M ≠ ∅} (marked contractions)`.
2. `main_cell_bound`: `lemma5` with `D = Dpar h` (Lemma 4 gives `(64 s⁷ Q)^s ≤ D^s`),
   the colour factors `phiSecL` (`phiSecL_local`, `phiSecL_le`, `phiSecL_unmarked`),
   and the count of pairs `t^{2t} ≤ h^{2t}`: every term is at most `∏_b Y_b(t_b)`.
3. Hölder over the `p` copies (`rmom_holder_copies`), and
   `‖ℓ^{u/2} M_{r−u}‖_p ≤ U^{u/2} a_{r−u}` (`main_rmom_Y`, from eq. (24)).
4. `main_sum_marked`: the sum over marked sets factorises over the copies, which gives
   `2 z^p ≤ (z + b)^p` with `b = ∑_u (r h² D² √U)^u a_{r−u}`, and `main_root`:
   `z ≤ p b / ln 2`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

/-- **Lemma 4, eq. (15)**, in the general-slot form of blueprint section 4.4
(`lemma4_frobT` ∧ `lemma4_flatT`), as a proposition. -/
def Lemma4Stmt : Prop :=
  (∀ {n : ℕ} {S : Finset (Cube n)} {h : ℕ} {Q : ℝ}, S.Nonempty → 1 ≤ Q → CleanTo S h Q →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ], 1 ≤ Fintype.card σ → Fintype.card σ ≤ h + 1 →
      frob (fun u : σ → Fin n => cumT S u)
        ≤ (64 * (Fintype.card σ : ℝ) ^ 7 * Q) ^ Fintype.card σ * Real.sqrt (info S)) ∧
  (∀ {n : ℕ} {S : Finset (Cube n)} {h : ℕ} {Q : ℝ}, S.Nonempty → 1 ≤ Q → CleanTo S h Q →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ], 1 ≤ Fintype.card σ → Fintype.card σ ≤ h + 1 →
      ∀ (U : Finset σ), U.Nonempty → U ≠ univ →
        FlatLe (fun u : σ → Fin n => cumT S u) U
          ((64 * (Fintype.card σ : ℝ) ^ 7 * Q) ^ Fintype.card σ))

variable {n : ℕ}

/-- `a_r` of Section 6 (with `a_0 = 1`). -/
def amp {κ : Type} [Fintype κ] {h : ℕ} {Q : ℝ} (Pc : CleanFrac n κ h Q) {k : ℕ} (Bk : Blocks n k)
    (e : (Fin k → Fin n) → ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 1 else
    rmom Pc.law (ppar n k r) (fun c => Msec (Pc.A c) (Pc.B c) Bk e r)

lemma amp_nonneg {κ : Type} [Fintype κ] {h : ℕ} {Q : ℝ} (Pc : CleanFrac n κ h Q) {k : ℕ}
    (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ) (r : ℕ) : 0 ≤ amp Pc Bk e r := by
  unfold amp; split_ifs
  · exact zero_le_one
  · exact rmom_nonneg _ _ _

/-! ## 1. Small facts -/

lemma main_Qpar_ge_one {h : ℕ} (hh : 1 ≤ h) : 1 ≤ Qpar h := by
  unfold Qpar; have : (1 : ℝ) ≤ h := by exact_mod_cast hh
  nlinarith

lemma main_Dpar_ge_one {h : ℕ} (hh : 1 ≤ h) : 1 ≤ Dpar h := by
  unfold Dpar
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h2 := main_Qpar_ge_one hh
  have h3 : (1 : ℝ) ≤ (h : ℝ) ^ 7 := one_le_pow₀ h1
  nlinarith

lemma main_lemma4_const_le {h s : ℕ} (hs : s ≤ h) :
    (64 * (s : ℝ) ^ 7 * Qpar h) ^ s ≤ Dpar h ^ s := by
  have hQ : 0 ≤ Qpar h := by unfold Qpar; positivity
  refine pow_le_pow_left₀ (by positivity) ?_ s
  unfold Dpar
  have : (s : ℝ) ^ 7 ≤ (h : ℝ) ^ 7 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) 7
  nlinarith

lemma main_flat_mono {σ : Type*} [Fintype σ] [DecidableEq σ] {T : (σ → Fin n) → ℝ} {U : Finset σ}
    {D D' : ℝ} (h : FlatLe T U D) (hD : D ≤ D') : FlatLe T U D' := by
  intro u v
  refine (h u v).trans ?_
  have hu : 0 ≤ frob u := Real.sqrt_nonneg _
  have hv : 0 ≤ frob v := Real.sqrt_nonneg _
  have := mul_le_mul_of_nonneg_right hD hu
  exact mul_le_mul_of_nonneg_right this hv

lemma main_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (t : ℕ) : Real.sqrt x ^ t = x ^ ((t : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; ring

lemma main_card_M_le {p k : ℕ} {S : Finset (Fin k)} (M : Finset (Fin p × S)) :
    M.card ≤ p * S.card := by
  have := card_le_univ M
  simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using this

lemma main_card_fiber_le {p k : ℕ} {S : Finset (Fin k)} (M : Finset (Fin p × S)) (b : Fin p) :
    (M.filter (fun q => q.1 = b)).card ≤ S.card := by
  have h := card_le_card_of_injOn (s := M.filter (fun q => q.1 = b)) (t := (univ : Finset S))
    (fun q => q.2) (fun _ _ => mem_coe.2 (mem_univ _)) (by
      intro x hx y hy hxy
      simp only [coe_filter, Set.mem_setOf_eq] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) hxy)
  simpa [Fintype.card_coe] using h

lemma main_card_sum_fiber {p k : ℕ} {S : Finset (Fin k)} (M : Finset (Fin p × S)) :
    M.card = ∑ b : Fin p, (M.filter (fun q => q.1 = b)).card :=
  card_eq_sum_card_fiberwise (fun _ _ => mem_coe.2 (mem_univ _))

/-! ## 2. One cell: the bound on the marked contractions for a fixed marked set -/

/-- The bound of Lemma 5 for one cell and one marked set `M`, summed over a family of
fully marked pairs, with the count `t^{2t} ≤ h^{2t}`. -/
theorem main_cell_bound (hL4 : Lemma4Stmt) {A B : Finset (Cube n)} (hA : A.Nonempty)
    (hB : B.Nonempty) {h : ℕ} (hh : 1 ≤ h) (hcA : CleanTo A h (Qpar h))
    (hcB : CleanTo B h (Qpar h)) {k : ℕ} (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    (S : Finset (Fin k)) (fix : Fin k → Fin n) (hfix : ∀ a, fix a ∈ Bk.blk a) {p : ℕ}
    (hph : p * S.card ≤ h) (M : Finset (Fin p × S))
    (F : Finset (Finpartition (univ : Finset M) × Finpartition (univ : Finset M)))
    (hF : ∀ πσ ∈ F, FullyMarked (colOf M) πσ.1 πσ.2) :
    |∑ πσ ∈ F, pairContr πσ.1 πσ.2 (fun C u => cumT A u) (fun C u => cumT B u)
        (phiSecL A B Bk e S fix M)|
      ≤ ∏ b : Fin p, (((h : ℝ) ^ 2 * Dpar h ^ 2 * Real.sqrt (1 + info A + info B)) ^
            (M.filter (fun q => q.1 = b)).card *
          (if (M.filter (fun q => q.1 = b)).card = 0 then |secScore A B Bk e S fix|
            else Msec A B Bk e (S.card - (M.filter (fun q => q.1 = b)).card))) := by
  obtain ⟨hF4, hO4⟩ := hL4
  set D := Dpar h with hDdef
  set ℓ := 1 + info A + info B with hℓdef
  set t := M.card with htdef
  set tb : Fin p → ℕ := fun b => (M.filter (fun q => q.1 = b)).card with htbdef
  set Φ : Fin p → ℝ := fun b =>
    if tb b = 0 then |secScore A B Bk e S fix| else Msec A B Bk e (S.card - tb b) with hΦdef
  have hΦ0 : ∀ b, 0 ≤ Φ b := by
    intro b; simp only [hΦdef]; split_ifs
    · exact abs_nonneg _
    · exact Msec_nonneg _ _ _ _ _
  have hΦ : ∀ b (t' : M → Fin n), |phiSecL A B Bk e S fix M b t'| ≤ Φ b := by
    intro b t'
    simp only [hΦdef]
    split_ifs with h0
    · rw [phiSecL_unmarked Bk e S fix M b (card_eq_zero.1 h0) t']
    · exact phiSecL_le Bk e S fix hfix M b t'
  have htH : t ≤ h := (main_card_M_le M).trans hph
  have hD1 : 1 ≤ D := main_Dpar_ge_one hh
  have hA0 := info_nonneg hA
  have hB0 := info_nonneg hB
  have hℓ1 : 1 ≤ ℓ := by rw [hℓdef]; linarith
  have hQ1 := main_Qpar_ge_one hh
  have hcardC : ∀ C : Finset M, C.card ≤ h := fun C =>
    (card_le_univ C).trans (by rw [Fintype.card_coe]; exact htH)
  have hsqA : Real.sqrt (info A) ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt (by rw [hℓdef]; linarith)
  have hsqB : Real.sqrt (info B) ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt (by rw [hℓdef]; linarith)
  have hfrob : ∀ (X : Finset (Cube n)), X.Nonempty → CleanTo X h (Qpar h) →
      Real.sqrt (info X) ≤ Real.sqrt ℓ → ∀ C : Finset M, C.Nonempty →
      frob (fun u : C → Fin n => cumT X u) ≤ D ^ C.card * Real.sqrt ℓ := by
    intro X hX hcX hsX C hC
    have h1 := hF4 hX hQ1 hcX (σ := C) (by rw [Fintype.card_coe]; exact hC.card_pos)
      (by rw [Fintype.card_coe]; exact (hcardC C).trans (Nat.le_succ h))
    rw [Fintype.card_coe] at h1
    refine h1.trans ?_
    exact mul_le_mul (main_lemma4_const_le (hcardC C)) hsX (Real.sqrt_nonneg _)
      (pow_nonneg (by positivity) _)
  have hflat : ∀ (X : Finset (Cube n)), X.Nonempty → CleanTo X h (Qpar h) →
      ∀ C : Finset M, C.Nonempty → ∀ U : Finset C, U.Nonempty → U ≠ univ →
      FlatLe (fun u : C → Fin n => cumT X u) U (D ^ C.card) := by
    intro X hX hcX C hC U hU hU'
    have h1 := hO4 hX hQ1 hcX (σ := C) (by rw [Fintype.card_coe]; exact hC.card_pos)
      (by rw [Fintype.card_coe]; exact (hcardC C).trans (Nat.le_succ h)) U hU hU'
    rw [Fintype.card_coe] at h1
    exact main_flat_mono h1 (main_lemma4_const_le (hcardC C))
  have hone : ∀ πσ ∈ F, |pairContr πσ.1 πσ.2 (fun C u => cumT A u) (fun C u => cumT B u)
      (phiSecL A B Bk e S fix M)| ≤ D ^ (2 * t) * Real.sqrt ℓ ^ t * ∏ b, Φ b := by
    intro πσ hπσ
    have h5 := lemma5 (colOf M) πσ.1 πσ.2 (hF πσ hπσ) (fun C u => cumT A u) (fun C u => cumT B u)
      D ℓ hD1 hℓ1
      (fun C hC => hfrob A hA hcA hsqA C (πσ.1.nonempty_of_mem_parts hC))
      (fun C hC U hU hU' => hflat A hA hcA C (πσ.1.nonempty_of_mem_parts hC) U hU hU')
      (fun C hC => hfrob B hB hcB hsqB C (πσ.2.nonempty_of_mem_parts hC))
      (fun C hC U hU hU' => hflat B hB hcB C (πσ.2.nonempty_of_mem_parts hC) U hU hU')
      (phiSecL A B Bk e S fix M) (fun b t t' ht => phiSecL_local Bk e S fix M b t t' ht)
      Φ hΦ0 hΦ
    rw [Fintype.card_coe, ← main_sqrt_pow (by linarith)] at h5
    exact h5
  have hcardF : (F.card : ℝ) ≤ ((t : ℝ) ^ t) ^ 2 := by
    have h1 : F.card ≤ Fintype.card (Finpartition (univ : Finset M) × Finpartition (univ : Finset M)) :=
      card_le_univ F
    rw [Fintype.card_prod] at h1
    have h2 := card_finpartition_le M
    rw [Fintype.card_coe] at h2
    have h3 : (F.card : ℝ) ≤ (Fintype.card (Finpartition (univ : Finset M)) : ℝ) *
        (Fintype.card (Finpartition (univ : Finset M)) : ℝ) := by exact_mod_cast h1
    rw [sq]
    exact h3.trans (mul_le_mul h2 h2 (Nat.cast_nonneg _) (by positivity))
  have hB0' : 0 ≤ D ^ (2 * t) * Real.sqrt ℓ ^ t * ∏ b, Φ b :=
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) (prod_nonneg fun b _ => hΦ0 b)
  calc |∑ πσ ∈ F, pairContr πσ.1 πσ.2 (fun C u => cumT A u) (fun C u => cumT B u)
          (phiSecL A B Bk e S fix M)|
      ≤ ∑ πσ ∈ F, |pairContr πσ.1 πσ.2 (fun C u => cumT A u) (fun C u => cumT B u)
          (phiSecL A B Bk e S fix M)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ πσ ∈ F, D ^ (2 * t) * Real.sqrt ℓ ^ t * ∏ b, Φ b := sum_le_sum hone
    _ = (F.card : ℝ) * (D ^ (2 * t) * Real.sqrt ℓ ^ t * ∏ b, Φ b) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((t : ℝ) ^ t) ^ 2 * (D ^ (2 * t) * Real.sqrt ℓ ^ t * ∏ b, Φ b) :=
        mul_le_mul_of_nonneg_right hcardF hB0'
    _ ≤ ((h : ℝ) ^ t) ^ 2 * (D ^ (2 * t) * Real.sqrt ℓ ^ t * ∏ b, Φ b) := by
        refine mul_le_mul_of_nonneg_right ?_ hB0'
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast htH) t) 2
    _ = ((h : ℝ) ^ 2 * D ^ 2 * Real.sqrt ℓ) ^ t * ∏ b, Φ b := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
    _ = ∏ b : Fin p, (((h : ℝ) ^ 2 * D ^ 2 * Real.sqrt ℓ) ^ tb b * Φ b) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, htdef, main_card_sum_fiber M]

/-! ## 3. Moments of the per-copy factors -/

section LawMoments

variable {κ : Type} [Fintype κ]

/-- `‖ℓ^{u/2}‖_a ≤ ‖ℓ‖_L^{u/2}` when `a u / 2 ≤ L`. -/
lemma main_sqrt_pow_rmom (P : FinProb κ) {ℓ : κ → ℝ} (hℓ : ∀ c, 0 ≤ ℓ c) {a L : ℝ} (ha : 0 < a)
    {u : ℕ} (hu : 1 ≤ u) (haL : a * u / 2 ≤ L) :
    rmom P a (fun c => Real.sqrt (ℓ c) ^ u) ≤ Real.sqrt (rmom P L ℓ) ^ u := by
  have hu0 : (0 : ℝ) < (u : ℝ) / 2 := by
    have : (1 : ℝ) ≤ u := by exact_mod_cast hu
    linarith
  have h1 : (fun c => Real.sqrt (ℓ c) ^ u) = fun c => ℓ c ^ ((u : ℝ) / 2) :=
    funext fun c => main_sqrt_pow (hℓ c) u
  rw [h1, rmom_rpow_fun P ha hu0 hℓ, main_sqrt_pow (rmom_nonneg P L ℓ) u]
  refine Real.rpow_le_rpow (rmom_nonneg P _ _) (rmom_mono_exp P (by positivity) ?_ ℓ) hu0.le
  calc a * ((u : ℝ) / 2) = a * u / 2 := by ring
    _ ≤ L := haL

lemma main_abs_secScore_empty (A B : Finset (Cube n)) {k : ℕ} (Bk : Blocks n k)
    (e : (Fin k → Fin n) → ℝ) (he : ∀ i, |e i| ≤ 1) (fix' : Fin k → Fin n) :
    |secScore A B Bk e ∅ fix'| ≤ 1 := by
  have hcard : (secTuples Bk ∅ fix').card = 1 := by
    unfold secTuples
    rw [Fintype.card_piFinset]
    refine Finset.prod_eq_one fun a _ => ?_
    rw [if_neg (Finset.notMem_empty a), card_singleton]
  unfold secScore
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ secTuples Bk ∅ fix', |e i * (mo A ((∅ : Finset (Fin k)).image i) * mo B ((∅ : Finset (Fin k)).image i))|
      ≤ ∑ i ∈ secTuples Bk ∅ fix', (1 : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_mul]
        have h1 := he i
        have h2 := abs_mo_le A ((∅ : Finset (Fin k)).image i)
        have h3 := abs_mo_le B ((∅ : Finset (Fin k)).image i)
        have h4 : |mo A ((∅ : Finset (Fin k)).image i)| * |mo B ((∅ : Finset (Fin k)).image i)| ≤ 1 :=
          mul_le_one₀ h2 (abs_nonneg _) h3
        calc |e i| * (|mo A ((∅ : Finset (Fin k)).image i)| * |mo B ((∅ : Finset (Fin k)).image i)|)
            ≤ 1 * 1 := mul_le_mul h1 h4 (by positivity) zero_le_one
          _ = 1 := one_mul 1
    _ = 1 := by rw [sum_const, hcard, one_smul]

lemma main_Msec_zero_le_one {A B : Finset (Cube n)} {k : ℕ} (Bk : Blocks n k)
    (e : (Fin k → Fin n) → ℝ) (he : ∀ i, |e i| ≤ 1) : Msec A B Bk e 0 ≤ 1 := by
  unfold Msec
  have hall : ∀ σ ∈ secs Bk 0, ‖secScore A B Bk e σ.1 σ.2‖₊ ≤ 1 := by
    intro σ hσ
    unfold secs at hσ
    rw [mem_product, mem_filter] at hσ
    have hS0 : σ.1 = ∅ := card_eq_zero.1 hσ.1.2
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one, hS0]
    exact main_abs_secScore_empty A B Bk e he σ.2
  have := Finset.sup_le hall
  exact_mod_cast this
/-- `‖(h²D²√ℓ)^u M_{r−u}‖_p ≤ (h²D²√U)^u a_{r−u}` for `1 ≤ u ≤ r` (from eq. (24)). -/
theorem main_rmom_Y {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (Pc : CleanFrac n κ (hpar n k) (Qpar (hpar n k))) (Bk : Blocks n k)
    (e : (Fin k → Fin n) → ℝ) (he : ∀ i, |e i| ≤ 1) {r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {u : ℕ} (hu : 1 ≤ u) (hur : u ≤ r) :
    rmom Pc.law (ppar n k r) (fun c => ((hpar n k : ℝ) ^ 2 * Dpar (hpar n k) ^ 2 *
        Real.sqrt (Pc.toFracPart.ell c)) ^ u * Msec (Pc.A c) (Pc.B c) Bk e (r - u))
      ≤ ((hpar n k : ℝ) ^ 2 * Dpar (hpar n k) ^ 2 *
          Real.sqrt (rmom Pc.law (4 * Rpar n k) Pc.toFracPart.ell)) ^ u * amp Pc Bk e (r - u) := by
  obtain ⟨hp1, hp2, -, hp4⟩ := ppar_props hk hkn hr hrk hu hur
  set D := Dpar (hpar n k)
  set p := ppar n k r
  set U := rmom Pc.law (4 * Rpar n k) Pc.toFracPart.ell
  have hΛ := main_Lam_pos (le_trans hk hkn)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp2
  have hell : ∀ c, 0 ≤ Pc.toFracPart.ell c := fun c => by
    have := info_nonneg (Pc.A_ne c); have := info_nonneg (Pc.B_ne c)
    unfold FracPart.ell; linarith
  have hR0 : (0 : ℝ) < Rpar n k := by
    have := main_R_ge (n := n) (k := k)
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    nlinarith
  have hsplit : (fun c => ((hpar n k : ℝ) ^ 2 * D ^ 2 * Real.sqrt (Pc.toFracPart.ell c)) ^ u *
        Msec (Pc.A c) (Pc.B c) Bk e (r - u)) =
      fun c => ((hpar n k : ℝ) ^ 2 * D ^ 2) ^ u *
        (Real.sqrt (Pc.toFracPart.ell c) ^ u * Msec (Pc.A c) (Pc.B c) Bk e (r - u)) := by
    funext c; rw [mul_pow]; ring
  rw [hsplit, rmom_const_mul Pc.law hp0, abs_of_nonneg (by positivity)]
  rw [show ((hpar n k : ℝ) ^ 2 * D ^ 2 * Real.sqrt U) ^ u * amp Pc Bk e (r - u) =
    ((hpar n k : ℝ) ^ 2 * D ^ 2) ^ u * (Real.sqrt U ^ u * amp Pc Bk e (r - u)) by rw [mul_pow]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) _)
  have hpr : (p : ℝ) * r ≤ 2 * Rpar n k := by
    have : ((r * p : ℕ) : ℝ) ≤ (hpar n k : ℝ) := by exact_mod_cast hp1
    push_cast at this
    have hh : (hpar n k : ℝ) = 2 * Rpar n k := by simp [hpar]
    linarith
  rcases eq_or_lt_of_le hur with heq | hlt
  · -- `u = r`: `M_0 ≤ 1`
    subst heq
    rw [Nat.sub_self]
    have hamp : amp Pc Bk e 0 = 1 := by unfold amp; simp
    rw [hamp, mul_one]
    calc rmom Pc.law p (fun c => Real.sqrt (Pc.toFracPart.ell c) ^ u *
          Msec (Pc.A c) (Pc.B c) Bk e 0)
        ≤ rmom Pc.law p (fun c => Real.sqrt (Pc.toFracPart.ell c) ^ u) := by
          refine rmom_mono Pc.law hp0.le fun c => ?_
          have h1 := main_Msec_zero_le_one (A := Pc.A c) (B := Pc.B c) Bk e he
          have h2 := Msec_nonneg (Pc.A c) (Pc.B c) Bk e 0
          have h3 : 0 ≤ Real.sqrt (Pc.toFracPart.ell c) ^ u := by positivity
          rw [abs_of_nonneg (mul_nonneg h3 h2), abs_of_nonneg h3]
          nlinarith
      _ ≤ Real.sqrt U ^ u := main_sqrt_pow_rmom Pc.law hell hp0 hu (by nlinarith)
  · -- `u < r`: Hölder with `1/p = 1/q₁ + 1/p_{r−u}`
    have hne : u ≠ r := hlt.ne
    rw [if_neg hne] at hp4
    have hru : 1 ≤ r - u := by omega
    have hruk : r - u ≤ k := by omega
    obtain ⟨-, hq2, -, -⟩ := ppar_props hk hkn hru hruk hru le_rfl
    set q2 : ℝ := (ppar n k (r - u) : ℝ)
    have hq20 : 0 < q2 := lt_of_lt_of_le (by positivity) hq2
    have hd : (u : ℝ) / (8 * Rpar n k) ≤ 1 / p - 1 / q2 := hp4
    have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
    have hdpos : 0 < 1 / p - 1 / q2 := lt_of_lt_of_le (by positivity) hd
    set q1 : ℝ := (1 / p - 1 / q2)⁻¹
    have hq10 : 0 < q1 := inv_pos.2 hdpos
    have hpq : (p : ℝ)⁻¹ = q1⁻¹ + q2⁻¹ := by
      simp only [q1, inv_inv, one_div]; ring
    have hq1u : q1 * u / 2 ≤ 4 * Rpar n k := by
      have h1 : q1 ≤ 8 * Rpar n k / u := by
        simp only [q1]
        rw [inv_le_comm₀ hdpos (by positivity), inv_div]
        exact hd
      have h2 : q1 * u ≤ 8 * Rpar n k := by
        rw [le_div_iff₀ (by positivity)] at h1; exact h1
      linarith
    have hamp : amp Pc Bk e (r - u) =
        rmom Pc.law q2 (fun c => Msec (Pc.A c) (Pc.B c) Bk e (r - u)) := by
      unfold amp; rw [if_neg (by omega)]
    rw [hamp]
    calc rmom Pc.law p (fun c => Real.sqrt (Pc.toFracPart.ell c) ^ u *
          Msec (Pc.A c) (Pc.B c) Bk e (r - u))
        ≤ rmom Pc.law q1 (fun c => Real.sqrt (Pc.toFracPart.ell c) ^ u) *
            rmom Pc.law q2 (fun c => Msec (Pc.A c) (Pc.B c) Bk e (r - u)) :=
          rmom_holder_pair Pc.law hp0 hq10 hq20 hpq _ _
      _ ≤ Real.sqrt U ^ u *
            rmom Pc.law q2 (fun c => Msec (Pc.A c) (Pc.B c) Bk e (r - u)) :=
          mul_le_mul_of_nonneg_right (main_sqrt_pow_rmom Pc.law hell hq10 hu hq1u)
            (rmom_nonneg _ _ _)

end LawMoments

/-! ## 4. Counting the marked sets and the root of `2 z^p ≤ (z + b)^p` -/

/-- Marked sets of `Fin p × α` are families of subsets of `α` indexed by the copies. -/
def main_split (p : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Finset (Fin p × α) ≃ (Fin p → Finset α) where
  toFun M b := univ.filter (fun a => (b, a) ∈ M)
  invFun f := univ.filter (fun q => q.2 ∈ f q.1)
  left_inv M := by ext q; simp
  right_inv f := by funext b; ext a; simp

lemma main_split_card {p : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (M : Finset (Fin p × α))
    (b : Fin p) : (M.filter (fun q => q.1 = b)).card = (main_split p α M b).card := by
  refine card_nbij' (fun q => q.2) (fun a => (b, a)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [coe_filter, Set.mem_setOf_eq] at hq
    simp only [main_split, Equiv.coe_fn_mk, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    rw [← hq.2]; exact hq.1
  · intro a ha
    simp [main_split] at ha ⊢
    exact ha
  · intro q hq
    simp only [coe_filter, Set.mem_setOf_eq] at hq
    simp only
    rw [← hq.2]
  · intro a _; rfl

/-- `∑_M ∏_b F(t_b(M)) = (∑_{X ⊆ S} F(|X|))^p`. -/
lemma main_sum_marked {p : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (F : ℕ → ℝ) :
    ∑ M : Finset (Fin p × α), ∏ b : Fin p, F (M.filter (fun q => q.1 = b)).card =
      (∑ m ∈ range (Fintype.card α + 1), ((Fintype.card α).choose m : ℝ) * F m) ^ p := by
  have h1 : ∀ M : Finset (Fin p × α), ∏ b : Fin p, F (M.filter (fun q => q.1 = b)).card =
      (fun f : Fin p → Finset α => ∏ b, F (f b).card) (main_split p α M) := by
    intro M; simp only [main_split_card]
  rw [sum_congr rfl fun M _ => h1 M, Equiv.sum_comp (main_split p α)
    (fun f : Fin p → Finset α => ∏ b, F (f b).card)]
  have h2 := Finset.prod_univ_sum (fun _ : Fin p => (univ : Finset (Finset α)))
    (fun _ X => F X.card)
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, Fin.prod_const]
  congr 1
  have h3 := Finset.sum_powerset_apply_card F (x := (univ : Finset α))
  rw [powerset_univ, card_univ] at h3
  rw [h3]
  refine sum_congr rfl fun m _ => ?_
  rw [nsmul_eq_mul]

lemma main_sum_range_succ_Icc (g : ℕ → ℝ) (r : ℕ) :
    ∑ u ∈ range (r + 1), g u = g 0 + ∑ u ∈ Icc 1 r, g u := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]; ring

/-- From `2 z^p ≤ (z + b)^p`: `z ≤ p b / ln 2`. -/
lemma main_root {z b : ℝ} (hz : 0 ≤ z) (hb : 0 ≤ b) {p : ℕ} (hp : 1 ≤ p)
    (h : 2 * z ^ p ≤ (z + b) ^ p) : z ≤ p * b / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hz.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have h1 : (z + b) ^ p ≤ z ^ p * Real.exp (p * (b / z)) := by
      have h2 : z + b = z * (1 + b / z) := by field_simp
      rw [h2, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 + b / z) ^ p ≤ Real.exp (b / z) ^ p := by
            refine pow_le_pow_left₀ (by positivity) ?_ p
            have := Real.add_one_le_exp (b / z); linarith
        _ = Real.exp (p * (b / z)) := by rw [← Real.exp_natCast_mul]
    have h3 : 2 ≤ Real.exp (p * (b / z)) := by
      have hzp : 0 < z ^ p := by positivity
      nlinarith
    have h4 : Real.log 2 ≤ p * (b / z) := by
      rw [← Real.log_exp (p * (b / z))]
      exact Real.log_le_log (by norm_num) h3
    rw [le_div_iff₀ hl2]
    rw [mul_div_assoc', le_div_iff₀ hpos] at h4
    linarith

/-! ## 5. Eq. (25) -/

/-- **Eq. (25)**, closed: `‖Z_S‖_{p_r} ≤ (p_r / ln 2) ∑_{u=1}^r (r h² D² √U)^u a_{r−u}`. -/
theorem score_moment (hL4 : Lemma4Stmt) {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (Pc : CleanFrac n κ (hpar n k) (Qpar (hpar n k))) (Bk : Blocks n k)
    (e : (Fin k → Fin n) → ℝ) (he : ∀ i, |e i| ≤ 1) {S : Finset (Fin k)} {r : ℕ} (hSr : S.card = r)
    (hr : 1 ≤ r) (fix : Fin k → Fin n) (hfix : ∀ a, fix a ∈ Bk.blk a) :
    rmom Pc.law (ppar n k r) (fun c => secScore (Pc.A c) (Pc.B c) Bk e S fix)
      ≤ ppar n k r / Real.log 2 * ∑ u ∈ Finset.Icc 1 r,
          (r * (hpar n k : ℝ) ^ 2 * Dpar (hpar n k) ^ 2 *
            Real.sqrt (rmom Pc.law (4 * Rpar n k) Pc.toFracPart.ell)) ^ u * amp Pc Bk e (r - u) := by
  classical
  have hrk : r ≤ k := by rw [← hSr]; simpa using card_le_univ S
  obtain ⟨hp1, hp2, hpe, -⟩ := ppar_props hk hkn hr hrk hr le_rfl
  set D := Dpar (hpar n k) with hDdef
  set p := ppar n k r with hpdef
  set U := rmom Pc.law (4 * Rpar n k) Pc.toFracPart.ell with hUdef
  have hΛ := main_Lam_pos (le_trans hk hkn)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0r : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp2
  have hp1' : 1 ≤ p := by exact_mod_cast hp0r
  have hh : 1 ≤ hpar n k := le_trans hp1' (le_trans (Nat.le_mul_of_pos_left p hr) hp1)
  have hph : p * S.card ≤ hpar n k := by rw [hSr, mul_comm]; exact hp1
  have hSne : S.Nonempty := card_pos.1 (by omega)
  set Z : κ → ℝ := fun c => secScore (Pc.A c) (Pc.B c) Bk e S fix with hZdef
  set z := rmom Pc.law p Z with hzdef
  -- the per-copy factor `Y_c(u)` and its moment bound `F u`
  set Y : κ → ℕ → ℝ := fun c u => ((hpar n k : ℝ) ^ 2 * D ^ 2 * Real.sqrt (1 + info (Pc.A c) + info (Pc.B c))) ^ u *
      (if u = 0 then |Z c| else Msec (Pc.A c) (Pc.B c) Bk e (S.card - u)) with hYdef
  set F : ℕ → ℝ := fun u => if u = 0 then z else ((hpar n k : ℝ) ^ 2 * D ^ 2 * Real.sqrt U) ^ u *
      amp Pc Bk e (r - u) with hFdef
  have hU0 : 0 ≤ U := rmom_nonneg _ _ _
  have hz0 : 0 ≤ z := rmom_nonneg _ _ _
  have hF0 : ∀ u, 0 ≤ F u := by
    intro u; simp only [hFdef]; split_ifs
    · exact hz0
    · exact mul_nonneg (by positivity) (amp_nonneg _ _ _ _)
  have hY0 : ∀ c u, 0 ≤ Y c u := by
    intro c u; simp only [hYdef]
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · exact abs_nonneg _
    · exact Msec_nonneg _ _ _ _ _
  have hYF : ∀ u, u ≤ r → rmom Pc.law p (fun c => Y c u) ≤ F u := by
    intro u hur
    rcases Nat.eq_zero_or_pos u with h0 | hu
    · subst h0
      simp only [hYdef, hFdef, pow_zero, one_mul, if_true]
      refine le_of_eq ?_
      rw [hzdef]; unfold rmom; simp only [abs_abs]
    · have hu0 : u ≠ 0 := by omega
      simp only [hYdef, hFdef, if_neg hu0, hSr]
      exact main_rmom_Y hk hkn Pc Bk e he hr hrk hu hur
  -- per-cell inequality from (22) regrouped
  have hcell : ∀ c, Z c ^ p ≤ formalPow (Pc.A c) (Pc.B c) Bk e S fix p +
      ∑ M ∈ (univ : Finset (Finset (Fin p × S))).erase ∅,
        ∏ b : Fin p, Y c (M.filter (fun q => q.1 = b)).card := by
    intro c
    rw [regroupL (Pc.A_ne c) (Pc.B_ne c) Bk e S fix p, ← add_sum_erase _ _ (mem_univ ∅),
      regroupL_empty, add_assoc, ← sum_add_distrib]
    refine le_add_of_nonneg_right (sum_nonneg fun M _ => ?_)
    exact neg_le_iff_add_nonneg.1 (abs_le.1 (main_cell_bound hL4 (Pc.A_ne c) (Pc.B_ne c) hh
      (Pc.cleanA c) (Pc.cleanB c) Bk e S fix hfix hph M _ (by
        intro πσ hπσ; exact (mem_filter.1 hπσ).2))).1
  -- `z^p ≤ ∑_{M ≠ ∅} ∏_b F(t_b(M))`
  have hzp : z ^ p = E Pc.law (fun c => Z c ^ p) := by
    have h1 := rmom_rpow Pc.law hp0r Z
    rw [← hzdef, Real.rpow_natCast] at h1
    rw [h1]
    congr 1; funext c
    rw [Real.rpow_natCast, Even.pow_abs hpe]
  have hmain : z ^ p ≤ ∑ M ∈ (univ : Finset (Finset (Fin p × S))).erase ∅,
      ∏ b : Fin p, F (M.filter (fun q => q.1 = b)).card := by
    rw [hzp]
    calc E Pc.law (fun c => Z c ^ p)
        ≤ E Pc.law (fun c => formalPow (Pc.A c) (Pc.B c) Bk e S fix p +
            ∑ M ∈ (univ : Finset (Finset (Fin p × S))).erase ∅,
              ∏ b : Fin p, Y c (M.filter (fun q => q.1 = b)).card) := E_mono _ hcell
      _ = ∑ M ∈ (univ : Finset (Finset (Fin p × S))).erase ∅,
            E Pc.law (fun c => ∏ b : Fin p, Y c (M.filter (fun q => q.1 = b)).card) := by
          rw [E_add, E_sum]
          have h0 := formalPow_vanish Pc.toFracPart Bk e hSne fix hp1'
          have : E Pc.law (fun c => formalPow (Pc.A c) (Pc.B c) Bk e S fix p) = 0 := by
            rw [E_real]; exact h0
          rw [this, zero_add]
      _ ≤ ∑ M ∈ (univ : Finset (Finset (Fin p × S))).erase ∅,
            ∏ b : Fin p, F (M.filter (fun q => q.1 = b)).card := by
          refine sum_le_sum fun M _ => ?_
          have hH := rmom_holder_copies Pc.law (β := Fin p) (by simp; omega)
            (fun b c => Y c (M.filter (fun q => q.1 = b)).card)
          simp only [abs_of_nonneg (hY0 _ _), Fintype.card_fin] at hH
          refine hH.trans (Finset.prod_le_prod₀ (fun b _ => rmom_nonneg _ _ _) fun b _ => ?_)
          exact hYF _ ((main_card_fiber_le M b).trans hSr.le)
  -- factorisation over the copies
  have hfact := main_sum_marked (p := p) (α := S) F
  rw [Fintype.card_coe, hSr] at hfact
  have hempty : ∏ b : Fin p, F ((∅ : Finset (Fin p × S)).filter (fun q => q.1 = b)).card = z ^ p := by
    simp [hFdef]
  have h2z : 2 * z ^ p ≤ (z + ∑ u ∈ Icc 1 r, (r : ℝ) ^ u * F u) ^ p := by
    have hsum := add_sum_erase (univ : Finset (Finset (Fin p × S)))
      (fun M => ∏ b : Fin p, F (M.filter (fun q => q.1 = b)).card) (mem_univ ∅)
    rw [hempty, hfact] at hsum
    have hle : ∑ m ∈ range (r + 1), (r.choose m : ℝ) * F m ≤
        z + ∑ u ∈ Icc 1 r, (r : ℝ) ^ u * F u := by
      rw [main_sum_range_succ_Icc]
      have h0 : (r.choose 0 : ℝ) * F 0 = z := by simp [hFdef]
      rw [h0]
      refine add_le_add le_rfl (sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (hF0 u))
      exact_mod_cast Nat.choose_le_pow r u
    have hnn : 0 ≤ ∑ m ∈ range (r + 1), (r.choose m : ℝ) * F m :=
      sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (hF0 m)
    calc 2 * z ^ p ≤ z ^ p + ∑ M ∈ (univ : Finset (Finset (Fin p × S))).erase ∅,
          ∏ b : Fin p, F (M.filter (fun q => q.1 = b)).card := by linarith
      _ = (∑ m ∈ range (r + 1), (r.choose m : ℝ) * F m) ^ p := hsum
      _ ≤ _ := pow_le_pow_left₀ hnn hle p
  have hb0 : 0 ≤ ∑ u ∈ Icc 1 r, (r : ℝ) ^ u * F u :=
    sum_nonneg fun u _ => mul_nonneg (by positivity) (hF0 u)
  have hz := main_root hz0 hb0 hp1' h2z
  have hbeq : ∑ u ∈ Icc 1 r, (r : ℝ) ^ u * F u = ∑ u ∈ Finset.Icc 1 r,
      (r * (hpar n k : ℝ) ^ 2 * D ^ 2 * Real.sqrt U) ^ u * amp Pc Bk e (r - u) := by
    refine sum_congr rfl fun u hu => ?_
    have hu0 : u ≠ 0 := by rw [mem_Icc] at hu; omega
    simp only [hFdef, if_neg hu0]
    rw [← mul_assoc, ← mul_pow]; ring_nf
  rw [hbeq] at hz
  calc z ≤ p * (∑ u ∈ Finset.Icc 1 r, (r * (hpar n k : ℝ) ^ 2 * D ^ 2 * Real.sqrt U) ^ u *
        amp Pc Bk e (r - u)) / Real.log 2 := hz
    _ = _ := by ring

end XorFG.Choi

#print axioms XorFG.Choi.main_cell_bound
#print axioms XorFG.Choi.main_rmom_Y
#print axioms XorFG.Choi.score_moment
