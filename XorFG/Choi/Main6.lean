import XorFG.Choi.Main5

/-!
# Choi, Theorem 1, assembly part 6: Theorem 1 under the Lemma 4 hypothesis, and protocols

Blueprint section 4.7. Source: K. Choi, Zenodo 10.5281/zenodo.25145088, Theorem 1 and Section 6.

* `main_thm1_frac_half`: `L_k(f) ≤ ((C k Λ)^42 √c / 2)^k` (the extra `1/2` absorbs the `√2`
  of `c ≤ 2b` for protocols); `thm1_frac_of`.
* `transSet`, `card_transSet_le`, `exists_frac_proto`: a protocol of depth `d` is a fractional
  rectangle partition with `W ≤ 2^d` (leaves via `leaf_rect`).
* `thm1_proto_of`, `thm1_rand_of`, `thm1_rand_ell_of`.

Every theorem here takes `hL4 : Lemma4Stmt`. `XorFG/Choi/Main.lean` discharges it.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

variable {n : ℕ}

/-! ## 1. The cell average of a block test is the full section score -/

lemma main_inj_of_mem {k : ℕ} (Bk : Blocks n k) {i : Fin k → Fin n}
    (hi : i ∈ Fintype.piFinset Bk.blk) : Function.Injective i := by
  intro a b hab
  by_contra hne
  rw [Fintype.mem_piFinset] at hi
  have h1 := hi a
  have h2 := hi b
  rw [hab] at h1
  exact disjoint_left.1 (Bk.disj a b hne) h1 h2

lemma main_avg_block_test (A B : Finset (Cube n)) {k : ℕ} (Bk : Blocks n k)
    (e : (Fin k → Fin n) → ℝ) (fix : Fin k → Fin n) :
    avgOn (A ×ˢ B) (fun ω => ∑ i ∈ Fintype.piFinset Bk.blk,
        e i * ∏ a, (sgn (ω.1 (i a)) * sgn (ω.2 (i a)))) = secScore A B Bk e univ fix := by
  unfold secScore
  have hst : secTuples Bk univ fix = Fintype.piFinset Bk.blk := by
    unfold secTuples; simp
  rw [hst, avgOn_sum]
  refine sum_congr rfl fun i hi => ?_
  have hinj := main_inj_of_mem Bk hi
  rw [avgOn_mul_left]
  congr 1
  unfold mo
  rw [avgOn_mul_avgOn]
  congr 1; funext ω
  unfold chi
  rw [prod_image (fun a _ b _ h => hinj h), prod_image (fun a _ b _ h => hinj h), prod_mul_distrib]

/-! ## 2. The numerical constant -/

set_option exponentiation.threshold 600 in
lemma main_numeric {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {c U : ℝ} (hc : 1 ≤ c) (hU0 : 0 ≤ U)
    (hU : U ≤ 4 * c + 120 * (4 * Rpar n k)) :
    Real.exp 1 * (2 * (Real.exp (1 / 4) / Real.log 2) * hpar n k *
      (k * (hpar n k : ℝ) ^ 2 * Dpar (hpar n k) ^ 2 * Real.sqrt U))
      ≤ (Cchoi * k * Lam n) ^ 42 * Real.sqrt c / 2 := by
  have hΛ := main_Lam_ge (le_trans hk hkn)
  set Λ := Lam n
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set M : ℝ := 2 * k * Λ with hM
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  have hkM : (k : ℝ) ≤ M := by rw [hM]; nlinarith
  have hR : (Rpar n k : ℝ) ≤ 5 * M ^ 2 := by
    have h1 : (Rpar n k : ℝ) < 8 * (k : ℝ) ^ 2 * Λ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : 8 * (k : ℝ) ^ 2 * Λ = 4 * k * M := by rw [hM]; ring
    nlinarith
  have hh : (hpar n k : ℝ) ≤ 16 * M ^ 2 := by
    have : (hpar n k : ℝ) = 2 * Rpar n k := by simp [hpar]
    nlinarith
  have hh0 : (0 : ℝ) ≤ hpar n k := Nat.cast_nonneg _
  have hD : Dpar (hpar n k) ≤ 2 ^ 25 * (hpar n k : ℝ) ^ 8 := by
    unfold Dpar Qpar
    have : (0 : ℝ) ≤ (hpar n k : ℝ) ^ 8 := by positivity
    nlinarith
  have hc0 : 0 ≤ c := by linarith
  have hsU : Real.sqrt U ≤ 2 ^ 6 * M * Real.sqrt c := by
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
    have h3 : c ≤ M ^ 2 * c := by nlinarith
    have h4 : M ^ 2 ≤ M ^ 2 * c := by nlinarith
    have h1 : U ≤ (2 ^ 6 * M) ^ 2 * c := by
      have : (2 ^ 6 * M) ^ 2 * c = 4096 * (M ^ 2 * c) := by ring
      rw [this]; linarith
    calc Real.sqrt U ≤ Real.sqrt ((2 ^ 6 * M) ^ 2 * c) := Real.sqrt_le_sqrt h1
      _ = 2 ^ 6 * M * Real.sqrt c := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hC1 : Real.exp (1 / 4) / Real.log 2 ≤ 2 ^ 3 := by
    have h1 : Real.exp (1 / 4) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    have h2 := Real.exp_one_lt_d9
    have h3 := Real.log_two_gt_d9
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have he : Real.exp 1 ≤ 2 ^ 2 := by have := Real.exp_one_lt_d9; linarith
  have hD0 : 0 ≤ Dpar (hpar n k) := by unfold Dpar Qpar; positivity
  have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
  calc Real.exp 1 * (2 * (Real.exp (1 / 4) / Real.log 2) * hpar n k *
        (k * (hpar n k : ℝ) ^ 2 * Dpar (hpar n k) ^ 2 * Real.sqrt U))
      ≤ 2 ^ 2 * (2 * 2 ^ 3 * hpar n k *
        (M * (hpar n k : ℝ) ^ 2 * (2 ^ 25 * (hpar n k : ℝ) ^ 8) ^ 2 * (2 ^ 6 * M * Real.sqrt c))) := by
        gcongr
    _ = 2 ^ 62 * (hpar n k : ℝ) ^ 19 * M ^ 2 * Real.sqrt c := by ring
    _ ≤ 2 ^ 62 * (16 * M ^ 2) ^ 19 * M ^ 2 * Real.sqrt c := by gcongr
    _ = 2 ^ 138 * M ^ 40 * Real.sqrt c := by ring
    _ ≤ 2 ^ 377 * M ^ 42 * Real.sqrt c := by
        have h1 : M ^ 40 ≤ M ^ 42 := pow_le_pow_right₀ hM1 (by norm_num)
        have h2 : (2 : ℝ) ^ 138 ≤ 2 ^ 377 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h3 : (0 : ℝ) ≤ M ^ 40 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 h3 (by positivity)) hsc
    _ = (Cchoi * k * Λ) ^ 42 * Real.sqrt c / 2 := by
        unfold Cchoi; rw [hM]; ring

/-! ## 3. Theorem 1 for fractional rectangle partitions -/

lemma main_abs_fn_le {ι : Type} [Fintype ι] (P : FracPart n ι) (ω : Omega n) : |P.fn ω| ≤ 1 := by
  unfold FracPart.fn
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← P.cover ω]
  refine sum_le_sum fun j _ => ?_
  have hr : 0 ≤ rind (P.A j) (P.B j) ω := by unfold rind; split_ifs <;> norm_num
  rw [abs_mul, abs_mul, abs_of_nonneg (P.w_nonneg j), abs_of_nonneg hr]
  have h1 := P.a_abs j
  have h2 : 0 ≤ P.w j * rind (P.A j) (P.B j) ω := mul_nonneg (P.w_nonneg j) hr
  calc P.w j * |P.a j| * rind (P.A j) (P.B j) ω = |P.a j| * (P.w j * rind (P.A j) (P.B j) ω) := by
        ring
    _ ≤ 1 * (P.w j * rind (P.A j) (P.B j) ω) := mul_le_mul_of_nonneg_right h1 h2
    _ = _ := one_mul _

lemma main_L1k_zero_le (f : Omega n → ℝ) (hf : ∀ ω, |f ω| ≤ 1) : L1k f 0 ≤ 1 := by
  unfold L1k
  rw [powersetCard_zero, sum_singleton]
  unfold coef
  have : (fun ω : Omega n => f ω * (chi ∅ ω.1 * chi ∅ ω.2)) = f := by
    funext ω; simp [chi]
  rw [this]
  refine (abs_E_le _ f).trans (E_le_const _ fun ω => hf ω)

/-- Theorem 1 with room `1/2` in the constant. -/
theorem main_thm1_frac_half (hL4 : Lemma4Stmt) {ι : Type} [Fintype ι] (P : FracPart n ι) (k : ℕ) :
    L1k P.fn k ≤ ((Cchoi * k * Lam n) ^ 42 * Real.sqrt P.c / 2) ^ k := by
  classical
  have hW := W_ge_one P
  have hc1 : 1 ≤ P.c := by
    unfold FracPart.c; have := Real.log_nonneg hW; linarith
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0; rw [pow_zero]; exact main_L1k_zero_le _ (main_abs_fn_le P)
  by_cases hkn : n < k
  · have : powersetCard k (univ : Finset (Fin n)) = ∅ :=
      powersetCard_eq_empty.2 (by rw [card_univ, Fintype.card_fin]; exact hkn)
    rw [L1k, this, sum_empty]
    have : 0 ≤ (Cchoi * k * Lam n) ^ 42 := by positivity
    positivity
  push Not at hkn
  -- the refinement at order `h`
  have hh : 1 ≤ hpar n k := by
    obtain ⟨hp1, hp2, -, -⟩ := ppar_props hk hkn hk le_rfl hk le_rfl
    have hΛ := main_Lam_pos (le_trans hk hkn)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (0 : ℝ) < ppar n k k := lt_of_lt_of_le (by positivity) hp2
    have : 1 ≤ ppar n k k := by exact_mod_cast this
    exact le_trans this (le_trans (Nat.le_mul_of_pos_left _ hk) hp1)
  obtain ⟨κ, _, _, Pc, hfn, hmom⟩ := exists_refined P hh
  set U := rmom Pc.law (4 * Rpar n k) Pc.toFracPart.ell
  set Xb : ℝ := (2 * (Real.exp (1 / 4) / Real.log 2) * hpar n k *
      (k * (hpar n k : ℝ) ^ 2 * Dpar (hpar n k) ^ 2 * Real.sqrt U)) ^ k with hXb
  have hU0 : 0 ≤ U := rmom_nonneg _ _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hXb0 : 0 ≤ Xb := by rw [hXb]; positivity
  have hX : ∀ (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ), (∀ i, |e i| ≤ 1) →
      |E (unif2 n) (fun ω => P.fn ω * ∑ i ∈ Fintype.piFinset Bk.blk,
          e i * ∏ a, (sgn (ω.1 (i a)) * sgn (ω.2 (i a))))| ≤ Xb := by
    intro Bk e he
    set fix0 : Fin k → Fin n := fun a => (Bk.ne a).choose
    have hfix0 : ∀ a, fix0 a ∈ Bk.blk a := fun a => (Bk.ne a).choose_spec
    rw [← hfn, ← fn_corr Pc.toFracPart]
    simp only [main_avg_block_test _ _ Bk e fix0]
    have hsec : (univ, fix0) ∈ secs Bk k := by
      unfold secs
      rw [mem_product, mem_filter, Fintype.mem_piFinset]
      exact ⟨⟨mem_univ _, by rw [card_univ, Fintype.card_fin]⟩, hfix0⟩
    obtain ⟨hp1, hp2, -, -⟩ := ppar_props hk hkn hk le_rfl hk le_rfl
    have hpk1 : (1 : ℝ) ≤ ppar n k k := by
      have hΛ := main_Lam_pos (le_trans hk hkn)
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : (0 : ℝ) < ppar n k k := lt_of_lt_of_le (by positivity) hp2
      exact_mod_cast (show 1 ≤ ppar n k k by exact_mod_cast this)
    calc |∑ c, Pc.rho c * Pc.a c * secScore (Pc.A c) (Pc.B c) Bk e univ fix0|
        ≤ ∑ c, |Pc.rho c * Pc.a c * secScore (Pc.A c) (Pc.B c) Bk e univ fix0| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, Pc.law.μ c * |Msec (Pc.A c) (Pc.B c) Bk e k| := by
          refine sum_le_sum fun c _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ Pc.rho c from Pc.law.nonneg c)]
          have h1 := Pc.a_abs c
          have h2 := abs_secScore_le_Msec (A := Pc.A c) (B := Pc.B c) (e := e) hsec
          have h3 : 0 ≤ Pc.law.μ c := Pc.law.nonneg c
          rw [abs_of_nonneg (Msec_nonneg _ _ _ _ _)]
          change Pc.law.μ c * |Pc.a c| * |secScore (Pc.A c) (Pc.B c) Bk e univ fix0| ≤
            Pc.law.μ c * Msec (Pc.A c) (Pc.B c) Bk e k
          calc Pc.law.μ c * |Pc.a c| * |secScore (Pc.A c) (Pc.B c) Bk e univ fix0|
              ≤ Pc.law.μ c * 1 * Msec (Pc.A c) (Pc.B c) Bk e k := by
                gcongr
            _ = _ := by ring
      _ = E Pc.law (fun c => |Msec (Pc.A c) (Pc.B c) Bk e k|) := (E_real _ _).symm
      _ ≤ rmom Pc.law (ppar n k k) (fun c => Msec (Pc.A c) (Pc.B c) Bk e k) :=
          main_E_abs_le_rmom _ hpk1 _
      _ = amp Pc Bk e k := by unfold amp; rw [if_neg (by omega)]
      _ ≤ Xb := amp_bound hL4 hk hkn Pc Bk e he
  have hL := level_from_blocks P.fn hk Xb hXb0 hX
  have hfac : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _
  have hUb : U ≤ 4 * P.c + 120 * (4 * Rpar n k) := by
    refine hmom _ ?_
    have : (1 : ℝ) ≤ Rpar n k := by
      have h1 := main_R_ge (n := n) (k := k)
      have hΛ := main_Lam_ge (le_trans hk hkn)
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
      nlinarith
    linarith
  have hnum := main_numeric hk hkn hc1 hU0 hUb
  calc L1k P.fn k ≤ (k : ℝ) ^ k / k.factorial * Xb := hL
    _ ≤ Real.exp 1 ^ k * Xb := mul_le_mul_of_nonneg_right hfac hXb0
    _ = (Real.exp 1 * (2 * (Real.exp (1 / 4) / Real.log 2) * hpar n k *
          (k * (hpar n k : ℝ) ^ 2 * Dpar (hpar n k) ^ 2 * Real.sqrt U))) ^ k := by
        rw [hXb]; exact (mul_pow _ _ _).symm
    _ ≤ ((Cchoi * k * Lam n) ^ 42 * Real.sqrt P.c / 2) ^ k :=
        pow_le_pow_left₀ (by positivity) hnum k

/-- **Theorem 1** for fractional rectangle partitions, under the Lemma 4 hypothesis. -/
theorem thm1_frac_of (hL4 : Lemma4Stmt) {ι : Type} [Fintype ι] (P : FracPart n ι) (k : ℕ) :
    L1k P.fn k ≤ ((Cchoi * k * Lam n) ^ 42 * Real.sqrt P.c) ^ k := by
  refine (main_thm1_frac_half hL4 P k).trans (pow_le_pow_left₀ ?_ ?_ k)
  · have : 0 ≤ (Cchoi * k * Lam n) ^ 42 := by positivity
    positivity
  · have : 0 ≤ (Cchoi * k * Lam n) ^ 42 * Real.sqrt P.c := by
      have : 0 ≤ (Cchoi * k * Lam n) ^ 42 := by positivity
      positivity
    linarith

/-! ## 4. Protocols -/

/-- The transcripts that occur. -/
def transSet (p : Proto n) : Finset (List Bool) :=
  univ.image (fun ω : Omega n => p.trans ω.1 ω.2)

theorem card_transSet_le (p : Proto n) : (transSet p).card ≤ 2 ^ p.depth := by
  induction p with
  | leaf b =>
    unfold transSet
    refine (card_le_card (s := univ.image (fun ω : Omega n => (Proto.leaf b).trans ω.1 ω.2))
      (t := {[]}) ?_).trans (by simp [Proto.depth])
    intro τ hτ
    obtain ⟨ω, -, rfl⟩ := mem_image.1 hτ
    simp [Proto.trans]
  | alice f l r ihl ihr =>
    have hsub : transSet (Proto.alice f l r) ⊆
        (transSet l).image (List.cons false) ∪ (transSet r).image (List.cons true) := by
      intro τ hτ
      unfold transSet at hτ
      obtain ⟨ω, -, rfl⟩ := mem_image.1 hτ
      simp only [Proto.trans]
      rw [mem_union]
      cases hf : f ω.1
      · left; exact mem_image.2 ⟨_, mem_image.2 ⟨ω, mem_univ _, rfl⟩, by simp⟩
      · right; exact mem_image.2 ⟨_, mem_image.2 ⟨ω, mem_univ _, rfl⟩, by simp⟩
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    refine (add_le_add card_image_le card_image_le).trans ?_
    simp only [Proto.depth, pow_succ]
    have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega
  | bob g l r ihl ihr =>
    have hsub : transSet (Proto.bob g l r) ⊆
        (transSet l).image (List.cons false) ∪ (transSet r).image (List.cons true) := by
      intro τ hτ
      unfold transSet at hτ
      obtain ⟨ω, -, rfl⟩ := mem_image.1 hτ
      simp only [Proto.trans]
      rw [mem_union]
      cases hg : g ω.2
      · left; exact mem_image.2 ⟨_, mem_image.2 ⟨ω, mem_univ _, rfl⟩, by simp⟩
      · right; exact mem_image.2 ⟨_, mem_image.2 ⟨ω, mem_univ _, rfl⟩, by simp⟩
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    refine (add_le_add card_image_le card_image_le).trans ?_
    simp only [Proto.depth, pow_succ]
    have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega

/-- The leaf rectangle of a transcript. -/
def main_SA (p : Proto n) (τ : List Bool) : Finset (Cube n) := (Proto.leaf_rect p τ).choose
def main_SB (p : Proto n) (τ : List Bool) : Finset (Cube n) :=
  (Proto.leaf_rect p τ).choose_spec.choose
lemma main_S_spec (p : Proto n) (τ : List Bool) (x y : Cube n) :
    p.trans x y = τ ↔ x ∈ main_SA p τ ∧ y ∈ main_SB p τ :=
  (Proto.leaf_rect p τ).choose_spec.choose_spec x y

/-- A representative input of an occurring transcript. -/
def main_rep (p : Proto n) (τ : {τ // τ ∈ transSet p}) : Omega n :=
  (mem_image.1 τ.2).choose
lemma main_rep_spec (p : Proto n) (τ : {τ // τ ∈ transSet p}) :
    p.trans (main_rep p τ).1 (main_rep p τ).2 = τ.1 :=
  (mem_image.1 τ.2).choose_spec.2

lemma main_rind_proto (p : Proto n) (τ : List Bool) (ω : Omega n) :
    rind (main_SA p τ) (main_SB p τ) ω = if p.trans ω.1 ω.2 = τ then 1 else 0 := by
  unfold rind
  by_cases h : p.trans ω.1 ω.2 = τ
  · rw [if_pos ((main_S_spec p τ ω.1 ω.2).1 h), if_pos h]
  · rw [if_neg (fun h' => h ((main_S_spec p τ ω.1 ω.2).2 h')), if_neg h]

lemma main_sum_transSet (p : Proto n) (g : {τ // τ ∈ transSet p} → ℝ) (ω : Omega n) :
    ∑ τ : {τ // τ ∈ transSet p}, (if p.trans ω.1 ω.2 = τ.1 then g τ else 0) =
      g ⟨p.trans ω.1 ω.2, mem_image.2 ⟨ω, mem_univ _, rfl⟩⟩ := by
  rw [sum_eq_single ⟨p.trans ω.1 ω.2, mem_image.2 ⟨ω, mem_univ _, rfl⟩⟩]
  · simp
  · intro τ _ hτ
    rw [if_neg]
    intro h; apply hτ; exact Subtype.ext h.symm
  · intro h; exact absurd (mem_univ _) h

/-- A deterministic protocol of depth `d` is a fractional rectangle partition with `W ≤ 2^d`. -/
theorem exists_frac_proto (p : Proto n) :
    ∃ P : FracPart n {τ // τ ∈ transSet p},
      P.fn = (fun ω => p.eval ω.1 ω.2) ∧ P.W ≤ 2 ^ p.depth := by
  classical
  let P : FracPart n {τ // τ ∈ transSet p} :=
    { A := fun τ => main_SA p τ.1
      B := fun τ => main_SB p τ.1
      w := fun _ => 1
      a := fun τ => p.eval (main_rep p τ).1 (main_rep p τ).2
      A_ne := fun τ => ⟨(main_rep p τ).1, ((main_S_spec p τ.1 _ _).1 (main_rep_spec p τ)).1⟩
      B_ne := fun τ => ⟨(main_rep p τ).2, ((main_S_spec p τ.1 _ _).1 (main_rep_spec p τ)).2⟩
      w_nonneg := fun _ => zero_le_one
      a_abs := fun τ => (Proto.abs_eval p _ _).le
      cover := fun ω => by
        simp only [one_mul, main_rind_proto]
        have := main_sum_transSet p (fun _ => 1) ω
        simpa using this }
  refine ⟨P, ?_, ?_⟩
  · funext ω
    change ∑ τ : {τ // τ ∈ transSet p}, 1 * p.eval (main_rep p τ).1 (main_rep p τ).2 *
      rind (main_SA p τ.1) (main_SB p τ.1) ω = _
    simp only [one_mul, main_rind_proto, mul_ite, mul_one, mul_zero]
    rw [main_sum_transSet p (fun τ => p.eval (main_rep p τ).1 (main_rep p τ).2) ω]
    unfold Proto.eval
    congr 1
    exact Proto.out_eq_of_trans_eq p (main_rep_spec p _)
  · change ∑ _τ : {τ // τ ∈ transSet p}, (1 : ℝ) ≤ 2 ^ p.depth
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    exact_mod_cast card_transSet_le p

/-- **Theorem 1** for deterministic protocols of cost at most `b`, under the Lemma 4 hypothesis. -/
theorem thm1_proto_of (hL4 : Lemma4Stmt) (p : Proto n) (b k : ℕ) (hb : 1 ≤ b) (hp : p.depth ≤ b) :
    L1k (fun ω => p.eval ω.1 ω.2) k ≤ ((Cchoi * k * Lam n) ^ 42 * Real.sqrt b) ^ k := by
  obtain ⟨P, hfn, hW⟩ := exists_frac_proto p
  have h := main_thm1_frac_half hL4 P k
  rw [hfn] at h
  refine h.trans (pow_le_pow_left₀ ?_ ?_ k)
  · have : 0 ≤ (Cchoi * k * Lam n) ^ 42 := by positivity
    positivity
  · have hW1 := W_ge_one P
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hc : P.c ≤ 4 * b := by
      unfold FracPart.c
      have h1 : Real.log P.W ≤ Real.log ((2 : ℝ) ^ b) := by
        refine Real.log_le_log (by linarith) (hW.trans ?_)
        exact pow_le_pow_right₀ (by norm_num) hp
      rw [Real.log_pow] at h1
      have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      nlinarith
    have hs : Real.sqrt P.c ≤ 2 * Real.sqrt b := by
      calc Real.sqrt P.c ≤ Real.sqrt (4 * b) := Real.sqrt_le_sqrt hc
        _ = 2 * Real.sqrt b := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    have : 0 ≤ (Cchoi * k * Lam n) ^ 42 := by positivity
    nlinarith

/-- **Theorem 1** for randomized protocols, under the Lemma 4 hypothesis. -/
theorem thm1_rand_of (hL4 : Lemma4Stmt) {ι : Type} [Fintype ι] (R : RProto n ι) (b k : ℕ)
    (hb : 1 ≤ b) (hR : R.Cost b) :
    L1k R.eval k ≤ ((Cchoi * k * Lam n) ^ 42 * Real.sqrt b) ^ k := by
  obtain ⟨j, hj⟩ := R.L1k_le_comp k
  exact hj.trans (thm1_proto_of hL4 (R.comp j) b k hb (hR j))

lemma main_Lam_le {ell : ℕ} (hn : 2 * n ≤ 2 ^ ell) : 0 ≤ Lam n ∧ Lam n ≤ ell := by
  unfold Lam
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    have h2 : (2 * (n : ℝ)) ≤ 2 ^ ell := by exact_mod_cast hn
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    calc Real.log (2 * n) ≤ Real.log ((2 : ℝ) ^ ell) := Real.log_le_log (by linarith) h2
      _ = ell * Real.log 2 := by rw [Real.log_pow]
      _ ≤ ell := by
          have := Real.log_two_lt_d9
          have : (0 : ℝ) ≤ ell := Nat.cast_nonneg _
          nlinarith

/-- **Theorem 1**, in the form comparable with `level_two_rand`, under the Lemma 4 hypothesis. -/
theorem thm1_rand_ell_of (hL4 : Lemma4Stmt) {ι : Type} [Fintype ι] (R : RProto n ι) (b k ell : ℕ)
    (hb : 1 ≤ b) (hR : R.Cost b) (hn : 2 * n ≤ 2 ^ ell) :
    L1k R.eval k ≤ ((Cchoi * k * ell) ^ 42 * Real.sqrt b) ^ k := by
  refine (thm1_rand_of hL4 R b k hb hR).trans (pow_le_pow_left₀ ?_ ?_ k)
  · have h := (main_Lam_le hn).1
    have : 0 ≤ Cchoi := by unfold Cchoi; norm_num
    positivity
  · obtain ⟨h0, h1⟩ := main_Lam_le hn
    have hC : 0 ≤ Cchoi := by unfold Cchoi; norm_num
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have : (Cchoi * k * Lam n) ^ 42 ≤ (Cchoi * k * ell) ^ 42 :=
      pow_le_pow_left₀ (by positivity) (by gcongr) 42
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)

end XorFG.Choi

#print axioms XorFG.Choi.main_thm1_frac_half
#print axioms XorFG.Choi.thm1_frac_of
#print axioms XorFG.Choi.card_transSet_le
#print axioms XorFG.Choi.exists_frac_proto
#print axioms XorFG.Choi.thm1_proto_of
#print axioms XorFG.Choi.thm1_rand_of
#print axioms XorFG.Choi.thm1_rand_ell_of
