import XorFG.Choi.Main3

/-!
# Choi, Theorem 1, assembly part 4: the recurrence (26)

Blueprint section 4.7. Source: K. Choi, Zenodo 10.5281/zenodo.25145088, Section 6, eq. (26).

* `main_rmom_Msec`: the maximum over the at most `(2n)^k` sections of one order costs
  `N^{1/p} ≤ e^{1/4}` in `L^p` (since `p_r ≥ 4kΛ`).
* `amp_bound`: induction on `r` with `C₁ h ≥ 1`, `C₁ = e^{1/4}/ln 2`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

variable {n : ℕ}

lemma main_card_secs_le {k : ℕ} (Bk : Blocks n k) (r : ℕ) :
    ((secs Bk r).card : ℝ) ≤ (2 * (n : ℝ)) ^ k := by
  unfold secs
  rw [card_product, Fintype.card_piFinset]
  have h1 : (univ.filter (fun S : Finset (Fin k) => S.card = r)).card ≤ 2 ^ k := by
    refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_finset, Fintype.card_fin]
  have h2 : ∏ a, (Bk.blk a).card ≤ n ^ k := by
    calc ∏ a, (Bk.blk a).card ≤ ∏ _a : Fin k, n :=
          Finset.prod_le_prod' fun a _ => by simpa using card_le_univ (Bk.blk a)
      _ = n ^ k := by rw [Fin.prod_const]
  have : ((univ.filter (fun S : Finset (Fin k) => S.card = r)).card * ∏ a, (Bk.blk a).card : ℕ)
      ≤ 2 ^ k * n ^ k := Nat.mul_le_mul h1 h2
  rw [mul_pow]
  exact_mod_cast this

lemma main_Msec_pow_le {A B : Finset (Cube n)} {k : ℕ} (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    (r : ℕ) {p : ℝ} (hp : 0 < p) :
    |Msec A B Bk e r| ^ p ≤ ∑ σ ∈ secs Bk r, |secScore A B Bk e σ.1 σ.2| ^ p := by
  rw [abs_of_nonneg (Msec_nonneg _ _ _ _ _)]
  rcases (secs Bk r).eq_empty_or_nonempty with h0 | hne
  · have : Msec A B Bk e r = 0 := by unfold Msec; rw [h0]; simp
    rw [this, Real.zero_rpow hp.ne']
    exact sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  · obtain ⟨σ, hσ, heq⟩ := Finset.exists_mem_eq_sup (secs Bk r) hne
      (fun σ : Finset (Fin k) × (Fin k → Fin n) => ‖secScore A B Bk e σ.1 σ.2‖₊)
    have hM : Msec A B Bk e r = |secScore A B Bk e σ.1 σ.2| := by
      unfold Msec; rw [heq, coe_nnnorm, Real.norm_eq_abs]
    rw [hM]
    exact single_le_sum (f := fun σ : Finset (Fin k) × (Fin k → Fin n) =>
      |secScore A B Bk e σ.1 σ.2| ^ p) (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hσ

/-- The maximum over sections costs `N^{1/p}`. -/
lemma main_rmom_Msec {κ : Type} [Fintype κ] {h : ℕ} {Q : ℝ} (Pc : CleanFrac n κ h Q) {k : ℕ}
    (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ) (r : ℕ) {p : ℝ} (hp : 0 < p) {m : ℝ} (hm : 0 ≤ m)
    (hσ : ∀ σ ∈ secs Bk r, rmom Pc.law p (fun c => secScore (Pc.A c) (Pc.B c) Bk e σ.1 σ.2) ≤ m) :
    rmom Pc.law p (fun c => Msec (Pc.A c) (Pc.B c) Bk e r)
      ≤ ((secs Bk r).card : ℝ) ^ p⁻¹ * m := by
  have hN0 : (0 : ℝ) ≤ (secs Bk r).card := Nat.cast_nonneg _
  refine rmom_le_of Pc.law hp (mul_nonneg (Real.rpow_nonneg hN0 _) hm) ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hN0 _) hm, Real.rpow_inv_rpow hN0 hp.ne']
  calc E Pc.law (fun c => |Msec (Pc.A c) (Pc.B c) Bk e r| ^ p)
      ≤ E Pc.law (fun c => ∑ σ ∈ secs Bk r, |secScore (Pc.A c) (Pc.B c) Bk e σ.1 σ.2| ^ p) :=
        E_mono _ fun c => main_Msec_pow_le Bk e r hp
    _ = ∑ σ ∈ secs Bk r, E Pc.law (fun c => |secScore (Pc.A c) (Pc.B c) Bk e σ.1 σ.2| ^ p) :=
        E_sum _ _ _
    _ ≤ ∑ σ ∈ secs Bk r, m ^ p := by
        refine sum_le_sum fun σ hs => ?_
        rw [← rmom_rpow Pc.law hp]
        exact Real.rpow_le_rpow (rmom_nonneg _ _ _) (hσ σ hs) hp.le
    _ = ((secs Bk r).card : ℝ) * m ^ p := by rw [sum_const, nsmul_eq_mul]

lemma main_N_rpow_le {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {N p : ℝ} (hN0 : 0 ≤ N)
    (hN : N ≤ (2 * (n : ℝ)) ^ k) (hp : 4 * (k : ℝ) * Lam n ≤ p) :
    N ^ p⁻¹ ≤ Real.exp (1 / 4) := by
  have hΛ := main_Lam_pos (le_trans hk hkn)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hk hkn
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (inv_pos.2 hp0).ne']; exact (Real.exp_pos _).le
  · calc N ^ p⁻¹ ≤ ((2 * (n : ℝ)) ^ k) ^ p⁻¹ :=
          Real.rpow_le_rpow hN0 hN (inv_nonneg.2 hp0.le)
      _ = Real.exp (k * Lam n / p) := by
          rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
          unfold Lam; congr 1
      _ ≤ Real.exp (1 / 4) := by
          refine Real.exp_le_exp.2 ?_
          rw [div_le_iff₀ hp0]; linarith

lemma main_geom_y {y : ℝ} (hy : 1 ≤ y) (r : ℕ) :
    y * ∑ u ∈ Icc 1 r, (2 * y) ^ (r - u) ≤ (2 * y) ^ r := by
  have hS : ∀ r : ℕ, (2 * y - 1) * ∑ u ∈ Icc 1 r, (2 * y) ^ (r - u) = (2 * y) ^ r - 1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero]
      have : ∑ u ∈ Icc 1 r, (2 * y) ^ (r + 1 - u) = (2 * y) * ∑ u ∈ Icc 1 r, (2 * y) ^ (r - u) := by
        rw [mul_sum]
        refine sum_congr rfl fun u hu => ?_
        rw [mem_Icc] at hu
        rw [show r + 1 - u = (r - u) + 1 by omega, pow_succ]; ring
      rw [this, mul_add, ← mul_assoc, mul_comm (2 * y - 1) (2 * y), mul_assoc, ih, pow_succ]
      ring
  have h1 := hS r
  have h2 : 0 ≤ ∑ u ∈ Icc 1 r, (2 * y) ^ (r - u) := sum_nonneg fun _ _ => by positivity
  nlinarith

/-- **Eq. (26).** `a_k ≤ (2 C₁ h B*)^k` with `C₁ = e^{1/4}/ln 2` and `B* = k h² D² √U`. -/
theorem amp_bound (hL4 : Lemma4Stmt) {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (Pc : CleanFrac n κ (hpar n k) (Qpar (hpar n k))) (Bk : Blocks n k)
    (e : (Fin k → Fin n) → ℝ) (he : ∀ i, |e i| ≤ 1) :
    amp Pc Bk e k ≤ (2 * (Real.exp (1 / 4) / Real.log 2) * hpar n k *
      (k * (hpar n k : ℝ) ^ 2 * Dpar (hpar n k) ^ 2 *
        Real.sqrt (rmom Pc.law (4 * Rpar n k) Pc.toFracPart.ell))) ^ k := by
  set D := Dpar (hpar n k)
  set U := rmom Pc.law (4 * Rpar n k) Pc.toFracPart.ell
  set Bs : ℝ := k * (hpar n k : ℝ) ^ 2 * D ^ 2 * Real.sqrt U with hBs
  set y : ℝ := Real.exp (1 / 4) / Real.log 2 * hpar n k with hydef
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨hp1k, -, -, -⟩ := ppar_props hk hkn hk le_rfl hk le_rfl
  have hh1 : 1 ≤ hpar n k := by
    obtain ⟨-, hp2, -, -⟩ := ppar_props hk hkn hk le_rfl hk le_rfl
    have hΛ := main_Lam_pos (le_trans hk hkn)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (0 : ℝ) < ppar n k k := lt_of_lt_of_le (by positivity) hp2
    have : 1 ≤ ppar n k k := by exact_mod_cast this
    exact le_trans this (le_trans (Nat.le_mul_of_pos_left _ hk) hp1k)
  have hy1 : 1 ≤ y := by
    have h1 : (1 : ℝ) ≤ hpar n k := by exact_mod_cast hh1
    have h2 : 1 ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
    have h3 : 1 ≤ Real.exp (1 / 4) / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    rw [hydef]; nlinarith
  have hBs0 : 0 ≤ Bs := by rw [hBs]; positivity
  clear_value Bs y
  set x : ℝ := 2 * y * Bs with hxdef
  have hx0 : 0 ≤ x := by rw [hxdef]; nlinarith
  rw [show 2 * (Real.exp (1 / 4) / Real.log 2) * (hpar n k : ℝ) * Bs = x by rw [hxdef, hydef]; ring]
  -- strong induction on the order
  have key : ∀ r, r ≤ k → amp Pc Bk e r ≤ x ^ r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hrk
      rcases Nat.eq_zero_or_pos r with h0 | hr
      · subst h0; unfold amp; simp
      · obtain ⟨hp1, hp2, -, -⟩ := ppar_props hk hkn hr hrk hr le_rfl
        have hp0 : (0 : ℝ) < ppar n k r := by
          have hΛ := main_Lam_pos (le_trans hk hkn)
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          exact lt_of_lt_of_le (by positivity) hp2
        have hph : (ppar n k r : ℝ) ≤ hpar n k := by
          have : ppar n k r ≤ hpar n k := le_trans (Nat.le_mul_of_pos_left _ hr) hp1
          exact_mod_cast this
        set m : ℝ := ppar n k r / Real.log 2 * ∑ u ∈ Finset.Icc 1 r,
          (r * (hpar n k : ℝ) ^ 2 * D ^ 2 * Real.sqrt U) ^ u * amp Pc Bk e (r - u) with hmdef
        have hm0 : 0 ≤ m := by
          rw [hmdef]
          exact mul_nonneg (by positivity)
            (sum_nonneg fun u _ => mul_nonneg (by positivity) (amp_nonneg _ _ _ _))
        have hsec : ∀ σ ∈ secs Bk r,
            rmom Pc.law (ppar n k r) (fun c => secScore (Pc.A c) (Pc.B c) Bk e σ.1 σ.2) ≤ m := by
          intro σ hσ
          unfold secs at hσ
          rw [mem_product, mem_filter, Fintype.mem_piFinset] at hσ
          exact score_moment hL4 hk hkn Pc Bk e he hσ.1.2 hr σ.2 hσ.2
        have hamp : amp Pc Bk e r = rmom Pc.law (ppar n k r)
            (fun c => Msec (Pc.A c) (Pc.B c) Bk e r) := by
          unfold amp; rw [if_neg (by omega)]
        have hstep := main_rmom_Msec Pc Bk e r hp0 hm0 hsec
        have hN := main_N_rpow_le hk hkn (Nat.cast_nonneg _) (main_card_secs_le Bk r) hp2
        have hrk' : (r : ℝ) ≤ k := by exact_mod_cast hrk
        -- bound `m` with the induction hypothesis
        have hm : m ≤ (hpar n k : ℝ) / Real.log 2 * ∑ u ∈ Icc 1 r, Bs ^ u * x ^ (r - u) := by
          rw [hmdef]
          refine mul_le_mul (div_le_div_of_nonneg_right hph hl2.le)
            (sum_le_sum fun u hu => ?_) (sum_nonneg fun u _ => mul_nonneg (by positivity)
              (amp_nonneg _ _ _ _)) (by positivity)
          rw [mem_Icc] at hu
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ u) (ih (r - u) (by omega) (by omega))
            (amp_nonneg _ _ _ _) (by positivity)
          rw [hBs]
          have : 0 ≤ (hpar n k : ℝ) ^ 2 * D ^ 2 * Real.sqrt U := by positivity
          nlinarith
        have hgeom : (Real.exp (1 / 4)) * ((hpar n k : ℝ) / Real.log 2 *
            ∑ u ∈ Icc 1 r, Bs ^ u * x ^ (r - u)) ≤ x ^ r := by
          have h1 : ∀ u ∈ Icc 1 r, Bs ^ u * x ^ (r - u) = Bs ^ r * (2 * y) ^ (r - u) := by
            intro u hu
            rw [mem_Icc] at hu
            rw [hxdef, mul_pow, ← mul_assoc, mul_comm (Bs ^ u), mul_assoc, ← pow_add,
              show u + (r - u) = r by omega]
            ring
          rw [sum_congr rfl h1, ← mul_sum]
          have h2 := main_geom_y hy1 r
          have h3 : Real.exp (1 / 4) * ((hpar n k : ℝ) / Real.log 2 *
              (Bs ^ r * ∑ u ∈ Icc 1 r, (2 * y) ^ (r - u))) =
              Bs ^ r * (y * ∑ u ∈ Icc 1 r, (2 * y) ^ (r - u)) := by
            rw [hydef]; ring
          rw [h3, hxdef, mul_pow]
          rw [show (2 * y) ^ r * Bs ^ r = Bs ^ r * (2 * y) ^ r by ring]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        calc amp Pc Bk e r ≤ ((secs Bk r).card : ℝ) ^ (ppar n k r : ℝ)⁻¹ * m := by
              rw [hamp]; exact hstep
          _ ≤ Real.exp (1 / 4) * ((hpar n k : ℝ) / Real.log 2 *
              ∑ u ∈ Icc 1 r, Bs ^ u * x ^ (r - u)) :=
              mul_le_mul hN hm hm0 (Real.exp_pos _).le
          _ ≤ x ^ r := hgeom
  exact key k le_rfl

end XorFG.Choi

#print axioms XorFG.Choi.amp_bound
