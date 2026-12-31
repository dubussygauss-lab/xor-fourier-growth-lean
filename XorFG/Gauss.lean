import Mathlib
import XorFG.CorHyp

/-!
# Section 8 of the Correia preprint: Gaussian interpolation (`GaussStep`)

See `NOTES_Gauss.md` for the structure of the proof.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section
namespace XorFG.Gauss
open Finset MeasureTheory ProbabilityTheory Real Filter Topology
open XorFG.CorHyp


/-! ## 1. The `C²` odd cutoff -/

lemma hasDerivAt_ite {f g : ℝ → ℝ} {a x d : ℝ} (hf : x ≤ a → HasDerivAt f d x)
    (hg : a ≤ x → HasDerivAt g d x) (hfg : f a = g a) :
    HasDerivAt (fun y => if y ≤ a then f y else g y) d x := by
  rcases lt_trichotomy x a with h | rfl | h
  · refine (hf h.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    have hy' : y ≤ a := le_of_lt hy
    simp only [hy', ite_true]
  · have h1 : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) d (Set.Iic x) x :=
      (hf le_rfl).hasDerivWithinAt.congr (fun y hy => by simp [show y ≤ x from hy]) (by simp)
    have h2 : HasDerivWithinAt (fun y => if y ≤ x then f y else g y) d (Set.Ici x) x :=
      (hg le_rfl).hasDerivWithinAt.congr (fun y hy => by
        rcases eq_or_lt_of_le (show x ≤ y from hy) with rfl | hlt
        · simp [hfg]
        · simp [not_le.mpr hlt]) (by simp [hfg])
    have := h1.union h2
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · refine (hg h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    have hy' : ¬ y ≤ a := not_le.mpr hy
    simp only [hy', ite_false]

lemma hasDerivAt_ite' {f g f' g' : ℝ → ℝ} {a x : ℝ} (hf : x ≤ a → HasDerivAt f (f' x) x)
    (hg : a ≤ x → HasDerivAt g (g' x) x) (hfg : f a = g a) (hfg' : f' a = g' a) :
    HasDerivAt (fun y => if y ≤ a then f y else g y) (if x ≤ a then f' x else g' x) x := by
  apply hasDerivAt_ite _ _ hfg
  · intro h; rw [if_pos h]; exact hf h
  · intro h
    rcases eq_or_lt_of_le h with rfl | h'
    · rw [if_pos le_rfl, hfg']; exact hg le_rfl
    · rw [if_neg (not_le.mpr h')]; exact hg h

def sP (w : ℝ) : ℝ := w - w ^ 3 + w ^ 4 / 2
def pP (w : ℝ) : ℝ := 1 - 3 * w ^ 2 + 2 * w ^ 3
def qP (w : ℝ) : ℝ := -6 * w + 6 * w ^ 2

lemma hasDerivAt_sP (w : ℝ) : HasDerivAt sP (pP w) w := by
  have := ((hasDerivAt_id w).sub ((hasDerivAt_id w).pow 3)).add
    (((hasDerivAt_id w).pow 4).div_const 2)
  convert this using 1
  · funext x; simp [sP]
  · simp [pP]; ring

lemma hasDerivAt_pP (w : ℝ) : HasDerivAt pP (qP w) w := by
  have := ((hasDerivAt_const w (1:ℝ)).sub (((hasDerivAt_id w).pow 2).const_mul 3)).add
    (((hasDerivAt_id w).pow 3).const_mul 2)
  convert this using 1
  · funext x; simp [pP]
  · simp [qP]; ring

lemma hasDerivAt_sP_comp (x c e : ℝ) :
    HasDerivAt (fun y => sP (e * y + c)) (pP (e * x + c) * e) x := by
  have h1 : HasDerivAt (fun y => e * y + c) e x := by
    simpa using ((hasDerivAt_id x).const_mul e).add_const c
  exact (hasDerivAt_sP _).comp x h1

lemma hasDerivAt_pP_comp (x c e : ℝ) :
    HasDerivAt (fun y => pP (e * y + c)) (qP (e * x + c) * e) x := by
  have h1 : HasDerivAt (fun y => e * y + c) e x := by
    simpa using ((hasDerivAt_id x).const_mul e).add_const c
  exact (hasDerivAt_pP _).comp x h1

def cutR (x : ℝ) : ℝ := if x ≤ 3 / 2 then 1 / 2 + sP (1 * x + -(1 / 2)) else 1
def cutM (x : ℝ) : ℝ := if x ≤ 1 / 2 then x else cutR x
def cutL (x : ℝ) : ℝ := if x ≤ -1 / 2 then -(1 / 2 + sP ((-1) * x + -(1 / 2))) else cutM x
/-- The odd `C²` cutoff `σ`. -/
def cut (x : ℝ) : ℝ := if x ≤ -3 / 2 then -1 else cutL x

def cutR' (x : ℝ) : ℝ := if x ≤ 3 / 2 then pP (1 * x + -(1 / 2)) else 0
def cutM' (x : ℝ) : ℝ := if x ≤ 1 / 2 then 1 else cutR' x
def cutL' (x : ℝ) : ℝ := if x ≤ -1 / 2 then pP ((-1) * x + -(1 / 2)) else cutM' x
def cut' (x : ℝ) : ℝ := if x ≤ -3 / 2 then 0 else cutL' x

def cutR'' (x : ℝ) : ℝ := if x ≤ 3 / 2 then qP (1 * x + -(1 / 2)) else 0
def cutM'' (x : ℝ) : ℝ := if x ≤ 1 / 2 then 0 else cutR'' x
def cutL'' (x : ℝ) : ℝ := if x ≤ -1 / 2 then -qP ((-1) * x + -(1 / 2)) else cutM'' x
def cut'' (x : ℝ) : ℝ := if x ≤ -3 / 2 then 0 else cutL'' x

lemma hasDerivAt_cut (x : ℝ) : HasDerivAt cut (cut' x) x := by
  have hR : ∀ x, HasDerivAt cutR (cutR' x) x := fun x =>
    hasDerivAt_ite' (f := fun x => 1 / 2 + sP (1 * x + -(1 / 2))) (g := fun _ => 1)
      (f' := fun x => pP (1 * x + -(1 / 2))) (g' := fun _ => 0)
      (fun _ => by simpa using (hasDerivAt_sP_comp x (-(1/2)) 1).const_add (1/2))
      (fun _ => hasDerivAt_const _ _) (by norm_num [sP]) (by norm_num [pP])
  have hM : ∀ x, HasDerivAt cutM (cutM' x) x := fun x =>
    hasDerivAt_ite' (f := fun x => x) (g := cutR) (f' := fun _ => 1) (g' := cutR')
      (fun _ => hasDerivAt_id x) (fun _ => hR x) (by norm_num [cutR, sP])
      (by norm_num [cutR', pP])
  have hL : ∀ x, HasDerivAt cutL (cutL' x) x := fun x =>
    hasDerivAt_ite' (f := fun x => -(1 / 2 + sP ((-1) * x + -(1 / 2)))) (g := cutM)
      (f' := fun x => pP ((-1) * x + -(1 / 2))) (g' := cutM')
      (fun _ => by
        have := ((hasDerivAt_sP_comp x (-(1/2)) (-1)).const_add (1/2)).neg
        convert this using 1; ring)
      (fun _ => hM x) (by norm_num [cutM, sP]) (by norm_num [cutM', pP])
  exact hasDerivAt_ite' (f := fun _ => -1) (g := cutL) (f' := fun _ => 0) (g' := cutL')
      (fun _ => hasDerivAt_const _ _) (fun _ => hL x) (by norm_num [cutL, sP])
      (by norm_num [cutL', pP])

lemma hasDerivAt_cut' (x : ℝ) : HasDerivAt cut' (cut'' x) x := by
  have hR : ∀ x, HasDerivAt cutR' (cutR'' x) x := fun x =>
    hasDerivAt_ite' (f := fun x => pP (1 * x + -(1 / 2))) (g := fun _ => 0)
      (f' := fun x => qP (1 * x + -(1 / 2))) (g' := fun _ => 0)
      (fun _ => by simpa using (hasDerivAt_pP_comp x (-(1/2)) 1))
      (fun _ => hasDerivAt_const _ _) (by norm_num [pP]) (by norm_num [qP])
  have hM : ∀ x, HasDerivAt cutM' (cutM'' x) x := fun x =>
    hasDerivAt_ite' (f := fun _ => 1) (g := cutR') (f' := fun _ => 0) (g' := cutR'')
      (fun _ => hasDerivAt_const _ _) (fun _ => hR x) (by norm_num [cutR', pP])
      (by norm_num [cutR'', qP])
  have hL : ∀ x, HasDerivAt cutL' (cutL'' x) x := fun x =>
    hasDerivAt_ite' (f := fun x => pP ((-1) * x + -(1 / 2))) (g := cutM')
      (f' := fun x => -qP ((-1) * x + -(1 / 2))) (g' := cutM'')
      (fun _ => by simpa using (hasDerivAt_pP_comp x (-(1/2)) (-1)))
      (fun _ => hM x) (by norm_num [cutM', pP]) (by norm_num [cutM'', qP])
  exact hasDerivAt_ite' (f := fun _ => 0) (g := cutL') (f' := fun _ => 0) (g' := cutL'')
      (fun _ => hasDerivAt_const _ _) (fun _ => hL x) (by norm_num [cutL', pP])
      (by norm_num [cutL'', qP])

lemma sP_bounds {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : 0 ≤ sP w ∧ sP w ≤ 1 / 2 := by
  unfold sP
  constructor
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), mul_nonneg (mul_nonneg h0 h0) h0,
      pow_nonneg h0 4, mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (by linarith : (0:ℝ) ≤ 1 + w)]
  · have : 0 ≤ (1 - w) ^ 3 * (1 + w) := mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
    nlinarith [this]

lemma pP_bounds {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : 0 ≤ pP w ∧ pP w ≤ 1 := by
  unfold pP
  constructor
  · have : 0 ≤ (1 - w) ^ 2 * (1 + 2 * w) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith [this]
  · have : 0 ≤ w ^ 2 * (3 - 2 * w) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith [this]

lemma qP_bounds {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : |qP w| ≤ 2 := by
  unfold qP
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w - 1/2)]

lemma abs_cut_le (x : ℝ) : |cut x| ≤ 1 := by
  unfold cut cutL cutM cutR
  split_ifs with h1 h2 h3 h4
  · norm_num
  · have := sP_bounds (w := -1 * x + -(1/2)) (by linarith) (by linarith)
    rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · have := sP_bounds (w := 1 * x + -(1/2)) (by linarith) (by linarith)
    rw [abs_le]; constructor <;> linarith
  · norm_num

lemma cut'_nonneg_le (x : ℝ) : 0 ≤ cut' x ∧ cut' x ≤ 1 := by
  unfold cut' cutL' cutM' cutR'
  split_ifs with h1 h2 h3 h4
  · norm_num
  · exact pP_bounds (by linarith) (by linarith)
  · norm_num
  · exact pP_bounds (by linarith) (by linarith)
  · norm_num

lemma abs_cut'_le (x : ℝ) : |cut' x| ≤ 1 := by
  have := cut'_nonneg_le x; rw [abs_le]; constructor <;> linarith

lemma abs_cut''_le (x : ℝ) : |cut'' x| ≤ 2 := by
  unfold cut'' cutL'' cutM'' cutR''
  split_ifs with h1 h2 h3 h4
  · norm_num
  · rw [abs_neg]; exact qP_bounds (by linarith) (by linarith)
  · norm_num
  · exact qP_bounds (by linarith) (by linarith)
  · norm_num

lemma cut_eq_self {x : ℝ} (h : |x| ≤ 1 / 2) : cut x = x := by
  rw [abs_le] at h
  unfold cut cutL cutM
  rw [if_neg (by linarith), if_pos h.2]
  split_ifs with h1
  · have : x = -1/2 := by linarith
    subst this; norm_num [sP]
  · rfl

lemma cut_neg (x : ℝ) : cut (-x) = -cut x := by
  unfold cut cutL cutM cutR
  split_ifs <;> first | (exfalso; linarith) | (norm_num [sP]; done) | (ring_nf; done) | skip
  · obtain rfl : x = 3/2 := by linarith
    norm_num [sP]
  · obtain rfl : x = 1/2 := by linarith
    norm_num [sP]
  · obtain rfl : x = -1/2 := by linarith
    norm_num [sP]
  · obtain rfl : x = -3/2 := by linarith
    norm_num [sP]

lemma continuous_cut : Continuous cut :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_cut x).continuousAt
lemma continuous_cut' : Continuous cut' :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_cut' x).continuousAt
lemma measurable_cut'' : Measurable cut'' := by
  have : cut'' = deriv cut' := funext fun x => (hasDerivAt_cut' x).deriv.symm
  rw [this]; exact measurable_deriv _


/-! ## 2. Multilinear calculus, rounding, Hadamard -/

section Multi
variable {m : ℕ}

lemma hasDerivAt_polySum (T : Finset (Var m) → Finset (Var m)) (e : Finset (Var m) → ℝ)
    {W : ℝ → Var m → ℝ} {W' : Var m → ℝ} {x : ℝ}
    (hW : ∀ i, HasDerivAt (fun y => W y i) (W' i) x) :
    HasDerivAt (fun y => ∑ S : Finset (Var m), e S * ∏ k ∈ T S, W y k)
      (∑ i, (∑ S : Finset (Var m), if i ∈ T S then e S * ∏ k ∈ (T S).erase i, W x k else 0)
        * W' i) x := by
  have h : ∀ S : Finset (Var m), HasDerivAt (fun y => e S * ∏ k ∈ T S, W y k)
      (e S * ∑ i ∈ T S, (∏ k ∈ (T S).erase i, W x k) * W' i) x := by
    intro S
    have := HasDerivAt.fun_finsetProd (u := T S) (f := fun k y => W y k) (f' := W') (x := x)
      (fun i _ => hW i)
    simpa [smul_eq_mul] using this.const_mul (e S)
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun S _ => h S)
  convert this using 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- First partial derivative of a multilinear polynomial. -/
def d1 (c : Finset (Var m) → ℝ) (i : Var m) (w : Var m → ℝ) : ℝ :=
  ∑ S : Finset (Var m), if i ∈ S then c S * ∏ k ∈ S.erase i, w k else 0

/-- Derivative of `d1 c j` in the coordinate `i` (zero when `i = j`). -/
def d2' (c : Finset (Var m) → ℝ) (j i : Var m) (w : Var m → ℝ) : ℝ :=
  ∑ S : Finset (Var m), if i ∈ S.erase j then
    (if j ∈ S then c S else 0) * ∏ k ∈ (S.erase j).erase i, w k else 0

lemma hasDerivAt_mlExt (c : Finset (Var m) → ℝ) {W : ℝ → Var m → ℝ} {W' : Var m → ℝ} {x : ℝ}
    (hW : ∀ i, HasDerivAt (fun y => W y i) (W' i) x) :
    HasDerivAt (fun y => mlExt c (W y)) (∑ i, d1 c i (W x) * W' i) x :=
  hasDerivAt_polySum id c hW

lemma d1_eq (c : Finset (Var m) → ℝ) (j : Var m) (w : Var m → ℝ) :
    d1 c j w = ∑ S : Finset (Var m), (if j ∈ S then c S else 0) * ∏ k ∈ S.erase j, w k := by
  unfold d1
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

lemma hasDerivAt_d1 (c : Finset (Var m) → ℝ) (j : Var m) {W : ℝ → Var m → ℝ}
    {W' : Var m → ℝ} {x : ℝ} (hW : ∀ i, HasDerivAt (fun y => W y i) (W' i) x) :
    HasDerivAt (fun y => d1 c j (W y)) (∑ i, d2' c j i (W x) * W' i) x := by
  simp_rw [d1_eq]
  exact hasDerivAt_polySum (fun S => S.erase j) (fun S => if j ∈ S then c S else 0) hW

lemma d2'_eq (c : Finset (Var m) → ℝ) {i j : Var m} (h : i ≠ j) (w : Var m → ℝ) :
    d2' c j i w = d2 c j i w := by
  unfold d2' d2
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hj : j ∈ S <;> by_cases hi : i ∈ S <;> simp [Finset.mem_erase, hj, hi, h]

lemma abs_prod_le_one {T : Finset (Var m)} {w : Var m → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    |∏ k ∈ T, w k| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hw i)

/-- The crude constant `Σ |c_S|`. -/
def Cc (c : Finset (Var m) → ℝ) : ℝ := ∑ S : Finset (Var m), |c S|

lemma Cc_nonneg (c : Finset (Var m) → ℝ) : 0 ≤ Cc c :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_sum_ite_le (c : Finset (Var m) → ℝ) (P : Finset (Var m) → Prop) [DecidablePred P]
    (T : Finset (Var m) → Finset (Var m)) {w : Var m → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    |∑ S : Finset (Var m), if P S then c S * ∏ k ∈ T S, w k else 0| ≤ Cc c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  split_ifs
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_prod_le_one hw)
  · simp

lemma abs_mlExt_le (c : Finset (Var m) → ℝ) {w : Var m → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    |mlExt c w| ≤ Cc c := by
  have := abs_sum_ite_le c (fun _ => True) id hw
  simpa [mlExt] using this

lemma abs_d1_le (c : Finset (Var m) → ℝ) (i : Var m) {w : Var m → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    |d1 c i w| ≤ Cc c :=
  abs_sum_ite_le c (fun S => i ∈ S) (fun S => S.erase i) hw

lemma abs_d2'_le (c : Finset (Var m) → ℝ) (j i : Var m) {w : Var m → ℝ}
    (hw : ∀ i, |w i| ≤ 1) : |d2' c j i w| ≤ Cc c := by
  unfold d2'
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  split_ifs
  all_goals first
    | (rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_prod_le_one hw))
    | simp

/-! ### Rounding to independent signs -/

def sgnv (s : Var m → Bool) : Var m → ℝ := fun i => if s i then 1 else -1

def wt (w : Var m → ℝ) (s : Var m → Bool) : ℝ :=
  ∏ i, (if s i then (1 + w i) / 2 else (1 - w i) / 2)

lemma round_prod (T : Finset (Var m)) (w : Var m → ℝ) :
    ∑ s : Var m → Bool, wt w s * ∏ i ∈ T, sgnv s i = ∏ i ∈ T, w i := by
  have h1 : ∀ s : Var m → Bool, wt w s * ∏ i ∈ T, sgnv s i =
      ∏ i, ((if s i then (1 + w i) / 2 else (1 - w i) / 2) *
        (if i ∈ T then (if s i then 1 else -1) else 1)) := by
    intro s
    rw [Finset.prod_mul_distrib, wt, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    (if b then (1 + w i) / 2 else (1 - w i) / 2) * (if i ∈ T then (if b then 1 else -1) else 1))]
  rw [show ∏ i ∈ T, w i = ∏ i, (if i ∈ T then w i else 1) by
    rw [Finset.prod_ite_mem, Finset.univ_inter]]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : i ∈ T <;> simp [h] <;> ring

lemma sum_wt (w : Var m → ℝ) : ∑ s : Var m → Bool, wt w s = 1 := by
  simpa using round_prod ∅ w

lemma wt_nonneg {w : Var m → ℝ} (hw : ∀ i, |w i| ≤ 1) (s : Var m → Bool) : 0 ≤ wt w s := by
  unfold wt
  refine Finset.prod_nonneg fun i _ => ?_
  have := abs_le.mp (hw i)
  split_ifs <;> linarith

lemma round_mlExt (c : Finset (Var m) → ℝ) (w : Var m → ℝ) :
    ∑ s : Var m → Bool, wt w s * mlExt c (sgnv s) = mlExt c w := by
  unfold mlExt
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← round_prod S w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma isSign_sgnv (s : Var m → Bool) : IsSign (sgnv s) := by
  intro i; unfold sgnv; split_ifs <;> simp

lemma abs_sgnv_le (s : Var m → Bool) (i : Var m) : |sgnv s i| ≤ 1 := by
  unfold sgnv; split_ifs <;> simp

lemma sgnv_sq (s : Var m → Bool) (i : Var m) : sgnv s i * sgnv s i = 1 := by
  unfold sgnv; split_ifs <;> norm_num

/-- Transfer of a pointwise bound at sign points to the cube. -/
lemma mlExt_le_of_signs (c : Finset (Var m) → ℝ) (G : (Var m → ℝ) → ℝ)
    (h : ∀ s : Var m → Bool, mlExt c (sgnv s) ≤ G (sgnv s)) {w : Var m → ℝ}
    (hw : ∀ i, |w i| ≤ 1) :
    mlExt c w ≤ ∑ s : Var m → Bool, wt w s * G (sgnv s) := by
  rw [← round_mlExt]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (wt_nonneg hw s)

lemma le_mlExt_of_signs (c : Finset (Var m) → ℝ) (G : (Var m → ℝ) → ℝ)
    (h : ∀ s : Var m → Bool, G (sgnv s) ≤ mlExt c (sgnv s)) {w : Var m → ℝ}
    (hw : ∀ i, |w i| ≤ 1) :
    ∑ s : Var m → Bool, wt w s * G (sgnv s) ≤ mlExt c w := by
  rw [← round_mlExt]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (wt_nonneg hw s)

end Multi

section Had
variable {m : ℕ}

lemma card_cube : (Finset.univ : Finset (Cube' m)).card = 2 ^ m := by simp

lemma had_symm (a b : Cube' m) : had m a b = had m b a := by
  unfold had; congr 1; refine Finset.prod_congr rfl fun k _ => ?_; rw [Bool.and_comm]

lemma had_mul_self (a b : Cube' m) : had m a b * had m a b = (2 ^ m : ℝ)⁻¹ := by
  unfold had
  rw [div_mul_div_comm, ← Finset.prod_mul_distrib, Real.mul_self_sqrt (by positivity),
    Finset.prod_eq_one (fun k _ => by split_ifs <;> norm_num)]
  simp

lemma abs_had (a b : Cube' m) : |had m a b| = (Real.sqrt (2 ^ m))⁻¹ := by
  unfold had
  rw [abs_div, Finset.abs_prod, Finset.prod_eq_one (fun k _ => by split_ifs <;> simp),
    abs_of_pos (Real.sqrt_pos.2 (by positivity))]
  simp

lemma had_orth (b b' : Cube' m) :
    ∑ a, had m a b * had m a b' = if b = b' then 1 else 0 := by
  have h1 : ∀ a, had m a b * had m a b' = (2 ^ m : ℝ)⁻¹ * ∏ k,
      ((if a k && b k then (-1:ℝ) else 1) * (if a k && b' k then (-1:ℝ) else 1)) := by
    intro a; unfold had
    rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), Finset.prod_mul_distrib]; ring
  simp_rw [h1]; rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun k (x : Bool) =>
    (if x && b k then (-1:ℝ) else 1) * (if x && b' k then (-1:ℝ) else 1))]
  have h2 : ∀ k, ∑ x : Bool, (if x && b k then (-1:ℝ) else 1) *
      (if x && b' k then (-1:ℝ) else 1) = if b k = b' k then 2 else 0 := by
    intro k; rw [Fintype.sum_bool]; cases b k <;> cases b' k <;> norm_num
  simp_rw [h2]
  split_ifs with h
  · subst h; simp
  · obtain ⟨k, hk⟩ : ∃ k, b k ≠ b' k := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]

lemma had_orth' (a a' : Cube' m) :
    ∑ b, had m a b * had m a' b = if a = a' then 1 else 0 := by
  simp_rw [had_symm a, had_symm a']; exact had_orth a a'

/-- `Σ_a (Σ_b H(a,b) x_b)² = Σ_b x_b²`. -/
lemma had_norm (x : Cube' m → ℝ) : ∑ a, (∑ b, had m a b * x b) ^ 2 = ∑ b, x b ^ 2 := by
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
  have : ∀ b b', ∑ a, had m a b * x b * (had m a b' * x b') =
      (if b = b' then 1 else 0) * (x b * x b') := by
    intro b b'; rw [← had_orth b b', Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma had_norm' (y : Cube' m → ℝ) : ∑ b, (∑ a, had m a b * y a) ^ 2 = ∑ a, y a ^ 2 := by
  have : ∀ b, (∑ a, had m a b * y a) = ∑ a, had m b a * y a :=
    fun b => Finset.sum_congr rfl fun a _ => by rw [had_symm]
  simp_rw [this]; exact had_norm y

end Had

section Forr
variable {m : ℕ}

def TT (a b a' b' : Cube' m) : Finset (Var m) :=
  (if b = b' then ∅ else {Sum.inl b, Sum.inl b'}) ∪ (if a = a' then ∅ else {Sum.inr a, Sum.inr a'})

def Mu (b b' : Cube' m) (w : Var m → ℝ) : ℝ :=
  if b = b' then 1 else w (Sum.inl b) * w (Sum.inl b')
def Mv (a a' : Cube' m) (w : Var m → ℝ) : ℝ :=
  if a = a' then 1 else w (Sum.inr a) * w (Sum.inr a')

lemma prod_TT (a b a' b' : Cube' m) (v : Var m → ℝ) :
    ∏ i ∈ TT a b a' b', v i = Mu b b' v * Mv a a' v := by
  unfold TT Mu Mv
  rw [Finset.prod_union]
  · congr 1
    · split_ifs with h
      · simp
      · rw [Finset.prod_pair (by simpa using h)]
    · split_ifs with h
      · simp
      · rw [Finset.prod_pair (by simpa using h)]
  · rw [Finset.disjoint_left]
    intro i hi hi'
    split_ifs at hi hi' <;> simp at hi hi' <;> rcases hi with rfl | rfl <;>
      rcases hi' with h | h <;> cases h

lemma sign_pair (s : Var m → Bool) (a b a' b' : Cube' m) :
    (sgnv s (Sum.inl b) * sgnv s (Sum.inr a)) * (sgnv s (Sum.inl b') * sgnv s (Sum.inr a')) =
      Mu b b' (sgnv s) * Mv a a' (sgnv s) := by
  unfold Mu Mv
  have hu := sgnv_sq s (Sum.inl b); have hv := sgnv_sq s (Sum.inr a)
  split_ifs with h1 h2 h2
  · subst h1 h2
    calc _ = (sgnv s (Sum.inl b) * sgnv s (Sum.inl b)) *
          (sgnv s (Sum.inr a) * sgnv s (Sum.inr a)) := by ring
      _ = _ := by rw [hu, hv]
  · subst h1
    calc _ = (sgnv s (Sum.inl b) * sgnv s (Sum.inl b)) *
          (sgnv s (Sum.inr a) * sgnv s (Sum.inr a')) := by ring
      _ = _ := by rw [hu]
  · subst h2
    calc _ = (sgnv s (Sum.inl b) * sgnv s (Sum.inl b')) *
          (sgnv s (Sum.inr a) * sgnv s (Sum.inr a)) := by ring
      _ = _ := by rw [hv]
  · ring

lemma round_sum {J : Type*} (u : Finset J) (φ : J → (Var m → Bool) → ℝ) (w : Var m → ℝ) :
    ∑ s : Var m → Bool, wt w s * ∑ j ∈ u, φ j s =
      ∑ j ∈ u, ∑ s : Var m → Bool, wt w s * φ j s := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

lemma round_smul (a : ℝ) (φ : (Var m → Bool) → ℝ) (w : Var m → ℝ) :
    ∑ s : Var m → Bool, wt w s * (a * φ s) = a * ∑ s : Var m → Bool, wt w s * φ s := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring

lemma forr_eq (w : Var m → ℝ) : forr m w =
    (2 ^ m : ℝ)⁻¹ * ∑ a, ∑ b, had m a b * ∏ i ∈ {Sum.inl b, Sum.inr a}, w i := by
  unfold forr
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_pair (by simp)]; ring

lemma round_forr (w : Var m → ℝ) :
    ∑ s : Var m → Bool, wt w s * forr m (sgnv s) = forr m w := by
  simp_rw [forr_eq]
  simp_rw [round_smul, round_sum, round_smul, round_prod]

/-- Expected square of `Forr` under rounding. -/
def Rq (w : Var m → ℝ) : ℝ :=
  ((2 ^ m : ℝ)⁻¹) ^ 2 * ∑ a, ∑ a', ∑ b, ∑ b', had m a b * had m a' b' * (Mu b b' w * Mv a a' w)

lemma forr_sq (v : Var m → ℝ) : forr m v ^ 2 = ((2 ^ m : ℝ)⁻¹) ^ 2 *
    ∑ a, ∑ a', ∑ b, ∑ b', had m a b * had m a' b' *
      ((v (Sum.inl b) * v (Sum.inr a)) * (v (Sum.inl b') * v (Sum.inr a'))) := by
  unfold forr
  rw [mul_pow]
  congr 1
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

lemma round_forr_sq (w : Var m → ℝ) :
    ∑ s : Var m → Bool, wt w s * forr m (sgnv s) ^ 2 = Rq w := by
  simp_rw [forr_sq, sign_pair, ← prod_TT]
  simp_rw [round_smul, round_sum, round_smul, round_prod, prod_TT]
  rfl

end Forr


section VarBound
variable {m : ℕ}

lemma sum4_ite_a (g : Cube' m → Cube' m → Cube' m → ℝ) :
    ∑ a : Cube' m, ∑ a' : Cube' m, ∑ b : Cube' m, ∑ b' : Cube' m,
      (if a = a' then g a b b' else 0) = ∑ a, ∑ b, ∑ b', g a b b' := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun a' _ => (show ∑ b : Cube' m, ∑ b' : Cube' m,
      (if a = a' then g a b b' else 0) = if a = a' then ∑ b, ∑ b', g a b b' else 0 by
    split_ifs <;> simp)]
  simp

lemma rq_sub_forr_sq (w : Var m → ℝ) :
    Rq w - forr m w ^ 2 = ((2 ^ m : ℝ)⁻¹) ^ 2 *
      ((∑ b, (1 - w (Sum.inl b) ^ 2) * (∑ a, had m a b * w (Sum.inr a)) ^ 2) +
       (∑ a, (1 - w (Sum.inr a) ^ 2) * (∑ b, had m a b * w (Sum.inl b)) ^ 2) +
       (∑ a, ∑ b, had m a b * had m a b * (1 - w (Sum.inl b) ^ 2) * (1 - w (Sum.inr a) ^ 2))) := by
  have key : ∀ a a' b b', had m a b * had m a' b' * (Mu b b' w * Mv a a' w) -
      had m a b * had m a' b' * (w (Sum.inl b) * w (Sum.inr a) * (w (Sum.inl b') * w (Sum.inr a'))) =
      (if b = b' then had m a b * had m a' b * (1 - w (Sum.inl b) ^ 2) * (w (Sum.inr a) * w (Sum.inr a')) else 0) +
      (if a = a' then had m a b * had m a b' * (w (Sum.inl b) * w (Sum.inl b')) * (1 - w (Sum.inr a) ^ 2) else 0) +
      (if a = a' then (if b = b' then had m a b * had m a b * (1 - w (Sum.inl b) ^ 2) * (1 - w (Sum.inr a) ^ 2)
        else 0) else 0) := by
    intro a a' b b'
    unfold Mu Mv
    by_cases hb : b = b' <;> by_cases ha : a = a'
    · subst hb ha; simp only [if_true]; ring
    · subst hb; simp only [if_true, ha, if_false]; ring
    · subst ha; simp only [if_true, hb, if_false]; ring
    · simp only [ha, hb, if_false]; ring
  unfold Rq
  rw [forr_sq, ← mul_sub]
  congr 1
  simp_rw [← Finset.sum_sub_distrib, key, Finset.sum_add_distrib]
  congr 1
  congr 1
  · -- first term
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : (∑ a, had m a b * w (Sum.inr a)) ^ 2 = ∑ a, ∑ a',
        (had m a b * w (Sum.inr a)) * (had m a' b * w (Sum.inr a')) := by
      rw [sq, Finset.sum_mul_sum]
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    ring
  · rw [sum4_ite_a (fun a b b' => had m a b * had m a b' * (w (Sum.inl b) * w (Sum.inl b')) * (1 - w (Sum.inr a) ^ 2))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (∑ b, had m a b * w (Sum.inl b)) ^ 2 = ∑ b, ∑ b',
        (had m a b * w (Sum.inl b)) * (had m a b' * w (Sum.inl b')) := by
      rw [sq, Finset.sum_mul_sum]
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    ring
  · rw [sum4_ite_a (fun a b b' => if b = b' then had m a b * had m a b * (1 - w (Sum.inl b) ^ 2) *
      (1 - w (Sum.inr a) ^ 2) else 0)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma var_bound {w : Var m → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    Rq w - forr m w ^ 2 ≤ 3 * (2 ^ m : ℝ)⁻¹ := by
  have hD : ∀ i, 0 ≤ 1 - w i ^ 2 ∧ 1 - w i ^ 2 ≤ 1 := by
    intro i
    have := abs_le.mp (hw i)
    constructor <;> nlinarith
  have hsq : ∀ i, w i ^ 2 ≤ 1 := fun i => by nlinarith [abs_le.mp (hw i)]
  have hN : (0 : ℝ) < 2 ^ m := by positivity
  have hcard : ((Finset.univ : Finset (Cube' m)).card : ℝ) = 2 ^ m := by
    rw [card_cube]; push_cast; ring
  rw [rq_sub_forr_sq]
  have S1 : ∑ b, (1 - w (Sum.inl b) ^ 2) * (∑ a, had m a b * w (Sum.inr a)) ^ 2 ≤ 2 ^ m := by
    calc _ ≤ ∑ b : Cube' m, (∑ a, had m a b * w (Sum.inr a)) ^ 2 :=
          Finset.sum_le_sum fun b _ => mul_le_of_le_one_left (sq_nonneg _) (hD _).2
      _ = ∑ a : Cube' m, w (Sum.inr a) ^ 2 := had_norm' _
      _ ≤ ∑ a : Cube' m, (1 : ℝ) := Finset.sum_le_sum fun a _ => hsq _
      _ = 2 ^ m := by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
  have S2 : ∑ a, (1 - w (Sum.inr a) ^ 2) * (∑ b, had m a b * w (Sum.inl b)) ^ 2 ≤ 2 ^ m := by
    calc _ ≤ ∑ a : Cube' m, (∑ b, had m a b * w (Sum.inl b)) ^ 2 :=
          Finset.sum_le_sum fun b _ => mul_le_of_le_one_left (sq_nonneg _) (hD _).2
      _ = ∑ b : Cube' m, w (Sum.inl b) ^ 2 := had_norm _
      _ ≤ ∑ b : Cube' m, (1 : ℝ) := Finset.sum_le_sum fun a _ => hsq _
      _ = 2 ^ m := by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
  have S3 : ∑ a, ∑ b, had m a b * had m a b * (1 - w (Sum.inl b) ^ 2) *
      (1 - w (Sum.inr a) ^ 2) ≤ 2 ^ m := by
    calc _ ≤ ∑ a : Cube' m, ∑ b : Cube' m, (2 ^ m : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [had_mul_self]
          have h1 := hD (Sum.inl b); have h2 := hD (Sum.inr a)
          have : (0:ℝ) ≤ (2 ^ m)⁻¹ := by positivity
          calc (2 ^ m : ℝ)⁻¹ * (1 - w (Sum.inl b) ^ 2) * (1 - w (Sum.inr a) ^ 2)
              ≤ (2 ^ m)⁻¹ * 1 * 1 := by gcongr <;> linarith
            _ = _ := by ring
      _ = 2 ^ m := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp
  have : (0 : ℝ) ≤ ((2 ^ m : ℝ)⁻¹) ^ 2 := by positivity
  calc ((2 ^ m : ℝ)⁻¹) ^ 2 * (_ + _ + _) ≤ ((2 ^ m : ℝ)⁻¹) ^ 2 * (2 ^ m + 2 ^ m + 2 ^ m) := by
        gcongr
    _ = 3 * (2 ^ m : ℝ)⁻¹ := by field_simp; ring

end VarBound

/-! ## 3. Gaussian toolkit -/

section Gaussian
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The standard Gaussian product measure on `ι → ℝ`. -/
abbrev μG (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

lemma resample_mp (k : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 k p.2)
      ((μG ι).prod (gaussianReal 0 1)) (μG ι) := by
  refine ⟨measurable_update', ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hset : (fun p : (ι → ℝ) × ℝ => Function.update p.1 k p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s k Set.univ)) ×ˢ s k := by
    ext ⟨ω, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h k⟩
      by_cases hi : i = k
      · subst hi; simp
      · have := h i; rw [Function.update_of_ne hi] at this
        rw [Function.update_of_ne hi]; exact this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = k
      · subst hi; simpa using h2
      · have := h1 i; rw [Function.update_of_ne hi] at this
        rw [Function.update_of_ne hi]; exact this
  rw [hset, Measure.prod_prod, Measure.pi_pi]
  have hfun : (fun i => gaussianReal 0 1 (Function.update s k Set.univ i)) =
      Function.update (fun i => gaussianReal 0 1 (s i)) k (gaussianReal 0 1 Set.univ) := by
    funext i; by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ k), measure_univ, one_mul,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]

lemma integral_resample (k : ι) {G : (ι → ℝ) → ℝ} (hG : Integrable G (μG ι)) :
    ∫ ω, G ω ∂μG ι = ∫ ω, ∫ x, G (Function.update ω k x) ∂gaussianReal 0 1 ∂μG ι := by
  have hmp := resample_mp (ι := ι) k
  have hint : Integrable (fun p : (ι → ℝ) × ℝ => G (Function.update p.1 k p.2))
      ((μG ι).prod (gaussianReal 0 1)) := hmp.integrable_comp_of_integrable hG
  rw [← integral_prod _ hint]
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hG.1)]

lemma integrable_id_gauss : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by
  exact (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl

lemma integrable_coord (k : ι) : Integrable (fun ω : ι → ℝ => ω k) (μG ι) :=
  (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) k).integrable_comp_of_integrable
    integrable_id_gauss

lemma integrable_of_bdd {G : (ι → ℝ) → ℝ} (hm : Measurable G) {C : ℝ} (hC : ∀ ω, |G ω| ≤ C) :
    Integrable G (μG ι) :=
  Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hC ω)

lemma integrable_coord_mul {G : (ι → ℝ) → ℝ} (k : ι) (hm : Measurable G) {C : ℝ}
    (hC : ∀ ω, |G ω| ≤ C) : Integrable (fun ω => ω k * G ω) (μG ι) := by
  have := (integrable_coord (ι := ι) k).bdd_mul (c := C) hm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
  simpa [mul_comm] using this

/-- The standard Gaussian density and its derivative. -/
lemma hasDerivAt_pdf (x : ℝ) : HasDerivAt (gaussianPDFReal 0 1)
    (-x * gaussianPDFReal 0 1 x) x := by
  have h : gaussianPDFReal 0 1 = fun x => (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    rw [gaussianPDFReal_def]; funext x; simp
  rw [h]
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_id x).pow 2).neg.div_const 2
    convert this using 1
    · funext y; simp
    · simp; ring
  have := (h1.exp).const_mul (√(2 * π))⁻¹
  convert this using 1; ring

lemma integrable_gauss_iff {f : ℝ → ℝ} :
    Integrable f (gaussianReal 0 1) ↔ Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF, smul_eq_mul]

/-- One-dimensional Stein identity `E[X φ(X)] = E[φ'(X)]`. -/
lemma stein1 {φ φ' : ℝ → ℝ} (hd : ∀ x, HasDerivAt φ (φ' x) x)
    (h1 : Integrable (fun x => x * φ x) (gaussianReal 0 1))
    (h2 : Integrable φ' (gaussianReal 0 1)) (h3 : Integrable φ (gaussianReal 0 1)) :
    ∫ x, x * φ x ∂gaussianReal 0 1 = ∫ x, φ' x ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := φ) (u' := φ')
    (v := gaussianPDFReal 0 1) (v' := fun x => -x * gaussianPDFReal 0 1 x)
    (fun x _ => hd x) (fun x _ => hasDerivAt_pdf x)
    (by
      have := (integrable_gauss_iff.mp h1).neg
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply, Pi.neg_apply]; ring)
    (by
      have := integrable_gauss_iff.mp h2
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring)
    (by
      have := integrable_gauss_iff.mp h3
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring)
  have e1 : ∫ x, gaussianPDFReal 0 1 x * (x * φ x) =
      -∫ x, φ x * (-x * gaussianPDFReal 0 1 x) := by
    rw [← integral_neg]; congr 1; funext x; ring
  rw [e1, hibp, neg_neg]
  congr 1; funext x; ring

/-- Stein identity in one coordinate of the product Gaussian measure. -/
lemma stein_coord (k : ι) {Φ Φ' : (ι → ℝ) → ℝ}
    (hd : ∀ ω x, HasDerivAt (fun y => Φ (Function.update ω k y)) (Φ' (Function.update ω k x)) x)
    (hΦm : Measurable Φ) (hΦ'm : Measurable Φ') {C : ℝ} (hΦ : ∀ ω, |Φ ω| ≤ C)
    (hΦ' : ∀ ω, |Φ' ω| ≤ C) :
    ∫ ω, ω k * Φ ω ∂μG ι = ∫ ω, Φ' ω ∂μG ι := by
  rw [integral_resample k (integrable_coord_mul k hΦm hΦ),
    integral_resample k (integrable_of_bdd hΦ'm hΦ')]
  congr 1; funext ω
  simp only [Function.update_self]
  have hm1 : Measurable fun y => Φ (Function.update ω k y) := hΦm.comp (measurable_update ω)
  have hm2 : Measurable fun y => Φ' (Function.update ω k y) := hΦ'm.comp (measurable_update ω)
  have hb1 : Integrable (fun y => Φ (Function.update ω k y)) (gaussianReal 0 1) :=
    Integrable.of_bound hm1.aestronglyMeasurable C
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hΦ _)
  have hb2 : Integrable (fun y => Φ' (Function.update ω k y)) (gaussianReal 0 1) :=
    Integrable.of_bound hm2.aestronglyMeasurable C
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hΦ' _)
  have hb3 : Integrable (fun y => y * Φ (Function.update ω k y)) (gaussianReal 0 1) := by
    have := integrable_id_gauss.bdd_mul (c := C) hm1.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hΦ _)
    simpa [mul_comm] using this
  exact stein1 (hd ω) hb3 hb2 hb1

/-- Reflection invariance in one coordinate. -/
lemma integral_reflect (k : ι) {G : (ι → ℝ) → ℝ} (hm : Measurable G) {C : ℝ}
    (hC : ∀ ω, |G ω| ≤ C) :
    ∫ ω, G (Function.update ω k (-ω k)) ∂μG ι = ∫ ω, G ω ∂μG ι := by
  have hm' : Measurable fun ω : ι → ℝ => G (Function.update ω k (-ω k)) :=
    hm.comp (measurable_update' (a := k) |>.comp (measurable_id.prodMk (measurable_pi_apply k).neg))
  rw [integral_resample k (integrable_of_bdd hm' fun ω => hC _),
    integral_resample k (integrable_of_bdd hm hC)]
  congr 1; funext ω
  simp only [Function.update_self, Function.update_idem]
  have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  conv_rhs => rw [← hneg]
  rw [integral_map measurable_neg.aemeasurable]
  rw [hneg]
  exact (hm.comp (measurable_update ω)).aestronglyMeasurable

lemma integral_odd_eq_zero (k : ι) {G : (ι → ℝ) → ℝ} (hm : Measurable G) {C : ℝ}
    (hC : ∀ ω, |G ω| ≤ C) (hodd : ∀ ω, G (Function.update ω k (-ω k)) = -G ω) :
    ∫ ω, G ω ∂μG ι = 0 := by
  have := integral_reflect k hm hC
  simp_rw [hodd, integral_neg] at this
  linarith

/-- Gaussian tail bound for a linear form. -/
lemma tail_linear (v : ι → ℝ) {t : ℝ} (ht : 0 < t) (hv : ∑ k, v k ^ 2 ≤ t) :
    (μG ι).real {ω | 1 / 2 < |∑ k, v k * ω k|} ≤ 2 * Real.exp (-1 / (8 * t)) := by
  have one : ∀ v : ι → ℝ, ∑ k, v k ^ 2 ≤ t →
      (μG ι).real {ω | 1 / 2 ≤ ∑ k, v k * ω k} ≤ Real.exp (-1 / (8 * t)) := by
    intro v hv
    set lam : ℝ := 1 / (2 * t)
    have hlam : 0 ≤ lam := by positivity
    have hexp : ∀ ω : ι → ℝ, Real.exp (lam * ∑ k, v k * ω k) =
        ∏ k, Real.exp (lam * v k * ω k) := by
      intro ω; rw [Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun k _ => by ring_nf
    have hint : Integrable (fun ω : ι → ℝ => Real.exp (lam * ∑ k, v k * ω k)) (μG ι) := by
      simp_rw [hexp]
      exact Integrable.fintype_prod (f := fun k x => Real.exp (lam * v k * x))
        fun k => integrable_exp_mul_gaussianReal _
    have h1 := measure_ge_le_exp_mul_mgf (X := fun ω : ι → ℝ => ∑ k, v k * ω k)
      (μ := μG ι) (1 / 2) hlam hint
    have hmgf : mgf (fun ω : ι → ℝ => ∑ k, v k * ω k) (μG ι) lam =
        Real.exp (lam ^ 2 * (∑ k, v k ^ 2) / 2) := by
      unfold mgf
      simp_rw [hexp]
      rw [integral_fintype_prod_eq_prod (f := fun k x => Real.exp (lam * v k * x))]
      have : ∀ k, ∫ x, Real.exp (lam * v k * x) ∂gaussianReal 0 1 =
          Real.exp ((lam * v k) ^ 2 / 2) := by
        intro k
        have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (lam * v k)
        simpa [mgf] using this
      simp_rw [this, ← Real.exp_sum]
      congr 1; rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hmgf, ← Real.exp_add] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have : lam ^ 2 * (∑ k, v k ^ 2) / 2 ≤ lam ^ 2 * t / 2 := by
      have := mul_le_mul_of_nonneg_left hv (sq_nonneg lam); linarith
    have e : -lam * (1 / 2) + lam ^ 2 * t / 2 = -1 / (8 * t) := by
      simp only [lam]; field_simp; ring
    linarith
  have hsub : {ω : ι → ℝ | 1 / 2 < |∑ k, v k * ω k|} ⊆
      {ω | 1 / 2 ≤ ∑ k, v k * ω k} ∪ {ω | 1 / 2 ≤ ∑ k, (-v k) * ω k} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    simp only [Set.mem_union, Set.mem_setOf_eq, neg_mul, Finset.sum_neg_distrib]
    rcases lt_abs.mp hω with h | h
    · left; linarith
    · right; linarith
  calc (μG ι).real {ω | 1 / 2 < |∑ k, v k * ω k|}
      ≤ (μG ι).real ({ω | 1 / 2 ≤ ∑ k, v k * ω k} ∪ {ω | 1 / 2 ≤ ∑ k, (-v k) * ω k}) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-1 / (8 * t)) + Real.exp (-1 / (8 * t)) :=
        add_le_add (one v hv) (one (fun k => -v k) (by simpa using hv))
    _ = _ := by ring

end Gaussian



/-! ## 4. The interpolation formula (differentiation and Stein) -/

section Interp
variable {m : ℕ}

/-- Linear forms `ℓ_i(ω) = Σ_k M_{ik} ω_k`. -/
def ell (M : Var m → Var m → ℝ) (ω : Var m → ℝ) (i : Var m) : ℝ := ∑ k, M i k * ω k

/-- The cut-off point `w_i = σ(ℓ_i(ω))`. -/
def Wv (M : Var m → Var m → ℝ) (ω : Var m → ℝ) : Var m → ℝ := fun i => cut (ell M ω i)

lemma abs_Wv_le (M : Var m → Var m → ℝ) (ω : Var m → ℝ) (i : Var m) : |Wv M ω i| ≤ 1 :=
  abs_cut_le _

lemma continuous_ell (M : Var m → Var m → ℝ) (i : Var m) :
    Continuous fun ω : Var m → ℝ => ell M ω i := by
  unfold ell; fun_prop

lemma continuous_Wv (M : Var m → Var m → ℝ) (i : Var m) :
    Continuous fun ω : Var m → ℝ => Wv M ω i :=
  continuous_cut.comp (continuous_ell M i)

lemma continuous_polySum (T : Finset (Var m) → Finset (Var m)) (e : Finset (Var m) → ℝ)
    (P : Finset (Var m) → Prop) [DecidablePred P]
    {f : (Var m → ℝ) → Var m → ℝ} (hf : ∀ i, Continuous fun ω => f ω i) :
    Continuous fun ω => ∑ S : Finset (Var m), if P S then e S * ∏ k ∈ T S, f ω k else 0 := by
  refine continuous_finsetSum _ fun S _ => ?_
  split_ifs
  · exact continuous_const.mul (continuous_finsetProd _ fun k _ => hf k)
  · exact continuous_const

lemma continuous_mlExt_comp (c : Finset (Var m) → ℝ) {f : (Var m → ℝ) → Var m → ℝ}
    (hf : ∀ i, Continuous fun ω => f ω i) : Continuous fun ω => mlExt c (f ω) := by
  have := continuous_polySum id c (fun _ => True) hf
  simpa [mlExt] using this

lemma continuous_d1_comp (c : Finset (Var m) → ℝ) (j : Var m) {f : (Var m → ℝ) → Var m → ℝ}
    (hf : ∀ i, Continuous fun ω => f ω i) : Continuous fun ω => d1 c j (f ω) :=
  continuous_polySum (fun S => S.erase j) c (fun S => j ∈ S) hf

lemma continuous_d2'_comp (c : Finset (Var m) → ℝ) (j i : Var m)
    {f : (Var m → ℝ) → Var m → ℝ}
    (hf : ∀ i, Continuous fun ω => f ω i) : Continuous fun ω => d2' c j i (f ω) := by
  have := continuous_polySum (fun S => (S.erase j).erase i) (fun S => if j ∈ S then c S else 0)
    (fun S => i ∈ S.erase j) hf
  simpa [d2'] using this

lemma ell_update (M : Var m → Var m → ℝ) (ω : Var m → ℝ) (k : Var m) (y : ℝ) (i : Var m) :
    ell M (Function.update ω k y) i = ell M ω i + M i k * (y - ω k) := by
  unfold ell
  have : Function.update ω k y = ω + Pi.single k (y - ω k) := by
    funext k'; by_cases h : k' = k
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  rw [this]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma hasDerivAt_ell_update (M : Var m → Var m → ℝ) (ω : Var m → ℝ) (k : Var m) (x : ℝ)
    (i : Var m) : HasDerivAt (fun y => ell M (Function.update ω k y) i) (M i k) x := by
  simp_rw [ell_update]
  have := (((hasDerivAt_id x).sub_const (ω k)).const_mul (M i k)).const_add (ell M ω i)
  simpa using this

def Phi (c : Finset (Var m) → ℝ) (M : Var m → Var m → ℝ) (j : Var m) (ω : Var m → ℝ) : ℝ :=
  d1 c j (Wv M ω) * cut' (ell M ω j)

def Phi' (c : Finset (Var m) → ℝ) (M : Var m → Var m → ℝ) (j k : Var m) (ω : Var m → ℝ) : ℝ :=
  (∑ i, d2' c j i (Wv M ω) * (cut' (ell M ω i) * M i k)) * cut' (ell M ω j) +
    d1 c j (Wv M ω) * (cut'' (ell M ω j) * M j k)

lemma hasDerivAt_Phi (c : Finset (Var m) → ℝ) (M : Var m → Var m → ℝ) (j k : Var m)
    (ω : Var m → ℝ) (x : ℝ) :
    HasDerivAt (fun y => Phi c M j (Function.update ω k y))
      (Phi' c M j k (Function.update ω k x)) x := by
  have hW : ∀ i, HasDerivAt (fun y => Wv M (Function.update ω k y) i)
      (cut' (ell M (Function.update ω k x) i) * M i k) x :=
    fun i => (hasDerivAt_cut _).comp x (hasDerivAt_ell_update M ω k x i)
  have h1 := hasDerivAt_d1 c j hW
  have h2 : HasDerivAt (fun y => cut' (ell M (Function.update ω k y) j))
      (cut'' (ell M (Function.update ω k x) j) * M j k) x :=
    (hasDerivAt_cut' _).comp x (hasDerivAt_ell_update M ω k x j)
  exact h1.mul h2

lemma measurable_Phi (c : Finset (Var m) → ℝ) (M : Var m → Var m → ℝ) (j : Var m) :
    Measurable (Phi c M j) :=
  ((continuous_d1_comp c j (continuous_Wv M)).mul
    (continuous_cut'.comp (continuous_ell M j))).measurable

lemma measurable_Phi' (c : Finset (Var m) → ℝ) (M : Var m → Var m → ℝ) (j k : Var m) :
    Measurable (Phi' c M j k) := by
  unfold Phi'
  refine Measurable.add ?_ ?_
  · refine Measurable.mul ?_ (continuous_cut'.comp (continuous_ell M j)).measurable
    refine Finset.measurable_sum _ fun i _ => ?_
    exact ((continuous_d2'_comp c j i (continuous_Wv M)).mul
      ((continuous_cut'.comp (continuous_ell M i)).mul continuous_const)).measurable
  · refine Measurable.mul (continuous_d1_comp c j (continuous_Wv M)).measurable ?_
    exact (measurable_cut''.comp (continuous_ell M j).measurable).mul measurable_const

/-- `Σ_i Σ_k |M_{ik}|`, a crude bound for the entries. -/
def BM (M : Var m → Var m → ℝ) : ℝ := ∑ i, ∑ k, |M i k|

lemma abs_le_BM (M : Var m → Var m → ℝ) (i k : Var m) : |M i k| ≤ BM M := by
  unfold BM
  calc |M i k| ≤ ∑ k', |M i k'| :=
        Finset.single_le_sum (f := fun k' => |M i k'|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
    _ ≤ ∑ i', ∑ k', |M i' k'| :=
        Finset.single_le_sum (f := fun i' => ∑ k', |M i' k'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma BM_nonneg (M : Var m → Var m → ℝ) : 0 ≤ BM M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_Phi_le (c : Finset (Var m) → ℝ) (M : Var m → Var m → ℝ) (j : Var m)
    (ω : Var m → ℝ) : |Phi c M j ω| ≤ Cc c + 3 * Cc c * BM M * Fintype.card (Var m) := by
  unfold Phi
  rw [abs_mul]
  have h1 := abs_d1_le c j (abs_Wv_le M ω)
  have h2 := abs_cut'_le (ell M ω j)
  have : 0 ≤ 3 * Cc c * BM M * Fintype.card (Var m) := by
    have := Cc_nonneg c; have := BM_nonneg M; positivity
  nlinarith [abs_nonneg (d1 c j (Wv M ω)), abs_nonneg (cut' (ell M ω j))]

lemma abs_Phi'_le (c : Finset (Var m) → ℝ) (M : Var m → Var m → ℝ) (j k : Var m)
    (ω : Var m → ℝ) : |Phi' c M j k ω| ≤ Cc c + 3 * Cc c * BM M * Fintype.card (Var m) := by
  unfold Phi'
  have hC := Cc_nonneg c; have hB := BM_nonneg M
  have hcard : (1 : ℝ) ≤ Fintype.card (Var m) := by
    have : 0 < Fintype.card (Var m) := Fintype.card_pos
    exact_mod_cast this
  have hs : |∑ i, d2' c j i (Wv M ω) * (cut' (ell M ω i) * M i k)| ≤
      Cc c * BM M * Fintype.card (Var m) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |d2' c j i (Wv M ω) * (cut' (ell M ω i) * M i k)|
        ≤ ∑ _i : Var m, Cc c * BM M := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul]
          have hd := abs_d2'_le c j i (abs_Wv_le M ω)
          have := abs_cut'_le (ell M ω i)
          have := abs_le_BM M i k
          have hcm : |cut' (ell M ω i)| * |M i k| ≤ BM M := by
            nlinarith [abs_nonneg (cut' (ell M ω i)), abs_nonneg (M i k)]
          exact mul_le_mul hd hcm (by positivity) hC
      _ = Cc c * BM M * Fintype.card (Var m) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h1 : |(∑ i, d2' c j i (Wv M ω) * (cut' (ell M ω i) * M i k)) * cut' (ell M ω j)| ≤
      Cc c * BM M * Fintype.card (Var m) := by
    rw [abs_mul]
    have := abs_cut'_le (ell M ω j)
    calc _ ≤ (Cc c * BM M * Fintype.card (Var m)) * 1 :=
          mul_le_mul hs this (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h2 : |d1 c j (Wv M ω) * (cut'' (ell M ω j) * M j k)| ≤ 2 * Cc c * BM M := by
    rw [abs_mul, abs_mul]
    have hd := abs_d1_le c j (abs_Wv_le M ω)
    have := abs_cut''_le (ell M ω j)
    have := abs_le_BM M j k
    have hcm : |cut'' (ell M ω j)| * |M j k| ≤ 2 * BM M := by
      nlinarith [abs_nonneg (cut'' (ell M ω j)), abs_nonneg (M j k)]
    calc _ ≤ Cc c * (2 * BM M) := mul_le_mul hd hcm (by positivity) hC
      _ = _ := by ring
  have h3 : 2 * Cc c * BM M ≤ 2 * Cc c * BM M * Fintype.card (Var m) := by
    have : 0 ≤ 2 * Cc c * BM M := by positivity
    nlinarith
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ Cc c * BM M * Fintype.card (Var m) + 2 * Cc c * BM M := add_le_add h1 h2
    _ ≤ _ := by nlinarith

/-- Stein's identity turns the `θ`-derivative into second derivatives. -/
lemma stein_transform (c : Finset (Var m) → ℝ) (M M1 : Var m → Var m → ℝ) :
    ∫ ω, ∑ j, d1 c j (Wv M ω) * (cut' (ell M ω j) * ∑ k, M1 j k * ω k) ∂μG (Var m) =
      ∫ ω, (∑ j, ∑ i, (∑ k, M1 j k * M i k) *
          (d2' c j i (Wv M ω) * cut' (ell M ω i) * cut' (ell M ω j)) +
        ∑ j, (∑ k, M1 j k * M j k) * (d1 c j (Wv M ω) * cut'' (ell M ω j))) ∂μG (Var m) := by
  have e1 : ∀ ω : Var m → ℝ, ∑ j, d1 c j (Wv M ω) * (cut' (ell M ω j) * ∑ k, M1 j k * ω k) =
      ∑ j, ∑ k, M1 j k * (ω k * Phi c M j ω) := by
    intro ω
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold Phi; ring
  have e2 : ∀ ω : Var m → ℝ, ∑ j, ∑ k, M1 j k * Phi' c M j k ω =
      ∑ j, ∑ i, (∑ k, M1 j k * M i k) *
          (d2' c j i (Wv M ω) * cut' (ell M ω i) * cut' (ell M ω j)) +
        ∑ j, (∑ k, M1 j k * M j k) * (d1 c j (Wv M ω) * cut'' (ell M ω j)) := by
    intro ω
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Phi'
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  rw [integral_congr_ae (Eventually.of_forall e1)]
  rw [← integral_congr_ae (Eventually.of_forall e2)]
  have hi1 : ∀ j k, Integrable (fun ω => M1 j k * (ω k * Phi c M j ω)) (μG (Var m)) :=
    fun j k => (integrable_coord_mul k (measurable_Phi c M j) (abs_Phi_le c M j)).const_mul _
  have hi2 : ∀ j k, Integrable (fun ω => M1 j k * Phi' c M j k ω) (μG (Var m)) :=
    fun j k => (integrable_of_bdd (measurable_Phi' c M j k) (abs_Phi'_le c M j k)).const_mul _
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi1 j k,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi2 j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hi1 j k, integral_finsetSum _ fun k _ => hi2 j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_const_mul]
  congr 1
  exact stein_coord k (hasDerivAt_Phi c M j k) (measurable_Phi c M j) (measurable_Phi' c M j k)
    (abs_Phi_le c M j) (abs_Phi'_le c M j k)

/-- Differentiation under the integral sign in `θ`. -/
lemma hasDerivAt_FF (c : Finset (Var m) → ℝ) {M M' : ℝ → Var m → Var m → ℝ}
    (hM : ∀ θ i k, HasDerivAt (fun θ => M θ i k) (M' θ i k) θ) {B : ℝ}
    (hB : ∀ θ i k, |M' θ i k| ≤ B) (θ₀ : ℝ) :
    HasDerivAt (fun θ => ∫ ω, mlExt c (Wv (M θ) ω) ∂μG (Var m))
      (∫ ω, ∑ j, d1 c j (Wv (M θ₀) ω) * (cut' (ell (M θ₀) ω j) * ∑ k, M' θ₀ j k * ω k)
        ∂μG (Var m)) θ₀ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB θ₀ (Sum.inl (fun _ => false))
    (Sum.inl (fun _ => false)))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μG (Var m))
    (s := Set.univ) (x₀ := θ₀)
    (F := fun θ ω => mlExt c (Wv (M θ) ω))
    (F' := fun θ ω => ∑ j, d1 c j (Wv (M θ) ω) * (cut' (ell (M θ) ω j) * ∑ k, M' θ j k * ω k))
    (bound := fun ω => Fintype.card (Var m) * (Cc c * (B * ∑ k, |ω k|)))
    Filter.univ_mem
    (Eventually.of_forall fun θ =>
      (continuous_mlExt_comp c (continuous_Wv (M θ))).aestronglyMeasurable)
    (integrable_of_bdd (continuous_mlExt_comp c (continuous_Wv (M θ₀))).measurable
      fun ω => abs_mlExt_le c (abs_Wv_le _ ω))
    (by
      refine Continuous.aestronglyMeasurable ?_
      refine continuous_finsetSum _ fun j _ => ?_
      refine (continuous_d1_comp c j (continuous_Wv _)).mul
        ((continuous_cut'.comp (continuous_ell _ j)).mul ?_)
      exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))
    (Eventually.of_forall fun ω θ _ => by
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |d1 c j (Wv (M θ) ω) * (cut' (ell (M θ) ω j) * ∑ k, M' θ j k * ω k)|
          ≤ ∑ _j : Var m, Cc c * (B * ∑ k, |ω k|) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have h1 := abs_d1_le c j (abs_Wv_le (M θ) ω)
            have h2 := abs_cut'_le (ell (M θ) ω j)
            have h3 : |∑ k, M' θ j k * ω k| ≤ B * ∑ k, |ω k| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hB θ j k) (abs_nonneg _)
            have h4 : 0 ≤ B * ∑ k, |ω k| :=
              mul_nonneg hB0 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            calc _ ≤ Cc c * (1 * (B * ∑ k, |ω k|)) :=
                  mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one) (by positivity)
                    (Cc_nonneg c)
              _ = _ := by ring
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    (by
      refine Integrable.const_mul (Integrable.const_mul (Integrable.const_mul ?_ _) _) _
      exact integrable_finsetSum _ fun k _ => (integrable_coord k).abs)
    (Eventually.of_forall fun ω θ _ => by
      have hell : ∀ i, HasDerivAt (fun θ => ell (M θ) ω i) (∑ k, M' θ i k * ω k) θ :=
        fun i => HasDerivAt.fun_sum fun k _ => (hM θ i k).mul_const (ω k)
      have hW : ∀ i, HasDerivAt (fun θ => Wv (M θ) ω i)
          (cut' (ell (M θ) ω i) * ∑ k, M' θ i k * ω k) θ :=
        fun i => (hasDerivAt_cut _).comp θ (hell i)
      exact hasDerivAt_mlExt c hW)
  exact key.2

end Interp


/-! ## 5. The specific interpolation path -/

section Path
variable {m : ℕ}

/-- `X = √t Hᵀ(sin θ P + cos θ Q)` on the `u` block, `Y = √t P` on the `v` block, where
`P = ω ∘ inr`, `Q = ω ∘ inl`. -/
def Mth (m : ℕ) (t θ : ℝ) : Var m → Var m → ℝ
  | Sum.inl b, Sum.inl a => √t * Real.cos θ * had m a b
  | Sum.inl b, Sum.inr a => √t * Real.sin θ * had m a b
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr a, Sum.inr a' => if a = a' then √t else 0

def Mth' (m : ℕ) (t θ : ℝ) : Var m → Var m → ℝ
  | Sum.inl b, Sum.inl a => -(√t * Real.sin θ * had m a b)
  | Sum.inl b, Sum.inr a => √t * Real.cos θ * had m a b
  | Sum.inr _, _ => 0

/-- The cross covariance derivative `C = M' Mᵀ`. -/
def Cs (m : ℕ) (t θ : ℝ) : Var m → Var m → ℝ
  | Sum.inl b, Sum.inr a => t * Real.cos θ * had m a b
  | _, _ => 0

lemma hasDerivAt_Mth (t θ : ℝ) (i k : Var m) :
    HasDerivAt (fun θ => Mth m t θ i k) (Mth' m t θ i k) θ := by
  rcases i with b | a <;> rcases k with a' | a'
  · simp only [Mth, Mth']
    have := ((Real.hasDerivAt_cos θ).const_mul √t).mul_const (had m a' b)
    convert this using 1; ring
  · simp only [Mth, Mth']
    have := ((Real.hasDerivAt_sin θ).const_mul √t).mul_const (had m a' b)
    convert this using 1
  · simp only [Mth, Mth']; exact hasDerivAt_const _ _
  · simp only [Mth, Mth']; exact hasDerivAt_const _ _

lemma abs_had_le_one (a b : Cube' m) : |had m a b| ≤ 1 := by
  rw [abs_had]
  apply inv_le_one_of_one_le₀
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  simpa using one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

lemma abs_Mth'_le (t θ : ℝ) (i k : Var m) : |Mth' m t θ i k| ≤ √t := by
  have hs := Real.sqrt_nonneg t
  rcases i with b | a <;> rcases k with a' | a' <;> simp only [Mth']
  · rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hs]
    calc √t * |Real.sin θ| * |had m a' b| ≤ √t * 1 * 1 := by
          gcongr
          · exact Real.abs_sin_le_one θ
          · exact abs_had_le_one a' b
      _ = √t := by ring
  · rw [abs_mul, abs_mul, abs_of_nonneg hs]
    calc √t * |Real.cos θ| * |had m a' b| ≤ √t * 1 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact abs_had_le_one a' b
      _ = √t := by ring
  · simpa using hs
  · simpa using hs

lemma Cs_spec {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) (j i : Var m) :
    ∑ k, Mth' m t θ j k * Mth m t θ i k = Cs m t θ j i := by
  rw [Fintype.sum_sum_type]
  rcases j with b | a <;> rcases i with b' | a'
  · simp only [Mth, Mth', Cs]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun a _ => by ring
  · simp only [Mth, Mth', Cs, mul_zero, Finset.sum_const_zero, zero_add, mul_ite]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    have := Real.mul_self_sqrt ht
    calc √t * Real.cos θ * had m a' b * √t = (√t * √t) * Real.cos θ * had m a' b := by ring
      _ = _ := by rw [this]
  · simp [Mth, Mth', Cs]
  · simp [Mth, Mth', Cs]

lemma ell_inr (t θ : ℝ) (ω : Var m → ℝ) (a : Cube' m) :
    ell (Mth m t θ) ω (Sum.inr a) = √t * ω (Sum.inr a) := by
  unfold ell
  rw [Fintype.sum_sum_type]
  simp [Mth, ite_mul, Finset.sum_ite_eq]

lemma ell_inl (t θ : ℝ) (ω : Var m → ℝ) (b : Cube' m) :
    ell (Mth m t θ) ω (Sum.inl b) = √t * Real.cos θ * ∑ a, had m a b * ω (Sum.inl a) +
      √t * Real.sin θ * ∑ a, had m a b * ω (Sum.inr a) := by
  unfold ell
  rw [Fintype.sum_sum_type]
  simp only [Mth, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun a _ => by ring

lemma sum_sq_Mth {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) (i : Var m) : ∑ k, Mth m t θ i k ^ 2 = t := by
  rw [Fintype.sum_sum_type]
  rcases i with b | a
  · simp only [Mth]
    have h1 : ∑ a, had m a b * had m a b = 1 := by rw [had_orth]; simp
    have hs := Real.sq_sqrt ht
    calc ∑ x, (√t * Real.cos θ * had m x b) ^ 2 + ∑ x, (√t * Real.sin θ * had m x b) ^ 2
        = (√t ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) * ∑ a, had m a b * had m a b := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = t := by rw [h1, hs, Real.cos_sq_add_sin_sq]; ring
  · simp only [Mth]
    simp [ite_pow, Finset.sum_ite_eq, Real.sq_sqrt ht]

/-- The interpolating function `F(θ) = E f(σ(X), σ(Y))`. -/
def Fth (c : Finset (Var m) → ℝ) (t θ : ℝ) : ℝ := ∫ ω, mlExt c (Wv (Mth m t θ) ω) ∂μG (Var m)

/-- The integrand of `F'(θ)`. -/
def Gder (c : Finset (Var m) → ℝ) (t θ : ℝ) (ω : Var m → ℝ) : ℝ :=
  ∑ b, ∑ a, t * Real.cos θ * had m a b *
    (d2' c (Sum.inl b) (Sum.inr a) (Wv (Mth m t θ) ω) *
      cut' (ell (Mth m t θ) ω (Sum.inr a)) * cut' (ell (Mth m t θ) ω (Sum.inl b)))

lemma hasDerivAt_Fth (c : Finset (Var m) → ℝ) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivAt (fun θ => Fth c t θ) (∫ ω, Gder c t θ ω ∂μG (Var m)) θ := by
  have h := hasDerivAt_FF c (M := Mth m t) (M' := Mth' m t) (hasDerivAt_Mth t)
    (abs_Mth'_le t) θ
  rw [stein_transform] at h
  convert h using 1
  · rfl
  refine congrArg (fun f : (Var m → ℝ) → ℝ => ∫ ω, f ω ∂μG (Var m)) (funext fun ω => ?_)
  simp only [Cs_spec ht]
  have hdiag : ∑ j, Cs m t θ j j * (d1 c j (Wv (Mth m t θ) ω) * cut'' (ell (Mth m t θ) ω j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases j with b | a <;> simp [Cs]
  rw [hdiag, add_zero, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Cs, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rfl

end Path


/-! ## 6. Bounding the derivative -/

section DerivBound
variable {m : ℕ}

/-- The excursion event `‖X‖_∞ > 1/2` or `‖Y‖_∞ > 1/2`. -/
def Bad (m : ℕ) (t θ : ℝ) : Set (Var m → ℝ) := {ω | ∃ i, 1 / 2 < |ell (Mth m t θ) ω i|}

lemma measurableSet_Bad (t θ : ℝ) : MeasurableSet (Bad m t θ) := by
  have : Bad m t θ = ⋃ i, {ω | 1 / 2 < |ell (Mth m t θ) ω i|} := by
    ext ω; simp [Bad]
  rw [this]
  exact MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (continuous_ell _ i).abs.measurable

lemma card_var : (Fintype.card (Var m) : ℝ) = 2 * 2 ^ m := by
  simp [Fintype.card_sum]; ring

lemma measure_Bad_le {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    (μG (Var m)).real (Bad m t θ) ≤ 2 * 2 ^ m * (2 * Real.exp (-1 / (8 * t))) := by
  have : Bad m t θ = ⋃ i, {ω | 1 / 2 < |∑ k, Mth m t θ i k * ω k|} := by
    ext ω; simp [Bad, ell]
  rw [this]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ i : Var m, (μG (Var m)).real {ω | 1 / 2 < |∑ k, Mth m t θ i k * ω k|}
      ≤ ∑ _i : Var m, 2 * Real.exp (-1 / (8 * t)) :=
        Finset.sum_le_sum fun i _ => tail_linear _ ht (sum_sq_Mth ht.le θ i).le
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_var]

lemma A_nonneg {c : Finset (Var m) → ℝ} {A : ℝ} (hCH : CrossHess c A) : 0 ≤ A := by
  have := hCH.1 (fun _ => 0) (fun _ => by norm_num)
  have h0 : 0 ≤ ∑ a : Cube' m, ∑ b : Cube' m, |d2 c (Sum.inl a) (Sum.inr b) (fun _ => 0)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

lemma continuous_Gder (c : Finset (Var m) → ℝ) (t θ : ℝ) : Continuous (Gder c t θ) := by
  unfold Gder
  refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ => ?_
  refine continuous_const.mul (((continuous_d2'_comp c _ _ (continuous_Wv _)).mul
    (continuous_cut'.comp (continuous_ell _ _))).mul (continuous_cut'.comp (continuous_ell _ _)))

lemma Gder_le {c : Finset (Var m) → ℝ} {A : ℝ} (hCH : CrossHess c A) {t θ : ℝ} (ht : 0 ≤ t)
    (hcos : 0 ≤ Real.cos θ) (ω : Var m → ℝ) :
    Gder c t θ ω ≤ t * Real.cos θ * (√(2 ^ m))⁻¹ *
      (4 * A + (2 ^ m) ^ 2 * (Bad m t θ).indicator (fun _ => (1:ℝ)) ω) := by
  have hA := A_nonneg hCH
  have hN : (0 : ℝ) < 2 ^ m := by positivity
  set W := Wv (Mth m t θ) ω
  have hS : ∑ b : Cube' m, ∑ a : Cube' m, |d2 c (Sum.inl b) (Sum.inr a) W| ≤
      4 * A + (2 ^ m) ^ 2 * (Bad m t θ).indicator (fun _ => (1:ℝ)) ω := by
    by_cases hω : ω ∈ Bad m t θ
    · rw [Set.indicator_of_mem hω, mul_one]
      calc _ ≤ ∑ _b : Cube' m, ∑ _a : Cube' m, (1 : ℝ) :=
            Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ =>
              hCH.2 W (abs_Wv_le _ ω) b a
        _ = (2 ^ m) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            simp [Fintype.card_fun]; ring
        _ ≤ _ := by linarith
    · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
      have hgood : ∀ i, |ell (Mth m t θ) ω i| ≤ 1 / 2 := by
        intro i; by_contra h; exact hω ⟨i, lt_of_not_ge h⟩
      have hW : ∀ i, |W i| ≤ 1 / 2 := by
        intro i; simp only [W, Wv]; rw [cut_eq_self (hgood i)]; exact hgood i
      exact hCH.1 W hW
  have hterm : ∀ b a, t * Real.cos θ * had m a b *
      (d2' c (Sum.inl b) (Sum.inr a) W * cut' (ell (Mth m t θ) ω (Sum.inr a)) *
        cut' (ell (Mth m t θ) ω (Sum.inl b))) ≤
      t * Real.cos θ * (√(2 ^ m))⁻¹ * |d2 c (Sum.inl b) (Sum.inr a) W| := by
    intro b a
    rw [← d2'_eq c (by simp)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hcos,
      abs_had]
    have h1 := abs_cut'_le (ell (Mth m t θ) ω (Sum.inr a))
    have h2 := abs_cut'_le (ell (Mth m t θ) ω (Sum.inl b))
    have h3 : 0 ≤ t * Real.cos θ * (√(2 ^ m))⁻¹ := by positivity
    have h4 := abs_nonneg (d2' c (Sum.inl b) (Sum.inr a) W)
    calc t * Real.cos θ * (√(2 ^ m))⁻¹ * (|d2' c (Sum.inl b) (Sum.inr a) W| *
          |cut' (ell (Mth m t θ) ω (Sum.inr a))| * |cut' (ell (Mth m t θ) ω (Sum.inl b))|)
        ≤ t * Real.cos θ * (√(2 ^ m))⁻¹ * (|d2' c (Sum.inl b) (Sum.inr a) W| * 1 * 1) := by
          gcongr
      _ = _ := by ring
  calc Gder c t θ ω ≤ ∑ b : Cube' m, ∑ a : Cube' m,
        t * Real.cos θ * (√(2 ^ m))⁻¹ * |d2 c (Sum.inl b) (Sum.inr a) W| :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => hterm b a
    _ = t * Real.cos θ * (√(2 ^ m))⁻¹ *
        ∑ b : Cube' m, ∑ a : Cube' m, |d2 c (Sum.inl b) (Sum.inr a) W| := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)

/-- The constant `K` with `F'(θ) ≤ K cos θ`. -/
def Kc (m : ℕ) (A t : ℝ) : ℝ :=
  t * (√(2 ^ m))⁻¹ * (4 * A + (2 ^ m) ^ 2 * (2 * 2 ^ m * (2 * Real.exp (-1 / (8 * t)))))

lemma integral_Gder_le {c : Finset (Var m) → ℝ} {A : ℝ} (hCH : CrossHess c A) {t θ : ℝ}
    (ht : 0 < t) (hcos : 0 ≤ Real.cos θ) :
    ∫ ω, Gder c t θ ω ∂μG (Var m) ≤ Kc m A t * Real.cos θ := by
  have hind : Integrable (fun ω => (2 ^ m : ℝ) ^ 2 * (Bad m t θ).indicator (fun _ => (1:ℝ)) ω)
      (μG (Var m)) :=
    ((integrable_const (1:ℝ)).indicator (measurableSet_Bad t θ)).const_mul _
  have hInt0 : Integrable (fun ω => 4 * A + (2 ^ m : ℝ) ^ 2 *
      (Bad m t θ).indicator (fun _ => (1:ℝ)) ω) (μG (Var m)) :=
    Integrable.add (f := fun _ => 4 * A)
      (g := fun ω => (2 ^ m : ℝ) ^ 2 * (Bad m t θ).indicator (fun _ => (1:ℝ)) ω)
      (integrable_const _) hind
  have hInt : Integrable (fun ω => t * Real.cos θ * (√(2 ^ m))⁻¹ *
      (4 * A + (2 ^ m) ^ 2 * (Bad m t θ).indicator (fun _ => (1:ℝ)) ω)) (μG (Var m)) :=
    hInt0.const_mul _
  have hG : Integrable (Gder c t θ) (μG (Var m)) := by
    refine integrable_of_bdd (continuous_Gder c t θ).measurable (C := ?_) ?_
    · exact ∑ b : Cube' m, ∑ a : Cube' m, |t * Real.cos θ * had m a b| * Cc c
    · intro ω
      unfold Gder
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_mul, abs_mul]
      have h1 := abs_d2'_le c (Sum.inl b) (Sum.inr a) (abs_Wv_le (Mth m t θ) ω)
      have h2 := abs_cut'_le (ell (Mth m t θ) ω (Sum.inr a))
      have h3 := abs_cut'_le (ell (Mth m t θ) ω (Sum.inl b))
      have hCc := Cc_nonneg c
      calc _ ≤ Cc c * 1 * 1 := by gcongr
        _ = Cc c := by ring
  calc ∫ ω, Gder c t θ ω ∂μG (Var m)
      ≤ ∫ ω, t * Real.cos θ * (√(2 ^ m))⁻¹ *
          (4 * A + (2 ^ m) ^ 2 * (Bad m t θ).indicator (fun _ => (1:ℝ)) ω) ∂μG (Var m) :=
        integral_mono hG hInt fun ω => Gder_le hCH ht.le hcos ω
    _ = t * Real.cos θ * (√(2 ^ m))⁻¹ *
          (4 * A + (2 ^ m) ^ 2 * (μG (Var m)).real (Bad m t θ)) := by
        rw [integral_const_mul, integral_add (f := fun _ => 4 * A)
          (g := fun ω => (2 ^ m : ℝ) ^ 2 * (Bad m t θ).indicator (fun _ => (1:ℝ)) ω)
          (integrable_const _) hind, integral_const,
          integral_const_mul (((2:ℝ) ^ m) ^ 2), integral_indicator_const _ (measurableSet_Bad t θ)]
        simp
    _ ≤ t * Real.cos θ * (√(2 ^ m))⁻¹ * (4 * A + (2 ^ m) ^ 2 *
          (2 * 2 ^ m * (2 * Real.exp (-1 / (8 * t))))) := by
        gcongr
        exact measure_Bad_le ht θ
    _ = Kc m A t * Real.cos θ := by unfold Kc; ring

lemma F_diff_le {c : Finset (Var m) → ℝ} {A : ℝ} (hCH : CrossHess c A) {t : ℝ} (ht : 0 < t) :
    Fth c t (π / 2) - Fth c t 0 ≤ Kc m A t := by
  set K := Kc m A t
  set G : ℝ → ℝ := fun θ => Fth c t θ - K * Real.sin θ
  have hG : ∀ θ, HasDerivAt G (∫ ω, Gder c t θ ω ∂μG (Var m) - K * Real.cos θ) θ :=
    fun θ => (hasDerivAt_Fth c ht.le θ).sub ((Real.hasDerivAt_sin θ).const_mul K)
  have hanti : AntitoneOn G (Set.Icc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact fun θ _ => (hG θ).continuousAt.continuousWithinAt
    · exact fun θ _ => (hG θ).differentiableAt.differentiableWithinAt
    · intro θ hθ
      rw [interior_Icc] at hθ
      rw [(hG θ).deriv]
      have hcos : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
      linarith [integral_Gder_le hCH ht hcos (θ := θ)]
  have := hanti ⟨le_refl 0, by positivity⟩ ⟨by positivity, le_refl _⟩ (by positivity)
  simp only [G, Real.sin_zero, Real.sin_pi_div_two, mul_zero, sub_zero, mul_one] at this
  linarith

end DerivBound


/-! ## 7. Gaussian moments -/

section Moments
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma integrable_pow_gauss (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((n : ℕ) : ENNReal) (by simp)).integrable_norm_pow
    hn.ne'
  refine h.mono' (continuous_pow n).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp [norm_pow]

lemma gauss_m2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h1 : Integrable (fun x : ℝ => x * x) (gaussianReal 0 1) :=
    (integrable_pow_gauss 2).congr (Eventually.of_forall fun x => sq x)
  have := stein1 (φ := fun x => x) (φ' := fun _ => 1) (fun x => hasDerivAt_id x) h1
    (integrable_const _) integrable_id_gauss
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at this
  rw [← this]; congr 1; funext x; ring

lemma gauss_m4 : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h1 : Integrable (fun x : ℝ => x * x ^ 3) (gaussianReal 0 1) :=
    (integrable_pow_gauss 4).congr (Eventually.of_forall fun x => by ring)
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x ^ 3) (3 * x ^ 2) x := fun x => by
    simpa using hasDerivAt_pow 3 x
  have := stein1 (φ := fun x => x ^ 3) (φ' := fun x => 3 * x ^ 2) hd h1
    ((integrable_pow_gauss 2).const_mul 3) (integrable_pow_gauss 3)
  rw [integral_const_mul, gauss_m2] at this
  rw [← this.trans (by norm_num : (3:ℝ) * 1 = 3)]; congr 1; funext x; ring

lemma gauss_c1 : ∫ x, (x ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
  rw [integral_sub (integrable_pow_gauss 2) (integrable_const _), gauss_m2]; simp

lemma integrable_c2 : Integrable (fun x : ℝ => (x ^ 2 - 1) ^ 2) (gaussianReal 0 1) := by
  have : Integrable (fun x : ℝ => x ^ 4 - 2 * x ^ 2 + 1) (gaussianReal 0 1) :=
    ((integrable_pow_gauss 4).sub ((integrable_pow_gauss 2).const_mul 2)).add
      (integrable_const _)
  exact this.congr (Eventually.of_forall fun x => by ring)

lemma gauss_c2 : ∫ x, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
  have e : (fun x : ℝ => (x ^ 2 - 1) ^ 2) = fun x => (x ^ 4 - 2 * x ^ 2) + 1 := by
    funext x; ring
  rw [e, integral_add (f := fun x : ℝ => x ^ 4 - 2 * x ^ 2) (g := fun _ => (1:ℝ))
    ((integrable_pow_gauss 4).sub ((integrable_pow_gauss 2).const_mul 2))
    (integrable_const _), integral_sub (f := fun x : ℝ => x ^ 4) (g := fun x => 2 * x ^ 2)
    (integrable_pow_gauss 4) ((integrable_pow_gauss 2).const_mul 2), integral_const_mul,
    gauss_m4, gauss_m2]
  simp; norm_num

lemma integrable_c1 : Integrable (fun x : ℝ => x ^ 2 - 1) (gaussianReal 0 1) :=
  (integrable_pow_gauss 2).sub (integrable_const _)

/-- `E[(ω_k² - 1)(ω_{k'}² - 1)] = 2 δ_{kk'}`. -/
lemma pair_eq_prod (k k' : ι) (ω : ι → ℝ) :
    (ω k ^ 2 - 1) * (ω k' ^ 2 - 1) = ∏ i, (if k = k' then
      (if i = k then (ω i ^ 2 - 1) ^ 2 else 1)
      else (if i = k then ω i ^ 2 - 1 else if i = k' then ω i ^ 2 - 1 else 1)) := by
  split_ifs with h
  · subst h; rw [Finset.prod_ite_eq']; simp; ring
  · rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase (univ.erase k) _ (Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ k'⟩)]
    rw [Finset.prod_eq_one]
    · simp [Ne.symm h]
    · intro i hi
      have h1 := Finset.ne_of_mem_erase hi
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp [h1, h2]

lemma integrable_pair (k k' : ι) :
    Integrable (fun ω : ι → ℝ => (ω k ^ 2 - 1) * (ω k' ^ 2 - 1)) (μG ι) := by
  simp_rw [pair_eq_prod k k']
  refine Integrable.fintype_prod (f := fun i x => if k = k' then
      (if i = k then (x ^ 2 - 1) ^ 2 else 1)
      else (if i = k then x ^ 2 - 1 else if i = k' then x ^ 2 - 1 else 1)) fun i => ?_
  split_ifs
  · exact integrable_c2
  · exact integrable_const _
  · exact integrable_c1
  · exact integrable_c1
  · exact integrable_const _

lemma integral_pair (k k' : ι) :
    ∫ ω, (ω k ^ 2 - 1) * (ω k' ^ 2 - 1) ∂μG ι = if k = k' then 2 else 0 := by
  simp_rw [pair_eq_prod k k']
  rw [integral_fintype_prod_eq_prod (f := fun i x => if k = k' then
      (if i = k then (x ^ 2 - 1) ^ 2 else 1)
      else (if i = k then x ^ 2 - 1 else if i = k' then x ^ 2 - 1 else 1))]
  split_ifs with h
  · subst h
    have : ∀ i, ∫ x, (if i = k then (x ^ 2 - 1) ^ 2 else 1) ∂gaussianReal 0 1 =
        if i = k then 2 else 1 := by
      intro i; split_ifs
      · exact gauss_c2
      · simp
    simp_rw [this]; rw [Finset.prod_ite_eq']; simp
  · refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simpa [h] using gauss_c1

end Moments


/-! ## 8. Endpoint estimates -/

section Endpoints
variable {m : ℕ}

lemma abs_forr_le {w : Var m → ℝ} (hw : ∀ i, |w i| ≤ 1) : |forr m w| ≤ 2 ^ m := by
  unfold forr
  have hN : (0:ℝ) < 2 ^ m := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.2 hN)]
  have : |∑ a : Cube' m, ∑ b : Cube' m, had m a b * w (Sum.inl b) * w (Sum.inr a)| ≤
      ∑ _a : Cube' m, ∑ _b : Cube' m, (1:ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_mul]
    have h1 := abs_had_le_one a b
    have h2 := hw (Sum.inl b); have h3 := hw (Sum.inr a)
    calc _ ≤ (1:ℝ) * 1 * 1 := by gcongr
      _ = 1 := by ring
  have hs : ∑ _a : Cube' m, ∑ _b : Cube' m, (1:ℝ) = 2 ^ m * 2 ^ m := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [hs] at this
  calc (2 ^ m : ℝ)⁻¹ * _ ≤ (2 ^ m)⁻¹ * (2 ^ m * 2 ^ m) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 2 ^ m := by field_simp

lemma Rq_bounds {w : Var m → ℝ} (hw : ∀ i, |w i| ≤ 1) : 0 ≤ Rq w ∧ Rq w ≤ (2 ^ m) ^ 2 := by
  rw [← round_forr_sq]
  constructor
  · exact Finset.sum_nonneg fun s _ => mul_nonneg (wt_nonneg hw s) (sq_nonneg _)
  · calc _ ≤ ∑ s : Var m → Bool, wt w s * (2 ^ m) ^ 2 := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg hw s)
          have := abs_forr_le (abs_sgnv_le s)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = (2 ^ m) ^ 2 := by rw [← Finset.sum_mul, sum_wt, one_mul]

lemma upper_pointwise {c : Finset (Var m) → ℝ} {t : ℝ} (hB : Bounded c) (hP : Promise c t)
    (ht : 0 < t) {w : Var m → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    mlExt c w ≤ -1 / 3 + 64 / (3 * t ^ 2) * Rq w := by
  have hκ : 0 < 64 / (3 * t ^ 2) := by positivity
  have hs : ∀ s : Var m → Bool, mlExt c (sgnv s) ≤
      (fun v => -1 / 3 + 64 / (3 * t ^ 2) * forr m v ^ 2) (sgnv s) := by
    intro s
    simp only
    by_cases h : forr m (sgnv s) ≤ t / 4
    · have := (hP _ (isSign_sgnv s)).2 h
      have : 0 ≤ 64 / (3 * t ^ 2) * forr m (sgnv s) ^ 2 := by positivity
      linarith
    · push_neg at h
      have h1 := (abs_le.mp (hB _ (abs_sgnv_le s))).2
      have h2 : t ^ 2 / 16 ≤ forr m (sgnv s) ^ 2 := by nlinarith
      have h3 : 4 / 3 ≤ 64 / (3 * t ^ 2) * forr m (sgnv s) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      linarith
  have := mlExt_le_of_signs c (fun v => -1 / 3 + 64 / (3 * t ^ 2) * forr m v ^ 2) hs hw
  refine this.trans (le_of_eq ?_)
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, sum_wt]
  simp_rw [mul_left_comm (wt w _) (64 / (3 * t ^ 2))]
  rw [← Finset.mul_sum, round_forr_sq]; ring

lemma lower_pointwise {c : Finset (Var m) → ℝ} {t : ℝ} (hB : Bounded c) (hP : Promise c t)
    (ht : 0 < t) {w : Var m → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    1 / 3 - 16 / (3 * t ^ 2) * (3 * (2 ^ m : ℝ)⁻¹ + (forr m w - t) ^ 2) ≤ mlExt c w := by
  have hκ : 0 < 16 / (3 * t ^ 2) := by positivity
  have hs : ∀ s : Var m → Bool,
      (fun v => 1 / 3 - 16 / (3 * t ^ 2) * (forr m v - t) ^ 2) (sgnv s) ≤ mlExt c (sgnv s) := by
    intro s
    simp only
    by_cases h : t / 2 ≤ forr m (sgnv s)
    · have := (hP _ (isSign_sgnv s)).1 h
      have : 0 ≤ 16 / (3 * t ^ 2) * (forr m (sgnv s) - t) ^ 2 := by positivity
      linarith
    · push_neg at h
      have h1 := (abs_le.mp (hB _ (abs_sgnv_le s))).1
      have h2 : t ^ 2 / 4 ≤ (forr m (sgnv s) - t) ^ 2 := by nlinarith
      have h3 : 4 / 3 ≤ 16 / (3 * t ^ 2) * (forr m (sgnv s) - t) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      linarith
  have := le_mlExt_of_signs c (fun v => 1 / 3 - 16 / (3 * t ^ 2) * (forr m v - t) ^ 2) hs hw
  refine le_trans ?_ this
  have e : ∑ s : Var m → Bool, wt w s * (1 / 3 - 16 / (3 * t ^ 2) * (forr m (sgnv s) - t) ^ 2) =
      1 / 3 - 16 / (3 * t ^ 2) * (Rq w - 2 * t * forr m w + t ^ 2) := by
    have h1 : ∀ s : Var m → Bool, wt w s * (1 / 3 - 16 / (3 * t ^ 2) * (forr m (sgnv s) - t) ^ 2)
        = 1 / 3 * wt w s - 16 / (3 * t ^ 2) * (wt w s * forr m (sgnv s) ^ 2) +
          32 / (3 * t ^ 2) * t * (wt w s * forr m (sgnv s)) -
          16 / (3 * t ^ 2) * t ^ 2 * wt w s := by intro s; ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_wt,
      round_forr_sq, round_forr]
    ring
  rw [e]
  have hv := var_bound hw
  have : Rq w - 2 * t * forr m w + t ^ 2 ≤ 3 * (2 ^ m : ℝ)⁻¹ + (forr m w - t) ^ 2 := by
    nlinarith
  nlinarith

lemma abs_Mu_le {w : Var m → ℝ} (hw : ∀ i, |w i| ≤ 1) (b b' : Cube' m) : |Mu b b' w| ≤ 1 := by
  unfold Mu; split_ifs
  · simp
  · rw [abs_mul]; nlinarith [hw (Sum.inl b), hw (Sum.inl b'), abs_nonneg (w (Sum.inl b)),
      abs_nonneg (w (Sum.inl b'))]

lemma abs_Mv_le {w : Var m → ℝ} (hw : ∀ i, |w i| ≤ 1) (a a' : Cube' m) : |Mv a a' w| ≤ 1 := by
  unfold Mv; split_ifs
  · simp
  · rw [abs_mul]; nlinarith [hw (Sum.inr a), hw (Sum.inr a'), abs_nonneg (w (Sum.inr a)),
      abs_nonneg (w (Sum.inr a'))]

lemma continuous_Mu_comp (M : Var m → Var m → ℝ) (b b' : Cube' m) :
    Continuous fun ω => Mu b b' (Wv M ω) := by
  unfold Mu; split_ifs
  · exact continuous_const
  · exact (continuous_Wv M _).mul (continuous_Wv M _)

lemma continuous_Mv_comp (M : Var m → Var m → ℝ) (a a' : Cube' m) :
    Continuous fun ω => Mv a a' (Wv M ω) := by
  unfold Mv; split_ifs
  · exact continuous_const
  · exact (continuous_Wv M _).mul (continuous_Wv M _)

lemma continuous_Rq_comp (M : Var m → Var m → ℝ) : Continuous fun ω => Rq (Wv M ω) := by
  unfold Rq
  refine continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun a' _ =>
    continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun b' _ => ?_)
  exact continuous_const.mul ((continuous_Mu_comp M b b').mul (continuous_Mv_comp M a a'))

lemma integrable_MuMv (M : Var m → Var m → ℝ) (a a' b b' : Cube' m) :
    Integrable (fun ω => Mu b b' (Wv M ω) * Mv a a' (Wv M ω)) (μG (Var m)) :=
  integrable_of_bdd ((continuous_Mu_comp M b b').mul (continuous_Mv_comp M a a')).measurable
    fun ω => by
      rw [abs_mul]
      have h1 := abs_Mu_le (abs_Wv_le M ω) b b'
      have h2 := abs_Mv_le (abs_Wv_le M ω) a a'
      calc _ ≤ (1:ℝ) * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul _

lemma E0_MuMv (t : ℝ) (a a' b b' : Cube' m) :
    ∫ ω, Mu b b' (Wv (Mth m t 0) ω) * Mv a a' (Wv (Mth m t 0) ω) ∂μG (Var m) =
      if a = a' then 1 * ∫ ω, Mu b b' (Wv (Mth m t 0) ω) ∂μG (Var m) else 0 := by
  split_ifs with h
  · subst h; simp [Mv]
  · set M := Mth m t 0
    refine integral_odd_eq_zero (Sum.inr a)
      ((continuous_Mu_comp M b b').mul (continuous_Mv_comp M a a')).measurable
      (C := 1) (fun ω => ?_) (fun ω => ?_)
    · rw [abs_mul]
      have h1 := abs_Mu_le (abs_Wv_le M ω) b b'
      have h2 := abs_Mv_le (abs_Wv_le M ω) a a'
      calc _ ≤ (1:ℝ) * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul _
    · set ω' := Function.update ω (Sum.inr a) (-ω (Sum.inr a))
      have hinl : ∀ b'' : Cube' m, Wv M ω' (Sum.inl b'') = Wv M ω (Sum.inl b'') := by
        intro b''
        simp only [Wv, ω', ell_update]
        simp [M, Mth]
      have hinr : Wv M ω' (Sum.inr a) = -Wv M ω (Sum.inr a) := by
        simp only [Wv, ω', ell_update]
        rw [← cut_neg]; congr 1
        simp only [M, Mth, if_true, ell_inr]; ring
      have hinr' : Wv M ω' (Sum.inr a') = Wv M ω (Sum.inr a') := by
        simp only [Wv, ω', ell_update]
        simp [M, Mth, Ne.symm h]
      simp only [Mu, Mv, if_neg h, hinl, hinr, hinr']
      split_ifs <;> ring

lemma integral_Rq_zero (t : ℝ) :
    ∫ ω, Rq (Wv (Mth m t 0) ω) ∂μG (Var m) = (2 ^ m : ℝ)⁻¹ := by
  have hint : ∀ a a' b b', Integrable (fun ω => had m a b * had m a' b' *
      (Mu b b' (Wv (Mth m t 0) ω) * Mv a a' (Wv (Mth m t 0) ω))) (μG (Var m)) :=
    fun a a' b b' => (integrable_MuMv (Mth m t 0) a a' b b').const_mul _
  unfold Rq
  rw [integral_const_mul]
  have hexp : ∫ ω, ∑ a, ∑ a', ∑ b, ∑ b', had m a b * had m a' b' *
      (Mu b b' (Wv (Mth m t 0) ω) * Mv a a' (Wv (Mth m t 0) ω)) ∂μG (Var m) =
      ∑ a, ∑ a', ∑ b, ∑ b', ∫ ω, had m a b * had m a' b' *
      (Mu b b' (Wv (Mth m t 0) ω) * Mv a a' (Wv (Mth m t 0) ω)) ∂μG (Var m) := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ =>
      integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ => hint a a' b b']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun a' _ =>
      integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ => hint a a' b b']
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ => hint a a' b b']
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun b' _ => hint a a' b b']
  rw [hexp]
  simp_rw [integral_const_mul, E0_MuMv]
  have e : ∀ a a' b b' : Cube' m, had m a b * had m a' b' * (if a = a' then
      1 * ∫ ω, Mu b b' (Wv (Mth m t 0) ω) ∂μG (Var m) else 0) =
      if a = a' then had m a b * had m a b' * ∫ ω, Mu b b' (Wv (Mth m t 0) ω) ∂μG (Var m) else 0 := by
    intro a a' b b'; split_ifs with h
    · subst h; ring
    · ring
  simp_rw [e]
  rw [sum4_ite_a (fun a b b' => had m a b * had m a b' * ∫ ω, Mu b b' (Wv (Mth m t 0) ω) ∂μG (Var m))]
  rw [Finset.sum_comm]
  have e2 : ∀ b : Cube' m, ∑ a, ∑ b', had m a b * had m a b' *
      ∫ ω, Mu b b' (Wv (Mth m t 0) ω) ∂μG (Var m) = 1 := by
    intro b
    rw [Finset.sum_comm]
    have : ∀ b', ∑ a, had m a b * had m a b' * ∫ ω, Mu b b' (Wv (Mth m t 0) ω) ∂μG (Var m) =
        (if b = b' then 1 else 0) * ∫ ω, Mu b b' (Wv (Mth m t 0) ω) ∂μG (Var m) := by
      intro b'; rw [← had_orth, Finset.sum_mul]
    simp_rw [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp [Mu]
  simp_rw [e2]
  simp [Finset.sum_const, Finset.card_univ]
  field_simp

/-- `F(0) ≤ -1/3 + 64/(3t²N)`. -/
lemma F0_le {c : Finset (Var m) → ℝ} {t : ℝ} (hB : Bounded c) (hP : Promise c t) (ht : 0 < t) :
    Fth c t 0 ≤ -1 / 3 + 64 / (3 * t ^ 2) * (2 ^ m : ℝ)⁻¹ := by
  set M := Mth m t 0
  have hRint : Integrable (fun ω => Rq (Wv M ω)) (μG (Var m)) :=
    integrable_of_bdd (continuous_Rq_comp M).measurable (C := (2 ^ m) ^ 2) fun ω => by
      have := Rq_bounds (abs_Wv_le M ω)
      rw [abs_of_nonneg this.1]; exact this.2
  have hR2 : Integrable (fun ω => -1 / 3 + 64 / (3 * t ^ 2) * Rq (Wv M ω)) (μG (Var m)) :=
    Integrable.add (f := fun _ => -1/3) (g := fun ω => 64 / (3 * t ^ 2) * Rq (Wv M ω))
      (integrable_const _) (hRint.const_mul _)
  have hF : Integrable (fun ω => mlExt c (Wv M ω)) (μG (Var m)) :=
    integrable_of_bdd (continuous_mlExt_comp c (continuous_Wv M)).measurable
      fun ω => hB _ (abs_Wv_le M ω)
  calc Fth c t 0 ≤ ∫ ω, (-1 / 3 + 64 / (3 * t ^ 2) * Rq (Wv M ω)) ∂μG (Var m) :=
        integral_mono hF hR2 fun ω => upper_pointwise hB hP ht (abs_Wv_le M ω)
    _ = -1 / 3 + 64 / (3 * t ^ 2) * (2 ^ m : ℝ)⁻¹ := by
        rw [integral_add (f := fun _ => -1/3) (g := fun ω => 64 / (3 * t ^ 2) * Rq (Wv M ω))
          (integrable_const _) (hRint.const_mul _), integral_const, integral_const_mul,
          integral_Rq_zero]
        simp

end Endpoints


/-! ## 9. The endpoint `θ = π/2` -/

section EndpointPi
variable {m : ℕ}

def Qf (ω : Var m → ℝ) : ℝ := ∑ a : Cube' m, (ω (Sum.inr a) ^ 2 - 1)

lemma forr_good {t : ℝ} (ht : 0 ≤ t) (ω : Var m → ℝ)
    (h : ∀ i, |ell (Mth m t (π / 2)) ω i| ≤ 1 / 2) :
    forr m (Wv (Mth m t (π / 2)) ω) = t * (2 ^ m : ℝ)⁻¹ * ∑ a, ω (Sum.inr a) ^ 2 := by
  have hW : Wv (Mth m t (π / 2)) ω = ell (Mth m t (π / 2)) ω :=
    funext fun i => cut_eq_self (h i)
  rw [hW]
  unfold forr
  simp only [ell_inl, ell_inr, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_mul,
    zero_add, mul_one]
  rw [mul_comm t, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs := Real.mul_self_sqrt ht
  calc ∑ b, had m a b * (√t * ∑ a', had m a' b * ω (Sum.inr a')) * (√t * ω (Sum.inr a))
      = (√t * √t) * ω (Sum.inr a) * ∑ a', ω (Sum.inr a') * ∑ b, had m a b * had m a' b := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => ?_
        ring
    _ = t * ω (Sum.inr a) ^ 2 := by
        simp_rw [had_orth', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          if_true, hs]
        ring

lemma pi_pointwise {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (ω : Var m → ℝ) :
    (forr m (Wv (Mth m t (π / 2)) ω) - t) ^ 2 ≤
      t ^ 2 * ((2 ^ m : ℝ)⁻¹ * Qf ω) ^ 2 +
        4 * ((2 ^ m : ℝ) ^ 2) * (Bad m t (π / 2)).indicator (fun _ => (1:ℝ)) ω := by
  have hN : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  by_cases hω : ω ∈ Bad m t (π / 2)
  · rw [Set.indicator_of_mem hω, mul_one]
    have hf := abs_le.mp (abs_forr_le (abs_Wv_le (Mth m t (π / 2)) ω))
    have : (forr m (Wv (Mth m t (π / 2)) ω) - t) ^ 2 ≤ 4 * (2 ^ m) ^ 2 := by
      nlinarith
    have : 0 ≤ t ^ 2 * ((2 ^ m : ℝ)⁻¹ * Qf ω) ^ 2 := by positivity
    linarith
  · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
    have hgood : ∀ i, |ell (Mth m t (π / 2)) ω i| ≤ 1 / 2 := by
      intro i; by_contra h; exact hω ⟨i, lt_of_not_ge h⟩
    rw [forr_good ht.le ω hgood]
    have hQ : (2 ^ m : ℝ)⁻¹ * Qf ω = (2 ^ m : ℝ)⁻¹ * ∑ a, ω (Sum.inr a) ^ 2 - 1 := by
      unfold Qf
      rw [Finset.sum_sub_distrib, mul_sub]
      simp [Finset.sum_const, Finset.card_univ]
    rw [hQ]
    apply le_of_eq; ring

lemma integral_Q2 :
    ∫ ω, ((2 ^ m : ℝ)⁻¹ * Qf ω) ^ 2 ∂μG (Var m) = 2 * (2 ^ m : ℝ)⁻¹ ∧
      Integrable (fun ω => ((2 ^ m : ℝ)⁻¹ * Qf ω) ^ 2) (μG (Var m)) := by
  have e : ∀ ω : Var m → ℝ, ((2 ^ m : ℝ)⁻¹ * Qf ω) ^ 2 = ((2 ^ m : ℝ)⁻¹) ^ 2 *
      ∑ a : Cube' m, ∑ a' : Cube' m,
        (ω (Sum.inr a) ^ 2 - 1) * (ω (Sum.inr a') ^ 2 - 1) := by
    intro ω; unfold Qf; rw [mul_pow, sq (∑ a : Cube' m, _), Finset.sum_mul_sum]
  have hint : Integrable (fun ω : Var m → ℝ => ((2 ^ m : ℝ)⁻¹) ^ 2 *
      ∑ a : Cube' m, ∑ a' : Cube' m, (ω (Sum.inr a) ^ 2 - 1) * (ω (Sum.inr a') ^ 2 - 1))
      (μG (Var m)) :=
    (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ =>
      integrable_pair (Sum.inr a) (Sum.inr a')).const_mul _
  simp_rw [e]
  refine ⟨?_, hint⟩
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ =>
      integrable_pair (Sum.inr a) (Sum.inr a')]
  rw [Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun a' _ =>
      integrable_pair (Sum.inr a) (Sum.inr a')]
  simp_rw [integral_pair, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [Finset.sum_const, Finset.card_univ]
  field_simp

lemma continuous_forr_comp (M : Var m → Var m → ℝ) :
    Continuous fun ω => forr m (Wv M ω) := by
  unfold forr
  exact continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (continuous_const.mul (continuous_Wv M _)).mul (continuous_Wv M _))

/-- `F(π/2) ≥ 1/3 - (16/(3t²)) (3/N + 2t²/N + 4N² P(excursion))`. -/
lemma Fpi_ge {c : Finset (Var m) → ℝ} {t : ℝ} (hB : Bounded c) (hP : Promise c t) (ht : 0 < t)
    (ht1 : t ≤ 1) :
    1 / 3 - 16 / (3 * t ^ 2) * (3 * (2 ^ m : ℝ)⁻¹ + (t ^ 2 * (2 * (2 ^ m : ℝ)⁻¹) +
      4 * ((2 ^ m : ℝ) ^ 2) * (μG (Var m)).real (Bad m t (π / 2)))) ≤ Fth c t (π / 2) := by
  have hN : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hF : Integrable (fun ω => mlExt c (Wv (Mth m t (π / 2)) ω)) (μG (Var m)) :=
    integrable_of_bdd (continuous_mlExt_comp c (continuous_Wv (Mth m t (π / 2)))).measurable
      fun ω => hB _ (abs_Wv_le (Mth m t (π / 2)) ω)
  have hS : Integrable (fun ω => (forr m (Wv (Mth m t (π / 2)) ω) - t) ^ 2) (μG (Var m)) :=
    integrable_of_bdd (((continuous_forr_comp (Mth m t (π / 2))).sub continuous_const).pow 2).measurable
      (C := 4 * (2 ^ m) ^ 2) fun ω => by
        have hf := abs_le.mp (abs_forr_le (abs_Wv_le (Mth m t (π / 2)) ω))
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith
  have hind : Integrable (fun ω => 4 * ((2 ^ m : ℝ) ^ 2) *
      (Bad m t (π / 2)).indicator (fun _ => (1:ℝ)) ω) (μG (Var m)) :=
    ((integrable_const (1:ℝ)).indicator (measurableSet_Bad t _)).const_mul _
  obtain ⟨hQ, hQi⟩ := integral_Q2 (m := m)
  have hbound : ∫ ω, (forr m (Wv (Mth m t (π / 2)) ω) - t) ^ 2 ∂μG (Var m) ≤
      t ^ 2 * (2 * (2 ^ m : ℝ)⁻¹) + 4 * ((2 ^ m : ℝ) ^ 2) * (μG (Var m)).real (Bad m t (π / 2)) := by
    have hsum : Integrable (fun ω => t ^ 2 * ((2 ^ m : ℝ)⁻¹ * Qf ω) ^ 2 + 4 * ((2 ^ m : ℝ) ^ 2) *
        (Bad m t (π / 2)).indicator (fun _ => (1:ℝ)) ω) (μG (Var m)) :=
      Integrable.add (f := fun ω => t ^ 2 * ((2 ^ m : ℝ)⁻¹ * Qf ω) ^ 2)
        (g := fun ω => 4 * ((2 ^ m : ℝ) ^ 2) * (Bad m t (π / 2)).indicator (fun _ => (1:ℝ)) ω)
        (hQi.const_mul _) hind
    have hpw : ∀ ω, (forr m (Wv (Mth m t (π / 2)) ω) - t) ^ 2 ≤
        t ^ 2 * ((2 ^ m : ℝ)⁻¹ * Qf ω) ^ 2 + 4 * ((2 ^ m : ℝ) ^ 2) *
        (Bad m t (π / 2)).indicator (fun _ => (1:ℝ)) ω := fun ω => pi_pointwise ht ht1 ω
    calc ∫ ω, (forr m (Wv (Mth m t (π / 2)) ω) - t) ^ 2 ∂μG (Var m)
        ≤ ∫ ω, (t ^ 2 * ((2 ^ m : ℝ)⁻¹ * Qf ω) ^ 2 + 4 * ((2 ^ m : ℝ) ^ 2) *
            (Bad m t (π / 2)).indicator (fun _ => (1:ℝ)) ω) ∂μG (Var m) :=
          integral_mono hS hsum hpw
      _ = _ := by
          rw [integral_add (f := fun ω => t ^ 2 * ((2 ^ m : ℝ)⁻¹ * Qf ω) ^ 2)
            (g := fun ω => 4 * ((2 ^ m : ℝ) ^ 2) * (Bad m t (π / 2)).indicator (fun _ => (1:ℝ)) ω) (hQi.const_mul _) hind, integral_const_mul, hQ, integral_const_mul,
            integral_indicator_const _ (measurableSet_Bad t _)]
          simp
  have hlow : Integrable (fun ω => 1 / 3 - 16 / (3 * t ^ 2) *
      (3 * (2 ^ m : ℝ)⁻¹ + (forr m (Wv (Mth m t (π / 2)) ω) - t) ^ 2)) (μG (Var m)) :=
    Integrable.sub (f := fun _ => 1 / 3)
      (g := fun ω => 16 / (3 * t ^ 2) * (3 * (2 ^ m : ℝ)⁻¹ + (forr m (Wv (Mth m t (π / 2)) ω) - t) ^ 2))
      (integrable_const _)
      (Integrable.const_mul (Integrable.add (f := fun _ => 3 * (2 ^ m : ℝ)⁻¹)
        (g := fun ω => (forr m (Wv (Mth m t (π / 2)) ω) - t) ^ 2) (integrable_const _) hS) _)
  have h1 : ∫ ω, (1 / 3 - 16 / (3 * t ^ 2) * (3 * (2 ^ m : ℝ)⁻¹ + (forr m (Wv (Mth m t (π / 2)) ω) - t) ^ 2))
      ∂μG (Var m) ≤ Fth c t (π / 2) :=
    integral_mono hlow hF fun ω => lower_pointwise hB hP ht (abs_Wv_le (Mth m t (π / 2)) ω)
  rw [integral_sub (f := fun _ => 1 / 3)
      (g := fun ω => 16 / (3 * t ^ 2) * (3 * (2 ^ m : ℝ)⁻¹ + (forr m (Wv (Mth m t (π / 2)) ω) - t) ^ 2))
      (integrable_const _)
      (Integrable.const_mul (Integrable.add (f := fun _ => 3 * (2 ^ m : ℝ)⁻¹)
        (g := fun ω => (forr m (Wv (Mth m t (π / 2)) ω) - t) ^ 2) (integrable_const _) hS) _), integral_const, integral_const_mul,
      integral_add (f := fun _ => 3 * (2 ^ m : ℝ)⁻¹) (g := fun ω => (forr m (Wv (Mth m t (π / 2)) ω) - t) ^ 2)
        (integrable_const _) hS,
      integral_const] at h1
  simp only [probReal_univ, smul_eq_mul, one_mul] at h1
  have hκ : 0 ≤ 16 / (3 * t ^ 2) := by positivity
  have := mul_le_mul_of_nonneg_left hbound hκ
  nlinarith

end EndpointPi


/-! ## 10. Final arithmetic and `GaussStep` -/

lemma pow_ge_nat {m : ℕ} (hm : 40 ≤ m) : 10 ^ 8 * m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    calc 10 ^ 8 * (n + 1) ^ 2 ≤ 10 ^ 8 * (2 * n ^ 2) := Nat.mul_le_mul_left _ this
      _ = 2 * (10 ^ 8 * n ^ 2) := by ring
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (n + 1) := by ring

theorem gauss_step : XorFG.CorHyp.GaussStep := by
  intro m c A hm hB hCH hP
  have hA := A_nonneg hCH
  set N : ℝ := 2 ^ m with hNdef
  set L : ℝ := Real.log (2 ^ m) with hLdef
  set t : ℝ := 1 / (100 * L) with htdef
  have hN0 : 0 < N := by positivity
  have hL : L = m * Real.log 2 := by rw [hLdef, Real.log_pow]
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hm' : (40 : ℝ) ≤ m := by exact_mod_cast hm
  have hL1 : 1 ≤ L := by rw [hL]; nlinarith
  have hLm : L ≤ m := by rw [hL]; nlinarith
  have ht : 0 < t := by rw [htdef]; positivity
  have ht1 : t ≤ 1 := by
    rw [htdef, div_le_one (by positivity)]; linarith
  have h1 := F_diff_le hCH ht
  have h2 := F0_le hB hP ht
  have h3 := Fpi_ge hB hP ht ht1
  have h4 := measure_Bad_le (m := m) ht (π / 2)
  set e : ℝ := Real.exp (-1 / (8 * t)) with hedef
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  -- `N⁴ e ≤ 1`
  have hNexp : N = Real.exp L := by rw [hLdef, Real.exp_log hN0]
  have hE4 : N ^ 4 * e ≤ 1 := by
    rw [hNexp, hedef, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have : -1 / (8 * t) = -(100 * L) / 8 := by rw [htdef]; field_simp
    rw [this]; push_cast; linarith
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hE : N ^ 3 * e ≤ N⁻¹ := by
    have h' : N ^ 3 * e = N ^ 4 * e / N := by field_simp
    rw [h', inv_eq_one_div]
    exact div_le_div_of_nonneg_right hE4 hN0.le
  have hbig : (10 ^ 8 : ℝ) * (m : ℝ) ^ 2 ≤ N := by
    have := pow_ge_nat hm
    rw [hNdef]; exact_mod_cast this
  have hX : L ^ 2 * N⁻¹ ≤ 1 / 10 ^ 8 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hN0]
    have : L ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hc : N⁻¹ ≤ 1 / 10 ^ 8 := by
    have : N⁻¹ ≤ L ^ 2 * N⁻¹ := by
      have : 1 ≤ L ^ 2 := by nlinarith
      have : 0 ≤ N⁻¹ := by positivity
      nlinarith
    linarith
  have hk16 : 16 / (3 * t ^ 2) = 16 / 3 * 10 ^ 4 * L ^ 2 := by
    rw [htdef]; field_simp; ring
  have hk64 : 64 / (3 * t ^ 2) = 64 / 3 * 10 ^ 4 * L ^ 2 := by
    rw [htdef]; field_simp; ring
  set Pb := (μG (Var m)).real (Bad m t (π / 2))
  have hT : 16 / (3 * t ^ 2) * (3 * N⁻¹ + (t ^ 2 * (2 * N⁻¹) + 4 * (N ^ 2) * Pb)) ≤
      16 / 10 ^ 4 + 11 / 10 ^ 4 + 86 / 10 ^ 4 := by
    have e1 : 16 / (3 * t ^ 2) * (3 * N⁻¹) = 16 * 10 ^ 4 * (L ^ 2 * N⁻¹) := by
      rw [hk16]; ring
    have e2 : 16 / (3 * t ^ 2) * (t ^ 2 * (2 * N⁻¹)) = 32 / 3 * N⁻¹ := by
      field_simp; norm_num
    have e3 : 16 / (3 * t ^ 2) * (4 * N ^ 2 * Pb) ≤ 256 / 3 * 10 ^ 4 * (L ^ 2 * N⁻¹) := by
      rw [hk16]
      have hPb : 4 * N ^ 2 * Pb ≤ 16 * (N ^ 3 * e) := by
        have : 4 * N ^ 2 * Pb ≤ 4 * N ^ 2 * (2 * N * (2 * e)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        linarith [show 4 * N ^ 2 * (2 * N * (2 * e)) = 16 * (N ^ 3 * e) by ring]
      have hL2 : 0 ≤ 16 / 3 * 10 ^ 4 * L ^ 2 := by positivity
      calc 16 / 3 * 10 ^ 4 * L ^ 2 * (4 * N ^ 2 * Pb)
          ≤ 16 / 3 * 10 ^ 4 * L ^ 2 * (16 * N⁻¹) :=
            mul_le_mul_of_nonneg_left (hPb.trans (by linarith)) hL2
        _ = _ := by ring
    rw [mul_add, mul_add, e1, e2]
    nlinarith
  have hT4 : 64 / (3 * t ^ 2) * N⁻¹ ≤ 22 / 10 ^ 4 := by
    rw [hk64]
    have : 64 / 3 * 10 ^ 4 * L ^ 2 * N⁻¹ = 64 / 3 * 10 ^ 4 * (L ^ 2 * N⁻¹) := by ring
    rw [this]; nlinarith
  by_contra hcon
  push_neg at hcon
  have hs1 : 1 ≤ √N := by rw [Real.one_le_sqrt]; exact hN1
  have hs0 : 0 < √N := by linarith
  have hK : Kc m A t ≤ 1 / 2 + 4 / 10 ^ 8 := by
    unfold Kc
    rw [← hNdef]
    have hts : 0 ≤ t * (√N)⁻¹ := by positivity
    have hts1 : t * (√N)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hs0]; linarith
    have hA4 : t * (√N)⁻¹ * (4 * A) ≤ 1 / 2 := by
      calc t * (√N)⁻¹ * (4 * A) ≤ t * (√N)⁻¹ * (50 * √N * L) :=
            mul_le_mul_of_nonneg_left (by linarith) hts
        _ = 50 * t * L := by field_simp
        _ = 1 / 2 := by rw [htdef]; field_simp; ring
    have hE' : t * (√N)⁻¹ * (N ^ 2 * (2 * N * (2 * e))) ≤ 4 / 10 ^ 8 := by
      have h0 : 0 ≤ N ^ 2 * (2 * N * (2 * e)) := by positivity
      calc t * (√N)⁻¹ * (N ^ 2 * (2 * N * (2 * e))) ≤ 1 * (N ^ 2 * (2 * N * (2 * e))) :=
            mul_le_mul_of_nonneg_right hts1 h0
        _ = 4 * (N ^ 3 * e) := by ring
        _ ≤ 4 / 10 ^ 8 := by linarith
    rw [mul_add]; linarith
  have hfin := h1.trans hK
  have : 1 / 3 - 16 / (3 * t ^ 2) * (3 * N⁻¹ + (t ^ 2 * (2 * N⁻¹) + 4 * (N ^ 2) * Pb)) -
      (-1 / 3 + 64 / (3 * t ^ 2) * N⁻¹) ≤ 1 / 2 + 4 / 10 ^ 8 := by
    linarith
  linarith


end XorFG.Gauss
end
