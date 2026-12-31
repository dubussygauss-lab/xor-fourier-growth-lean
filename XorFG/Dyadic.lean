import Mathlib

/-!
# Dyadic time-interval decomposition (Correia, *Fourier growth of XOR fibers*, Prop. 5.2)

Deterministic (pathwise) core of the proof of Proposition 5.2 (`prop:dyadic`, §5.2).
Time runs over `{1, …, T}` with `T = 2^ℓ`. A dyadic interval of depth `j < ℓ` and index
`c < 2^j` is `I = (l_I, h'_I] = (c·2^(ℓ-j), (c+1)·2^(ℓ-j)]`, with midpoint
`m_I = c·2^(ℓ-j) + 2^(ℓ-j-1)`, left half `(l_I, m_I]`, right half `(m_I, h'_I]`.

Main results (paper statement in each docstring):
* `biUnion_leftHalf_active`, `pairwiseDisjoint_leftHalf_active`, `card_activeAt_le_one'`,
  `card_active_le` : for `1 ≤ t ≤ T`, the left halves of the intervals whose right half contains
  `t` partition `{1, …, t-1}`, with at most one interval per depth and at most `ℓ` in all;
  `activeAt_eq` gives them explicitly through the binary digits of `t - 1`.
* `telescope` : `g_{t-1} = Σ_I (g_{m_I} - g_{l_I})` when `g 0 = 0`.
* `pathwise_cauchy_schwarz` (and `_clm`) : the first display in the proof of Prop. 5.2.
* `sum_norm_w_sq_le_grid` : `Σ_{I at depth j} ‖w_I‖²` is at most the square sum of `g` on the
  depth-`j` grid of half-interval endpoints.
* `pathwise_bound_grid` : the two combined, with the inner projected sums bounded per depth.
-/

open Finset

namespace XorFG.Dyadic

/-- `pre k s = ⌊s / 2^k⌋ · 2^k`: `s` with its lowest `k` binary digits cleared. -/
def pre (k s : ℕ) : ℕ := s / 2 ^ k * 2 ^ k

lemma pre_step (k s : ℕ) :
    pre k s = pre (k + 1) s + (if 2 ^ k ≤ s % 2 ^ (k + 1) then 2 ^ k else 0) := by
  unfold pre
  have hk : 0 < 2 ^ k := by positivity
  have hL : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  set q := s / 2 ^ (k + 1)
  set r := s % 2 ^ (k + 1)
  have hs : s = r + 2 ^ k * (2 * q) := by
    have h0 : 2 ^ (k + 1) * q + r = s := Nat.div_add_mod s _
    rw [hL] at h0; linarith
  have hr : r < 2 ^ k * 2 := hL ▸ Nat.mod_lt s (by positivity)
  have hdiv : s / 2 ^ k = r / 2 ^ k + 2 * q := by
    rw [hs, Nat.add_mul_div_left _ _ hk]
  rw [hdiv, hL]
  split_ifs with h
  · have : r / 2 ^ k = 1 := Nat.div_eq_of_lt_le (by simpa using h) (by omega)
    rw [this]; ring
  · have : r / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]; ring

lemma pre_succ_le (k s : ℕ) : pre (k + 1) s ≤ pre k s := by
  rw [pre_step k s]; omega

lemma pre_antitone (s : ℕ) : Antitone (fun k => pre k s) :=
  antitone_nat_of_succ_le (fun k => pre_succ_le k s)

lemma pre_zero (s : ℕ) : pre 0 s = s := by simp [pre]

lemma pre_of_lt {k s : ℕ} (hs : s < 2 ^ k) : pre k s = 0 := by
  simp [pre, Nat.div_eq_of_lt hs]


/-! ### Dyadic intervals -/

/-- Left endpoint `l_I = c·2^(ℓ-j)` of the dyadic interval of depth `j`, index `c`. -/
def lft (ell j c : ℕ) : ℕ := c * 2 ^ (ell - j)
/-- Midpoint `m_I = c·2^(ℓ-j) + 2^(ℓ-j-1)`. -/
def mid (ell j c : ℕ) : ℕ := c * 2 ^ (ell - j) + 2 ^ (ell - j - 1)
/-- Right endpoint `h'_I = (c+1)·2^(ℓ-j)`. -/
def rgt (ell j c : ℕ) : ℕ := (c + 1) * 2 ^ (ell - j)

/-- The internal dyadic intervals of `(0, 2^ℓ]`: pairs `⟨j, c⟩` with depth `j < ℓ`
and index `c < 2^j`. -/
def intervals (ell : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range ell).sigma fun j => range (2 ^ j)

/-- Left half `(l_I, m_I]`. -/
def leftHalf (ell : ℕ) (I : Σ _ : ℕ, ℕ) : Finset ℕ := Ioc (lft ell I.1 I.2) (mid ell I.1 I.2)
/-- Right half `(m_I, h'_I]`. -/
def rightHalf (ell : ℕ) (I : Σ _ : ℕ, ℕ) : Finset ℕ := Ioc (mid ell I.1 I.2) (rgt ell I.1 I.2)

/-- Indices `c` of the depth-`j` intervals whose right half contains `t`. -/
def activeAt (ell t j : ℕ) : Finset ℕ :=
  (range (2 ^ j)).filter fun c => mid ell j c < t ∧ t ≤ rgt ell j c

/-- All internal dyadic intervals whose right half contains `t`. -/
def active (ell t : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range ell).sigma fun j => activeAt ell t j

lemma mem_active {ell t : ℕ} {I : Σ _ : ℕ, ℕ} :
    I ∈ active ell t ↔ I ∈ intervals ell ∧ t ∈ rightHalf ell I := by
  rcases I with ⟨j, c⟩
  simp [active, activeAt, intervals, rightHalf, and_assoc]

lemma rgt_le {ell j c : ℕ} (hj : j < ell) (hc : c < 2 ^ j) : rgt ell j c ≤ 2 ^ ell := by
  have h : 2 ^ ell = 2 ^ j * 2 ^ (ell - j) := by rw [← pow_add]; congr 1; omega
  rw [h, rgt]
  exact Nat.mul_le_mul_right _ hc

/-- Explicit description of the active interval at depth `j` (via the binary expansion of
`s = t - 1`): it exists iff binary digit `ℓ-j-1` of `s` is `1`, and then it is the
interval of index `⌊s / 2^(ℓ-j)⌋`. -/
lemma activeAt_eq {ell j s : ℕ} (hj : j < ell) (hs : s < 2 ^ ell) :
    activeAt ell (s + 1) j =
      if 2 ^ (ell - j - 1) ≤ s % 2 ^ (ell - j) then {s / 2 ^ (ell - j)} else ∅ := by
  obtain ⟨k, hk⟩ : ∃ k, ell - j = k + 1 := ⟨ell - j - 1, by omega⟩
  have hk' : ell - j - 1 = k := by omega
  have hpow : 2 ^ ell = 2 ^ j * 2 ^ (k + 1) := by rw [← pow_add]; congr 1; omega
  have hL : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  have hkpos : 0 < 2 ^ k := by positivity
  ext c
  simp only [activeAt, mid, rgt, mem_filter, mem_range, hk, Nat.add_sub_cancel]
  have h0 : 2 ^ (k + 1) * (s / 2 ^ (k + 1)) + s % 2 ^ (k + 1) = s := Nat.div_add_mod s _
  have hr : s % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt s (by positivity)
  constructor
  · rintro ⟨hc, h1, h2⟩
    have hq : s / 2 ^ (k + 1) = c :=
      Nat.div_eq_of_lt_le (by linarith) (by linarith)
    rw [hq] at h0
    rw [ite_eq_left (by nlinarith), mem_singleton, hq]
  · intro h
    split_ifs at h with hcond
    · rw [mem_singleton] at h
      subst h
      refine ⟨?_, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow]; exact hs
      · linarith
      · nlinarith
    · simp at h

lemma pre_of_active {ell j s : ℕ} (hj : j < ell)
    (h : 2 ^ (ell - j - 1) ≤ s % 2 ^ (ell - j)) :
    lft ell j (s / 2 ^ (ell - j)) = pre (ell - j) s ∧
      mid ell j (s / 2 ^ (ell - j)) = pre (ell - j - 1) s := by
  obtain ⟨k, hk⟩ : ∃ k, ell - j = k + 1 := ⟨ell - j - 1, by omega⟩
  have hk' : ell - j - 1 = k := by omega
  rw [hk', hk] at h ⊢
  refine ⟨by simp only [lft, pre, hk], ?_⟩
  rw [pre_step k s, ite_eq_left h]; simp only [mid, pre, hk, Nat.add_sub_cancel]

lemma pre_of_inactive {ell j s : ℕ} (hj : j < ell)
    (h : ¬ 2 ^ (ell - j - 1) ≤ s % 2 ^ (ell - j)) :
    pre (ell - j - 1) s = pre (ell - j) s := by
  obtain ⟨k, hk⟩ : ∃ k, ell - j = k + 1 := ⟨ell - j - 1, by omega⟩
  have hk' : ell - j - 1 = k := by omega
  rw [hk', hk] at h ⊢
  rw [pre_step k s, ite_eq_right h]; simp


/-! ### Chains of half-open intervals -/

lemma mem_chain {a : ℕ → ℕ} (ha : Antitone a) (x : ℕ) :
    ∀ n, (∃ k < n, x ∈ Ioc (a (k + 1)) (a k)) ↔ x ∈ Ioc (a n) (a 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a (n + 1) ≤ a n := ha (Nat.le_succ n)
    have h2 : a n ≤ a 0 := ha (Nat.zero_le n)
    constructor
    · rintro ⟨k, hk, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · have := ih.1 ⟨k, hk, hx⟩; simp only [mem_Ioc] at this ⊢; omega
      · simp only [mem_Ioc] at hx ⊢; omega
    · intro hx
      by_cases hxn : a n < x
      · obtain ⟨k, hk, hk'⟩ := ih.2 (by simp only [mem_Ioc] at hx ⊢; omega)
        exact ⟨k, Nat.lt_succ_of_lt hk, hk'⟩
      · exact ⟨n, Nat.lt_succ_self n, by simp only [mem_Ioc] at hx ⊢; omega⟩

lemma disjoint_chain {a : ℕ → ℕ} (ha : Antitone a) {k k' : ℕ} (hkk : k ≠ k') :
    Disjoint (Ioc (a (k + 1)) (a k)) (Ioc (a (k' + 1)) (a k')) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [mem_Ioc] at hx hx'
  rcases Nat.lt_or_gt_of_ne hkk with h | h
  · have : a k' ≤ a (k + 1) := ha h
    omega
  · have : a k ≤ a (k' + 1) := ha h
    omega

/-! ### The active intervals at time `t = s + 1` -/

/-- The left halves of the active intervals at depth `j` make up the piece
`(pre (ℓ-j) s, pre (ℓ-j-1) s]` (empty when digit `ℓ-j-1` of `s` is `0`). -/
lemma mem_leftHalf_activeAt {ell j s x : ℕ} (hj : j < ell) (hs : s < 2 ^ ell) :
    (∃ c ∈ activeAt ell (s + 1) j, x ∈ Ioc (lft ell j c) (mid ell j c)) ↔
      x ∈ Ioc (pre (ell - j) s) (pre (ell - j - 1) s) := by
  rw [activeAt_eq hj hs]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := pre_of_active hj h
    simp [h1, h2]
  · rw [pre_of_inactive hj h]; simp

lemma leftHalf_of_mem_active {ell s : ℕ} (hs : s < 2 ^ ell) {I : Σ _ : ℕ, ℕ}
    (hI : I ∈ active ell (s + 1)) :
    leftHalf ell I = Ioc (pre (ell - I.1) s) (pre (ell - I.1 - 1) s) := by
  rcases I with ⟨j, c⟩
  simp only [active, mem_sigma, mem_range] at hI
  obtain ⟨hj, hc⟩ := hI
  rw [activeAt_eq hj hs] at hc
  split_ifs at hc with h
  · rw [mem_singleton] at hc
    subst hc
    obtain ⟨h1, h2⟩ := pre_of_active hj h
    simp [leftHalf, h1, h2]
  · simp at hc

lemma card_activeAt_le_one {ell j s : ℕ} (hj : j < ell) (hs : s < 2 ^ ell) :
    (activeAt ell (s + 1) j).card ≤ 1 := by
  rw [activeAt_eq hj hs]; split_ifs <;> simp

lemma eq_of_mem_active {ell s : ℕ} (hs : s < 2 ^ ell) {I I' : Σ _ : ℕ, ℕ}
    (hI : I ∈ active ell (s + 1)) (hI' : I' ∈ active ell (s + 1)) (h : I.1 = I'.1) :
    I = I' := by
  rcases I with ⟨j, c⟩
  rcases I' with ⟨j', c'⟩
  simp only at h
  subst h
  simp only [active, mem_sigma, mem_range] at hI hI'
  have := Finset.card_le_one.1 (card_activeAt_le_one hI.1 hs) c hI.2 c' hI'.2
  subst this; rfl

/-! ### Item 1: dyadic partition (proof of Prop. 5.2, first sentence) -/

/-- **Prop. 5.2 (proof), covering.** For `1 ≤ t ≤ T = 2^ℓ`, the left halves `(l_I, m_I]` of the
internal dyadic intervals `I` whose right half `(m_I, h'_I]` contains `t` cover exactly
`{1, …, t-1}`. -/
theorem biUnion_leftHalf_active {ell t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ 2 ^ ell) :
    (active ell t).biUnion (leftHalf ell) = Icc 1 (t - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs : s < 2 ^ ell := by omega
  ext x
  have key : x ∈ (active ell (s + 1)).biUnion (leftHalf ell) ↔
      ∃ j < ell, x ∈ Ioc (pre (ell - j) s) (pre (ell - j - 1) s) := by
    simp only [mem_biUnion, active, mem_sigma, mem_range]
    constructor
    · rintro ⟨⟨j, c⟩, ⟨hj, hc⟩, hx⟩
      exact ⟨j, hj, (mem_leftHalf_activeAt hj hs).1 ⟨c, hc, hx⟩⟩
    · rintro ⟨j, hj, hx⟩
      obtain ⟨c, hc, hx⟩ := (mem_leftHalf_activeAt hj hs).2 hx
      exact ⟨⟨j, c⟩, ⟨hj, hc⟩, hx⟩
  rw [key]
  have reindex : (∃ j < ell, x ∈ Ioc (pre (ell - j) s) (pre (ell - j - 1) s)) ↔
      ∃ k < ell, x ∈ Ioc (pre (k + 1) s) (pre k s) := by
    constructor
    · rintro ⟨j, hj, hx⟩
      refine ⟨ell - j - 1, by omega, ?_⟩
      rwa [show ell - j - 1 + 1 = ell - j by omega]
    · rintro ⟨k, hk, hx⟩
      refine ⟨ell - 1 - k, by omega, ?_⟩
      rwa [show ell - (ell - 1 - k) - 1 = k by omega,
        show ell - (ell - 1 - k) = k + 1 by omega]
  rw [reindex, mem_chain (pre_antitone s) x ell, pre_zero, pre_of_lt hs]
  simp only [mem_Ioc, mem_Icc]
  omega

/-- **Prop. 5.2 (proof), disjointness.** The left halves of the active intervals are
pairwise disjoint. -/
theorem pairwiseDisjoint_leftHalf_active {ell t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ 2 ^ ell) :
    (↑(active ell t) : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint (leftHalf ell) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs : s < 2 ^ ell := by omega
  intro I hI I' hI' hne
  rw [Finset.mem_coe] at hI hI'
  have hdep : I.1 ≠ I'.1 := fun h => hne (eq_of_mem_active hs hI hI' h)
  have hjI : I.1 < ell := (mem_sigma.1 hI).1 |> mem_range.1
  have hjI' : I'.1 < ell := (mem_sigma.1 hI').1 |> mem_range.1
  show Disjoint (leftHalf ell I) (leftHalf ell I')
  rw [leftHalf_of_mem_active hs hI, leftHalf_of_mem_active hs hI']
  have h := disjoint_chain (pre_antitone s) (k := ell - I.1 - 1) (k' := ell - I'.1 - 1)
    (by omega)
  rwa [show ell - I.1 - 1 + 1 = ell - I.1 by omega,
    show ell - I'.1 - 1 + 1 = ell - I'.1 by omega] at h

/-- **Prop. 5.2 (proof), one piece per depth.** -/
theorem card_activeAt_le_one' {ell t j : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ 2 ^ ell) (hj : j < ell) :
    (activeAt ell t j).card ≤ 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  exact card_activeAt_le_one hj (by omega)

/-- **Prop. 5.2 (proof), at most `ℓ` pieces.** -/
theorem card_active_le {ell t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ 2 ^ ell) :
    (active ell t).card ≤ ell := by
  rw [active, card_sigma]
  calc ∑ j ∈ range ell, (activeAt ell t j).card ≤ ∑ _j ∈ range ell, 1 :=
        sum_le_sum fun j hj => card_activeAt_le_one' ht1 ht (mem_range.1 hj)
    _ = ell := by simp

/-! ### Item 2: telescoping -/

lemma sum_activeAt_telescope {E : Type*} [AddCommGroup E] (g : ℕ → E) {ell j s : ℕ}
    (hj : j < ell) (hs : s < 2 ^ ell) :
    ∑ c ∈ activeAt ell (s + 1) j, (g (mid ell j c) - g (lft ell j c)) =
      g (pre (ell - j - 1) s) - g (pre (ell - j) s) := by
  rw [activeAt_eq hj hs]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := pre_of_active hj h
    simp [h1, h2]
  · rw [pre_of_inactive hj h]; simp

/-- **Prop. 5.2 (proof), telescoping:** `g_{t-1} = Σ_{I : m_I < t ≤ h'_I} (g_{m_I} - g_{l_I})`
whenever `g 0 = 0` and `1 ≤ t ≤ 2^ℓ`. -/
theorem telescope {E : Type*} [AddCommGroup E] (g : ℕ → E) (hg0 : g 0 = 0) {ell t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ 2 ^ ell) :
    g (t - 1) = ∑ I ∈ active ell t, (g (mid ell I.1 I.2) - g (lft ell I.1 I.2)) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs : s < 2 ^ ell := by omega
  rw [active, sum_sigma]
  rw [sum_congr rfl fun j hj => sum_activeAt_telescope g (mem_range.1 hj) hs]
  have := Finset.sum_range_reflect (fun k => g (pre k s) - g (pre (k + 1) s)) ell
  rw [sum_range_sub' (fun k => g (pre k s)) ell, pre_zero, pre_of_lt hs, hg0] at this
  rw [sub_zero] at this
  rw [Nat.add_sub_cancel, ← this]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  simp only [show ell - 1 - j = ell - j - 1 by omega, show ell - j - 1 + 1 = ell - j by omega]


/-! ### Item 3: pathwise Cauchy–Schwarz bound -/

section CauchySchwarz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `w_I = g_{m_I} - g_{l_I}`. -/
def w (g : ℕ → E) (ell : ℕ) (I : Σ _ : ℕ, ℕ) : E := g (mid ell I.1 I.2) - g (lft ell I.1 I.2)

/-- `θ_I = w_I / ‖w_I‖`; since `‖0‖⁻¹ = 0` in Lean, `θ_I = 0` when `w_I = 0`, which is the
paper's convention. -/
noncomputable def θ (g : ℕ → E) (ell : ℕ) (I : Σ _ : ℕ, ℕ) : E := ‖w g ell I‖⁻¹ • w g ell I

lemma norm_mul_inner_normalize (x : F) (D0 : E →ₗ[ℝ] F) (v : E) :
    ‖v‖ * inner ℝ x (D0 (‖v‖⁻¹ • v)) = inner ℝ x (D0 v) := by
  rw [map_smul, real_inner_smul_right, ← mul_assoc]
  by_cases hv : v = 0
  · simp [hv]
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_mul]

/-- **Prop. 5.2, first display of the proof (pathwise, no probability).** For `T = 2^ℓ`,
`g 0 = 0` and any linear `D₀`,
`Σ_{t=1}^T ⟪Δh_t, D₀ g_{t-1}⟫² ≤ ℓ Σ_{j<ℓ} Σ_{c<2^j} ‖w_I‖² Σ_{m_I < t ≤ h'_I} ⟪Δh_t, D₀ θ_I⟫²`,
where `I = ⟨j, c⟩` and `Δh_t = h t - h (t-1)`. -/
theorem pathwise_cauchy_schwarz (ell : ℕ) (g : ℕ → E) (h : ℕ → F) (hg0 : g 0 = 0)
    (D0 : E →ₗ[ℝ] F) :
    ∑ t ∈ Icc 1 (2 ^ ell), (inner ℝ (h t - h (t - 1)) (D0 (g (t - 1)))) ^ 2 ≤
      ell * ∑ j ∈ range ell, ∑ c ∈ range (2 ^ j),
        ‖w g ell ⟨j, c⟩‖ ^ 2 * ∑ t ∈ Ioc (mid ell j c) (rgt ell j c),
          (inner ℝ (h t - h (t - 1)) (D0 (θ g ell ⟨j, c⟩))) ^ 2 := by
  set X : ℕ → (Σ _ : ℕ, ℕ) → ℝ := fun t I => inner ℝ (h t - h (t - 1)) (D0 (θ g ell I))
    with hX
  have step : ∀ t ∈ Icc 1 (2 ^ ell), (inner ℝ (h t - h (t - 1)) (D0 (g (t - 1)))) ^ 2 ≤
      ell * ∑ I ∈ active ell t, ‖w g ell I‖ ^ 2 * X t I ^ 2 := by
    intro t ht
    rw [mem_Icc] at ht
    rw [telescope g hg0 ht.1 ht.2, map_sum, inner_sum]
    have hterm : ∀ I ∈ active ell t,
        inner ℝ (h t - h (t - 1)) (D0 (g (mid ell I.1 I.2) - g (lft ell I.1 I.2))) =
          ‖w g ell I‖ * X t I := fun I _ => (norm_mul_inner_normalize _ D0 _).symm
    rw [sum_congr rfl hterm]
    calc (∑ I ∈ active ell t, ‖w g ell I‖ * X t I) ^ 2
        ≤ ((active ell t).card : ℝ) * ∑ I ∈ active ell t, (‖w g ell I‖ * X t I) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (ell : ℝ) * ∑ I ∈ active ell t, (‖w g ell I‖ * X t I) ^ 2 := by
          have hc : ((active ell t).card : ℝ) ≤ ell := by exact_mod_cast card_active_le ht.1 ht.2
          exact mul_le_mul_of_nonneg_right hc (sum_nonneg fun I _ => sq_nonneg _)
      _ = ell * ∑ I ∈ active ell t, ‖w g ell I‖ ^ 2 * X t I ^ 2 := by simp_rw [mul_pow]
  calc _ ≤ ∑ t ∈ Icc 1 (2 ^ ell), ell * ∑ I ∈ active ell t, ‖w g ell I‖ ^ 2 * X t I ^ 2 :=
        sum_le_sum step
    _ = ell * ∑ I ∈ intervals ell, ∑ t ∈ rightHalf ell I, ‖w g ell I‖ ^ 2 * X t I ^ 2 := by
        rw [← mul_sum]
        congr 1
        refine sum_comm' fun t I => ?_
        rw [mem_active]
        rcases I with ⟨j, c⟩
        simp only [intervals, mem_sigma, mem_range, rightHalf, mem_Ioc, mem_Icc]
        constructor
        · rintro ⟨-, hI, ht⟩; exact ⟨ht, hI⟩
        · rintro ⟨ht, hI⟩
          exact ⟨⟨by omega, ht.2.trans (rgt_le hI.1 hI.2)⟩, hI, ht⟩
    _ = _ := by
        rw [intervals, sum_sigma]
        simp_rw [mul_sum]
        rfl

/-- Same bound for a continuous linear `D₀` (e.g. a fixed diagonal sign matrix). -/
theorem pathwise_cauchy_schwarz_clm (ell : ℕ) (g : ℕ → E) (h : ℕ → F) (hg0 : g 0 = 0)
    (D0 : E →L[ℝ] F) :
    ∑ t ∈ Icc 1 (2 ^ ell), (inner ℝ (h t - h (t - 1)) (D0 (g (t - 1)))) ^ 2 ≤
      ell * ∑ j ∈ range ell, ∑ c ∈ range (2 ^ j),
        ‖w g ell ⟨j, c⟩‖ ^ 2 * ∑ t ∈ Ioc (mid ell j c) (rgt ell j c),
          (inner ℝ (h t - h (t - 1)) (D0 (θ g ell ⟨j, c⟩))) ^ 2 :=
  pathwise_cauchy_schwarz ell g h hg0 D0.toLinearMap

/-! ### Item 4: the `w_I` are disjoint increments on the coarse grid -/

lemma sum_even_le {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ∑ c ∈ range n, f (2 * c) ≤ ∑ i ∈ range (2 * n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ]
    linarith [hf (2 * n + 1)]

omit [NormedSpace ℝ E] in
/-- At depth `j`, with grid step `δ = 2^(ℓ-j-1)`, `w_I` for `I = ⟨j, c⟩` is the increment of
`g` over the grid cell `(2c·δ, (2c+1)·δ]`. -/
lemma w_eq_grid (g : ℕ → E) {ell j : ℕ} (hj : j < ell) (c : ℕ) :
    w g ell ⟨j, c⟩ =
      g ((2 * c + 1) * 2 ^ (ell - j - 1)) - g ((2 * c) * 2 ^ (ell - j - 1)) := by
  have h2 : 2 ^ (ell - j) = 2 * 2 ^ (ell - j - 1) := by
    rw [← pow_succ']; congr 1; omega
  simp only [w, mid, lft, h2]
  congr 2 <;> ring

omit [NormedSpace ℝ E] in
/-- **Prop. 5.2 (proof), coarse-grid bound.** For each depth `j < ℓ`,
`Σ_{I at depth j} ‖w_I‖² ≤ Σ_{i < 2^(j+1)} ‖g_{(i+1)δ} - g_{iδ}‖²` with `δ = 2^(ℓ-j-1)`:
the square sum of `g` on the grid `{0, δ, 2δ, …, 2^ℓ}` of half-interval endpoints at depth `j`
(the `w_I` are its even-numbered increments). -/
theorem sum_norm_w_sq_le_grid (g : ℕ → E) {ell j : ℕ} (hj : j < ell) :
    ∑ c ∈ range (2 ^ j), ‖w g ell ⟨j, c⟩‖ ^ 2 ≤
      ∑ i ∈ range (2 ^ (j + 1)),
        ‖g ((i + 1) * 2 ^ (ell - j - 1)) - g (i * 2 ^ (ell - j - 1))‖ ^ 2 := by
  simp_rw [w_eq_grid g hj]
  rw [pow_succ']
  exact sum_even_le (f := fun i => ‖g ((i + 1) * 2 ^ (ell - j - 1)) - g (i * 2 ^ (ell - j - 1))‖ ^ 2)
    (fun i => sq_nonneg _) (2 ^ j)

/-! ### Combination used in the proof of Prop. 5.2 -/

/-- **Prop. 5.2 (proof), deterministic chain.** If at each depth `j` every inner projected
square sum `Σ_{m_I < t ≤ h'_I} ⟪Δh_t, D₀ θ_I⟫²` is at most `M j`, then
`Σ_t ⟪Δh_t, D₀ g_{t-1}⟫² ≤ ℓ Σ_{j<ℓ} Q_g^{(j)} · M j`, where `Q_g^{(j)}` is the square sum of
`g` on the depth-`j` grid of half-interval endpoints. -/
theorem pathwise_bound_grid (ell : ℕ) (g : ℕ → E) (h : ℕ → F) (hg0 : g 0 = 0)
    (D0 : E →ₗ[ℝ] F) (M : ℕ → ℝ)
    (hM : ∀ j < ell, ∀ c < 2 ^ j, ∑ t ∈ Ioc (mid ell j c) (rgt ell j c),
      (inner ℝ (h t - h (t - 1)) (D0 (θ g ell ⟨j, c⟩))) ^ 2 ≤ M j) :
    ∑ t ∈ Icc 1 (2 ^ ell), (inner ℝ (h t - h (t - 1)) (D0 (g (t - 1)))) ^ 2 ≤
      ell * ∑ j ∈ range ell,
        (∑ i ∈ range (2 ^ (j + 1)),
          ‖g ((i + 1) * 2 ^ (ell - j - 1)) - g (i * 2 ^ (ell - j - 1))‖ ^ 2) * M j := by
  refine (pathwise_cauchy_schwarz ell g h hg0 D0).trans ?_
  gcongr with j hj
  have hj := mem_range.1 hj
  have hM0 : 0 ≤ M j := (sum_nonneg fun _ _ => sq_nonneg _).trans (hM j hj 0 (by positivity))
  calc ∑ c ∈ range (2 ^ j), ‖w g ell ⟨j, c⟩‖ ^ 2 *
        ∑ t ∈ Ioc (mid ell j c) (rgt ell j c),
          (inner ℝ (h t - h (t - 1)) (D0 (θ g ell ⟨j, c⟩))) ^ 2
      ≤ ∑ c ∈ range (2 ^ j), ‖w g ell ⟨j, c⟩‖ ^ 2 * M j := by
        gcongr with c hc
        exact hM j hj c (mem_range.1 hc)
    _ = (∑ c ∈ range (2 ^ j), ‖w g ell ⟨j, c⟩‖ ^ 2) * M j := by rw [sum_mul]
    _ ≤ _ := by gcongr; exact sum_norm_w_sq_le_grid g hj

end CauchySchwarz

end XorFG.Dyadic

#print axioms XorFG.Dyadic.biUnion_leftHalf_active
#print axioms XorFG.Dyadic.pairwiseDisjoint_leftHalf_active
#print axioms XorFG.Dyadic.card_activeAt_le_one'
#print axioms XorFG.Dyadic.card_active_le
#print axioms XorFG.Dyadic.telescope
#print axioms XorFG.Dyadic.pathwise_cauchy_schwarz
#print axioms XorFG.Dyadic.pathwise_cauchy_schwarz_clm
#print axioms XorFG.Dyadic.sum_norm_w_sq_le_grid
#print axioms XorFG.Dyadic.pathwise_bound_grid
