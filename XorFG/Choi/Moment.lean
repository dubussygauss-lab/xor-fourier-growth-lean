import XorFG.Choi.Cumulant

/-!
# Choi, Sections 5.1–5.2: the formal cell functional, identity (22), and the regrouping

Blueprint section 4.5. Source: K. Choi, Zenodo 10.5281/zenodo.25145088, Section 5 (p. 10–11).

* `mixture_uniform`, `fn_corr`, `sum_rho`, `W_ge_one`: the mixture over the cells is uniform.
* `formal_vanish`, `formalPow_vanish`: eq. (22).
* `regroup`, `regroup_empty`: the regrouping of `E(P_S^p)` by marked positions (Section 5.2).
  The proof works with part-sets (`PSet` of `Cumulant.lean`) on `Fin p × S`:
  `pair_marked_decomp` splits a pair of partitions along its marked set, `FMsum_transport`
  moves the fully marked part to partitions of the subtype `M`.
* `card_finpartition_le`, `card_marked_sets`: the counting `t^{2t}` and `r^t`.
* `phiSec_le` holds as stated. `phiSec_local` and `phiSec_unmarked` are false as stated
  (`phiSec_local_not`, `phiSec_unmarked_not`); the corrected factor `phiSecL` satisfies
  `phiSecL_local`, `phiSecL_le`, `phiSecL_unmarked`, and `regroupL`, `regroupL_empty`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

variable {n : ℕ}

/-! ## 1. The mixture over the cells is uniform -/

section Mixture

variable {ι : Type} [Fintype ι]

lemma sum_rind_mul (A B : Finset (Cube n)) (g : Omega n → ℝ) :
    ∑ ω, rind A B ω * g ω = ∑ ω ∈ A ×ˢ B, g ω := by
  simp only [rind, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext ω
  simp [mem_product]

lemma sum_coef_sum (P : FracPart n ι) (c : ι → ℝ) (g : Omega n → ℝ) :
    ∑ j, c j * ∑ ω ∈ P.A j ×ˢ P.B j, g ω = ∑ ω, (∑ j, c j * rind (P.A j) (P.B j) ω) * g ω := by
  simp_rw [← sum_rind_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma card_rect_pos (P : FracPart n ι) (j : ι) : (0 : ℝ) < ((P.A j).card : ℝ) * (P.B j).card := by
  have h2 : (0 : ℝ) < (P.A j).card := by exact_mod_cast (P.A_ne j).card_pos
  have h3 : (0 : ℝ) < (P.B j).card := by exact_mod_cast (P.B_ne j).card_pos
  positivity

lemma four_pow (n : ℕ) : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
  rw [← mul_pow]; norm_num

lemma rho_mul_avgOn (P : FracPart n ι) (j : ι) (g : Omega n → ℝ) :
    P.rho j * avgOn (P.A j ×ˢ P.B j) g = P.w j * (∑ ω ∈ P.A j ×ˢ P.B j, g ω) / 4 ^ n := by
  have h := card_rect_pos P j
  unfold FracPart.rho avgOn
  rw [card_product]
  push_cast
  field_simp
  rw [div_eq_iff h.ne']
  ring

theorem mixture_uniform (P : FracPart n ι) (g : Omega n → ℝ) :
    ∑ j, P.rho j * avgOn (P.A j ×ˢ P.B j) g = avgOn univ g := by
  calc ∑ j, P.rho j * avgOn (P.A j ×ˢ P.B j) g
      = ∑ j, P.w j * (∑ ω ∈ P.A j ×ˢ P.B j, g ω) / 4 ^ n :=
        Finset.sum_congr rfl fun j _ => rho_mul_avgOn P j g
    _ = (∑ j, P.w j * ∑ ω ∈ P.A j ×ˢ P.B j, g ω) / 4 ^ n := by rw [Finset.sum_div]
    _ = (∑ ω, g ω) / 4 ^ n := by rw [sum_coef_sum]; simp [P.cover]
    _ = avgOn univ g := by rw [avgOn, card_omega, four_pow]

lemma avgOn_one {α : Type*} {S : Finset α} (hS : S.Nonempty) : avgOn S (fun _ => (1 : ℝ)) = 1 := by
  have : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [avgOn, Finset.sum_const, nsmul_eq_mul, mul_one, div_self this.ne']

theorem sum_rho (P : FracPart n ι) : ∑ j, P.rho j = 1 := by
  have h := mixture_uniform P (fun _ => 1)
  rw [avgOn_one univ_nonempty] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [avgOn_one ((P.A_ne j).product (P.B_ne j)), mul_one]

lemma rind_le_one (A B : Finset (Cube n)) (ω : Omega n) : rind A B ω ≤ 1 := by
  unfold rind; split_ifs <;> norm_num

theorem W_ge_one (P : FracPart n ι) : 1 ≤ P.W := by
  have h := P.cover (fun _ => true, fun _ => true)
  rw [← h, FracPart.W]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (P.w_nonneg j) (rind_le_one _ _ _)

theorem fn_corr (P : FracPart n ι) (g : Omega n → ℝ) :
    ∑ j, P.rho j * P.a j * avgOn (P.A j ×ˢ P.B j) g = E (unif2 n) (fun ω => P.fn ω * g ω) := by
  calc ∑ j, P.rho j * P.a j * avgOn (P.A j ×ˢ P.B j) g
      = ∑ j, P.w j * P.a j * (∑ ω ∈ P.A j ×ˢ P.B j, g ω) / 4 ^ n :=
        Finset.sum_congr rfl fun j _ => by
          rw [mul_comm (P.rho j), mul_assoc, rho_mul_avgOn]; ring
    _ = (∑ j, P.w j * P.a j * ∑ ω ∈ P.A j ×ˢ P.B j, g ω) / 4 ^ n := by rw [Finset.sum_div]
    _ = (∑ ω, P.fn ω * g ω) / 4 ^ n := by rw [sum_coef_sum]; rfl
    _ = E (unif2 n) (fun ω => P.fn ω * g ω) := by
        rw [E_unif2, vavg, card_omega, four_pow, smul_eq_mul, div_eq_inv_mul]

end Mixture

/-! ## 0. Definitions of blueprint section 4.5 -/

section MomentDefs

def formalPow (A B : Finset (Cube n)) {k : ℕ} (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    (S : Finset (Fin k)) (fix : Fin k → Fin n) (p : ℕ) : ℝ :=
  ∑ I ∈ Fintype.piFinset (fun _ : Fin p => secTuples Bk S fix),
    (∏ b, e (I b)) * (fmomOn A (fun q : Fin p × S => I q.1 q.2) * fmomOn B (fun q : Fin p × S => I q.1 q.2))

def colOf {p k : ℕ} {S : Finset (Fin k)} (M : Finset (Fin p × S)) : M → Fin p := fun q => q.1.1

open Classical in
def phiSec (A B : Finset (Cube n)) {k : ℕ} (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    (S : Finset (Fin k)) (fix : Fin k → Fin n) {p : ℕ} (M : Finset (Fin p × S)) (b : Fin p)
    (t : M → Fin n) : ℝ :=
  if ∀ q : M, t q ∈ Bk.blk q.1.2 then
    secScore A B Bk e ((S.attach.filter (fun a => ((b, a) : Fin p × S) ∉ M)).map
        (Function.Embedding.subtype _))
      (fun a => if h : a ∈ S then
        (if hm : ((b, ⟨a, h⟩) : Fin p × S) ∈ M then t ⟨(b, ⟨a, h⟩), hm⟩ else fix a) else fix a)
  else 0


end MomentDefs

/-! ## 2. Identity (22) -/

section Vanish

variable {ι : Type} [Fintype ι]

lemma avgOn_mul_avgOn {α β : Type*} (A : Finset α) (B : Finset β) (f : α → ℝ) (g : β → ℝ) :
    avgOn A f * avgOn B g = avgOn (A ×ˢ B) (fun ω => f ω.1 * g ω.2) := by
  unfold avgOn
  rw [Finset.sum_product, card_product, div_mul_div_comm, Finset.sum_mul_sum]
  push_cast
  rfl

lemma sum_chi_eq_zero {T : Finset (Fin n)} (hT : T.Nonempty) : ∑ x, chi T x = 0 := by
  have h := avg_chi_mul_chi T ∅
  rw [ite_eq_right hT.ne_empty, avg_eq] at h
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have : ∑ x, chi T x * chi ∅ x = ∑ x, chi T x := by simp [chi]
  rw [← this]
  exact (div_eq_zero_iff.1 h).resolve_right h2

theorem formal_vanish (P : FracPart n ι) {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (t : γ → Fin n) : ∑ j, P.rho j * (fmomOn (P.A j) t * fmomOn (P.B j) t) = 0 := by
  by_cases ht : Function.Injective t
  · have hT : (univ.image t).Nonempty := univ_nonempty.image t
    simp only [fmomOn, ite_eq_left ht, mo]
    simp_rw [avgOn_mul_avgOn]
    rw [mixture_uniform, avgOn, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_chi_eq_zero hT, zero_mul, zero_div]
  · simp [fmomOn, ite_eq_right ht]

theorem formalPow_vanish (P : FracPart n ι) {k : ℕ} (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    {S : Finset (Fin k)} (hS : S.Nonempty) (fix : Fin k → Fin n) {p : ℕ} (hp : 1 ≤ p) :
    ∑ j, P.rho j * formalPow (P.A j) (P.B j) Bk e S fix p = 0 := by
  obtain ⟨a, ha⟩ := hS
  have : Nonempty (Fin p × S) := ⟨(⟨0, hp⟩, ⟨a, ha⟩)⟩
  unfold formalPow
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun I _ => ?_
  have := formal_vanish P (fun q : Fin p × S => I q.1 q.2)
  calc ∑ j, P.rho j * ((∏ b, e (I b)) * (fmomOn (P.A j) (fun q : Fin p × S => I q.1 q.2) *
        fmomOn (P.B j) (fun q : Fin p × S => I q.1 q.2)))
      = (∏ b, e (I b)) * ∑ j, P.rho j * (fmomOn (P.A j) (fun q : Fin p × S => I q.1 q.2) *
        fmomOn (P.B j) (fun q : Fin p × S => I q.1 q.2)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [this, mul_zero]

end Vanish

/-! ## 3. Part-set combinatorics: splitting, marked sets, copy-local part-sets

Everything here is stated for part-sets `Q ∈ PSet P` (Cumulant's `IsPS`), on positions `γ`. -/

section PartSplit

variable {γ : Type*} [DecidableEq γ]

open Classical in
/-- Splitting a partition of `U₁ ∪ U₂` whose parts lie on one side. -/
theorem sum_PSet_split {M : Type*} [AddCommMonoid M] {U1 U2 : Finset γ} (hd : Disjoint U1 U2)
    (F : Finset (Finset γ) → M) :
    ∑ Q ∈ (PSet (U1 ∪ U2)).filter (fun Q => ∀ B ∈ Q, B ⊆ U1 ∨ B ⊆ U2), F Q =
      ∑ Q1 ∈ PSet U1, ∑ Q2 ∈ PSet U2, F (Q1 ∪ Q2) := by
  rw [← Finset.sum_product' (f := fun Q1 Q2 => F (Q1 ∪ Q2))]
  symm
  refine Finset.sum_nbij' (fun x => x.1 ∪ x.2) (fun Q => (Q.filter (· ⊆ U1), Q.filter (· ⊆ U2)))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨Q1, Q2⟩ hx
    rw [mem_product, mem_PSet, mem_PSet] at hx
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hx
    rw [mem_filter, mem_PSet]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro B hB
      rcases mem_union.1 hB with h | h
      · exact (a1 B h).trans subset_union_left
      · exact (b1 B h).trans subset_union_right
    · intro a ha
      rcases mem_union.1 ha with h | h
      · obtain ⟨B, hB, haB⟩ := a2 a h; exact ⟨B, mem_union_left _ hB, haB⟩
      · obtain ⟨B, hB, haB⟩ := b2 a h; exact ⟨B, mem_union_right _ hB, haB⟩
    · intro B hB B' hB' a haB haB'
      rcases mem_union.1 hB with h | h <;> rcases mem_union.1 hB' with h' | h'
      · exact a3 B h B' h' a haB haB'
      · exact absurd (b1 B' h' haB') (disjoint_left.1 hd (a1 B h haB))
      · exact absurd (a1 B' h' haB') (disjoint_left.1 hd.symm (b1 B h haB))
      · exact b3 B h B' h' a haB haB'
    · intro h
      rcases mem_union.1 h with h | h
      · exact a4 h
      · exact b4 h
    · intro B hB
      rcases mem_union.1 hB with h | h
      · exact Or.inl (a1 B h)
      · exact Or.inr (b1 B h)
  · intro Q hQ
    rw [mem_filter, mem_PSet] at hQ
    obtain ⟨⟨h1, h2, h3, h4⟩, hs⟩ := hQ
    rw [mem_product, mem_PSet, mem_PSet]
    refine ⟨⟨fun B hB => (mem_filter.1 hB).2, fun a ha => ?_, fun B hB B' hB' a h h' =>
      h3 B (mem_filter.1 hB).1 B' (mem_filter.1 hB').1 a h h', fun h => h4 (mem_filter.1 h).1⟩,
      ⟨fun B hB => (mem_filter.1 hB).2, fun a ha => ?_, fun B hB B' hB' a h h' =>
      h3 B (mem_filter.1 hB).1 B' (mem_filter.1 hB').1 a h h', fun h => h4 (mem_filter.1 h).1⟩⟩
    · obtain ⟨B, hB, haB⟩ := h2 a (mem_union_left _ ha)
      rcases hs B hB with h | h
      · exact ⟨B, mem_filter.2 ⟨hB, h⟩, haB⟩
      · exact absurd (h haB) (disjoint_left.1 hd ha)
    · obtain ⟨B, hB, haB⟩ := h2 a (mem_union_right _ ha)
      rcases hs B hB with h | h
      · exact absurd (h haB) (disjoint_left.1 hd.symm ha)
      · exact ⟨B, mem_filter.2 ⟨hB, h⟩, haB⟩
  · rintro ⟨Q1, Q2⟩ hx
    rw [mem_product, mem_PSet, mem_PSet] at hx
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hx
    have hne : ∀ B : Finset γ, B ⊆ U1 → B ⊆ U2 → B = ∅ := fun B h1 h2 =>
      eq_empty_of_forall_notMem fun a ha => disjoint_left.1 hd (h1 ha) (h2 ha)
    simp only [Prod.mk.injEq]
    constructor
    · ext B
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hB⟩
        · exact h
        · exact absurd (hne B hB (b1 B h) ▸ h) b4
      · intro h; exact ⟨Or.inl h, a1 B h⟩
    · ext B
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hB⟩
        · exact absurd (hne B (a1 B h) hB ▸ h) a4
        · exact h
      · intro h; exact ⟨Or.inr h, b1 B h⟩
  · intro Q hQ
    rw [mem_filter] at hQ
    ext B
    simp only [mem_union, mem_filter]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro h
      rcases hQ.2 B h with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩

/-- `sum_PSet_split` for any decidability instance of the splitting predicate. -/
theorem sum_PSet_split' {M : Type*} [AddCommMonoid M] {U1 U2 : Finset γ} (hd : Disjoint U1 U2)
    {P : Finset (Finset γ) → Prop} [DecidablePred P]
    (hP : ∀ Q, P Q ↔ ∀ B ∈ Q, B ⊆ U1 ∨ B ⊆ U2) (F : Finset (Finset γ) → M) :
    ∑ Q ∈ (PSet (U1 ∪ U2)).filter P, F Q = ∑ Q1 ∈ PSet U1, ∑ Q2 ∈ PSet U2, F (Q1 ∪ Q2) := by
  classical
  have : (PSet (U1 ∪ U2)).filter P =
      (PSet (U1 ∪ U2)).filter (fun Q => ∀ B ∈ Q, B ⊆ U1 ∨ B ⊆ U2) := by
    ext Q; simp only [mem_filter, hP]
  rw [this]
  convert sum_PSet_split hd F

theorem disjoint_PS {U1 U2 : Finset γ} (hd : Disjoint U1 U2) {Q1 Q2 : Finset (Finset γ)}
    (h1 : IsPS U1 Q1) (h2 : IsPS U2 Q2) : Disjoint Q1 Q2 := by
  rw [disjoint_left]
  intro B hB1 hB2
  have : B = ∅ := eq_empty_of_forall_notMem fun a ha =>
    disjoint_left.1 hd (h1.1 B hB1 ha) (h2.1 B hB2 ha)
  exact h1.2.2.2 (this ▸ hB1)

lemma sum_filter_of_imp {α M : Type*} [AddCommMonoid M] {s : Finset α} {P P' : α → Prop}
    [DecidablePred P] [DecidablePred P'] (h : ∀ x ∈ s, P x → P' x) (f : α → M) :
    ∑ x ∈ s.filter P, f x = ∑ x ∈ s.filter P', if P x then f x else 0 := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hp : P x
  · rw [ite_eq_left (h x hx hp), ite_eq_left hp]
  · rw [ite_eq_right hp]; split_ifs <;> rfl

end PartSplit

section Marked

variable {γ : Type*} [Fintype γ] [DecidableEq γ] {p : ℕ}

/-- Two positions lie in a common part of `Q` or of `R`. -/
def link (Q R : Finset (Finset γ)) (q q' : γ) : Prop :=
  (∃ B ∈ Q, q ∈ B ∧ q' ∈ B) ∨ (∃ B ∈ R, q ∈ B ∧ q' ∈ B)

/-- Connectivity in the position graph of two part-sets. -/
def conn (Q R : Finset (Finset γ)) : γ → γ → Prop := Relation.ReflTransGen (link Q R)

/-- `q` is marked: its component contains a position of another colour. -/
def IsMk (col : γ → Fin p) (Q R : Finset (Finset γ)) (q : γ) : Prop :=
  ∃ q', conn Q R q q' ∧ col q' ≠ col q

open Classical in
/-- The marked set. -/
def mkSet (col : γ → Fin p) (Q R : Finset (Finset γ)) : Finset γ := univ.filter (IsMk col Q R)

/-- Every position of `M` is marked (fully marked on `M`). -/
def FMs (col : γ → Fin p) (M : Finset γ) (Q R : Finset (Finset γ)) : Prop :=
  ∀ q ∈ M, IsMk col Q R q

/-- Every part is inside one colour class. -/
def CLQ (col : γ → Fin p) (Q : Finset (Finset γ)) : Prop :=
  ∀ B ∈ Q, ∀ q ∈ B, ∀ q' ∈ B, col q = col q'

lemma link_symm {Q R : Finset (Finset γ)} {q q' : γ} (h : link Q R q q') : link Q R q' q := by
  rcases h with ⟨B, hB, h1, h2⟩ | ⟨B, hB, h1, h2⟩
  · exact Or.inl ⟨B, hB, h2, h1⟩
  · exact Or.inr ⟨B, hB, h2, h1⟩

lemma conn_symm {Q R : Finset (Finset γ)} {q q' : γ} (h : conn Q R q q') : conn Q R q' q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hl ih => exact Relation.ReflTransGen.head (link_symm hl) ih

lemma conn_mono {Q R Q' R' : Finset (Finset γ)} (hQ : Q ⊆ Q') (hR : R ⊆ R') {q q' : γ}
    (h : conn Q R q q') : conn Q' R' q q' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hl ih =>
    rcases hl with ⟨B, hB, h1, h2⟩ | ⟨B, hB, h1, h2⟩
    · exact ih.tail (Or.inl ⟨B, hQ hB, h1, h2⟩)
    · exact ih.tail (Or.inr ⟨B, hR hB, h1, h2⟩)

lemma IsMk_of_conn {col : γ → Fin p} {Q R : Finset (Finset γ)} {q q' : γ} (h : conn Q R q q')
    (hm : IsMk col Q R q') : IsMk col Q R q := by
  obtain ⟨q'', h'', hc⟩ := hm
  by_cases hq : col q' = col q
  · exact ⟨q'', h.trans h'', hq ▸ hc⟩
  · exact ⟨q', h, hq⟩

/-- Connectivity from a set `X` in a glued pair only uses the parts on `X`. -/
lemma conn_glue {X : Finset γ} {Q1 R1 Q2 R2 : Finset (Finset γ)} (hQ1 : ∀ B ∈ Q1, B ⊆ X)
    (hR1 : ∀ B ∈ R1, B ⊆ X) (hQ2 : ∀ B ∈ Q2, Disjoint B X) (hR2 : ∀ B ∈ R2, Disjoint B X)
    {q q' : γ} (hq : q ∈ X) (h : conn (Q1 ∪ Q2) (R1 ∪ R2) q q') : conn Q1 R1 q q' := by
  suffices conn Q1 R1 q q' ∧ q' ∈ X from this.1
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hq⟩
  | tail _ hl ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rcases hl with ⟨B, hB, h1, h2⟩ | ⟨B, hB, h1, h2⟩
    · rcases mem_union.1 hB with hB | hB
      · exact ⟨ih1.tail (Or.inl ⟨B, hB, h1, h2⟩), hQ1 B hB h2⟩
      · exact absurd ih2 (disjoint_left.1 (hQ2 B hB) h1)
    · rcases mem_union.1 hB with hB | hB
      · exact ⟨ih1.tail (Or.inr ⟨B, hB, h1, h2⟩), hR1 B hB h2⟩
      · exact absurd ih2 (disjoint_left.1 (hR2 B hB) h1)

lemma conn_col {col : γ → Fin p} {Q R : Finset (Finset γ)} (hQ : CLQ col Q) (hR : CLQ col R)
    {q q' : γ} (h : conn Q R q q') : col q' = col q := by
  induction h with
  | refl => rfl
  | tail _ hl ih =>
    rcases hl with ⟨B, hB, h1, h2⟩ | ⟨B, hB, h1, h2⟩
    · rw [← ih]; exact (hQ B hB _ h1 _ h2).symm
    · rw [← ih]; exact (hR B hB _ h1 _ h2).symm

lemma mem_mkSet {col : γ → Fin p} {Q R : Finset (Finset γ)} {q : γ} :
    q ∈ mkSet col Q R ↔ IsMk col Q R q := by
  classical
  simp [mkSet]

/-- Gluing a fully marked pair on `M` with a copy-local pair on `Mᶜ` gives marked set `M`,
and conversely. -/
theorem mkSet_glue {col : γ → Fin p} {M : Finset γ} {Q1 R1 Q2 R2 : Finset (Finset γ)}
    (hQ1 : IsPS M Q1) (hR1 : IsPS M R1) (hQ2 : IsPS Mᶜ Q2) (hR2 : IsPS Mᶜ R2) :
    mkSet col (Q1 ∪ Q2) (R1 ∪ R2) = M ↔ FMs col M Q1 R1 ∧ CLQ col Q2 ∧ CLQ col R2 := by
  have dQ2 : ∀ B ∈ Q2, Disjoint B M := fun B hB =>
    disjoint_of_subset_left (hQ2.1 B hB) disjoint_compl_left
  have dR2 : ∀ B ∈ R2, Disjoint B M := fun B hB =>
    disjoint_of_subset_left (hR2.1 B hB) disjoint_compl_left
  have dQ1 : ∀ B ∈ Q1, Disjoint B Mᶜ := fun B hB =>
    disjoint_of_subset_left (hQ1.1 B hB) disjoint_compl_right
  have dR1 : ∀ B ∈ R1, Disjoint B Mᶜ := fun B hB =>
    disjoint_of_subset_left (hR1.1 B hB) disjoint_compl_right
  constructor
  · intro h
    refine ⟨fun q hq => ?_, ?_, ?_⟩
    · have : q ∈ mkSet col (Q1 ∪ Q2) (R1 ∪ R2) := h ▸ hq
      obtain ⟨q', hc, hcol⟩ := mem_mkSet.1 this
      exact ⟨q', conn_glue hQ1.1 hR1.1 dQ2 dR2 hq hc, hcol⟩
    · intro B hB q hq q' hq'
      by_contra hne
      have hm : IsMk col (Q1 ∪ Q2) (R1 ∪ R2) q :=
        ⟨q', Relation.ReflTransGen.single (Or.inl ⟨B, mem_union_right _ hB, hq, hq'⟩), Ne.symm hne⟩
      have : q ∈ M := h ▸ mem_mkSet.2 hm
      exact (mem_compl.1 (hQ2.1 B hB hq)) this
    · intro B hB q hq q' hq'
      by_contra hne
      have hm : IsMk col (Q1 ∪ Q2) (R1 ∪ R2) q :=
        ⟨q', Relation.ReflTransGen.single (Or.inr ⟨B, mem_union_right _ hB, hq, hq'⟩), Ne.symm hne⟩
      have : q ∈ M := h ▸ mem_mkSet.2 hm
      exact (mem_compl.1 (hR2.1 B hB hq)) this
  · rintro ⟨hfm, hc2, hd2⟩
    ext q
    rw [mem_mkSet]
    constructor
    · rintro ⟨q', hc, hcol⟩
      by_contra hq
      have hq' : q ∈ Mᶜ := mem_compl.2 hq
      have hc' : conn (Q2 ∪ Q1) (R2 ∪ R1) q q' := by rwa [union_comm Q2, union_comm R2]
      have := conn_glue hQ2.1 hR2.1 dQ1 dR1 hq' hc'
      exact hcol (conn_col hc2 hd2 this)
    · intro hq
      obtain ⟨q', hc, hcol⟩ := hfm q hq
      exact ⟨q', conn_mono subset_union_left subset_union_left hc, hcol⟩

/-- A part whose positions are all linked lies inside the marked set or outside it. -/
lemma linked_split {col : γ → Fin p} {Q R : Finset (Finset γ)} {B : Finset γ}
    (hB : ∀ q ∈ B, ∀ q' ∈ B, link Q R q q') :
    B ⊆ mkSet col Q R ∨ B ⊆ (mkSet col Q R)ᶜ := by
  by_cases h : ∃ q ∈ B, IsMk col Q R q
  · obtain ⟨q0, hq0, hm⟩ := h
    left
    intro q hq
    exact mem_mkSet.2 (IsMk_of_conn (Relation.ReflTransGen.single (hB q hq q0 hq0)) hm)
  · right
    intro q hq
    rw [mem_compl, mem_mkSet]
    exact fun hm => h ⟨q, hq, hm⟩

lemma splits_left {col : γ → Fin p} {Q R : Finset (Finset γ)} :
    ∀ B ∈ Q, B ⊆ mkSet col Q R ∨ B ⊆ (mkSet col Q R)ᶜ := fun B hB =>
  linked_split fun _ hq _ hq' => Or.inl ⟨B, hB, hq, hq'⟩

lemma splits_right {col : γ → Fin p} {Q R : Finset (Finset γ)} :
    ∀ B ∈ R, B ⊆ mkSet col Q R ∨ B ⊆ (mkSet col Q R)ᶜ := fun B hB =>
  linked_split fun _ hq _ hq' => Or.inr ⟨B, hB, hq, hq'⟩

end Marked

/-! ## 4. Decomposition of a pair of partitions by its marked set -/

section Decomp

variable {γ : Type*} [Fintype γ] [DecidableEq γ] {p : ℕ}

open Classical

lemma CLQ_union {col : γ → Fin p} {Q1 Q2 : Finset (Finset γ)} :
    CLQ col (Q1 ∪ Q2) ↔ CLQ col Q1 ∧ CLQ col Q2 := by
  constructor
  · intro h
    exact ⟨fun B hB => h B (mem_union_left _ hB), fun B hB => h B (mem_union_right _ hB)⟩
  · rintro ⟨h1, h2⟩ B hB
    rcases mem_union.1 hB with hB | hB
    exacts [h1 B hB, h2 B hB]

/-- Copy-local partitions of `U` are products of partitions of the colour classes. -/
theorem sum_CL (col : γ → Fin p) (U : Finset γ) (g : Finset γ → ℝ) :
    ∑ Q ∈ (PSet U).filter (CLQ col), ∏ B ∈ Q, g B =
      ∏ b : Fin p, ∑ Q ∈ PSet (U.filter (fun q => col q = b)), ∏ B ∈ Q, g B := by
  have key : ∀ T : Finset (Fin p),
      ∑ Q ∈ (PSet (U.filter (fun q => col q ∈ T))).filter (CLQ col), ∏ B ∈ Q, g B =
        ∏ b ∈ T, ∑ Q ∈ PSet (U.filter (fun q => col q = b)), ∏ B ∈ Q, g B := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : U.filter (fun q => col q ∈ (∅ : Finset (Fin p))) = ∅ := by simp
      have h1 : ({∅} : Finset (Finset (Finset γ))).filter (CLQ col) = {∅} := by
        rw [filter_singleton, ite_eq_left]
        intro B hB; simp at hB
      rw [h0, PSet_empty, prod_empty, h1, sum_singleton, prod_empty]
    | insert b T hb ih =>
      have hU : U.filter (fun q => col q ∈ insert b T) =
          U.filter (fun q => col q = b) ∪ U.filter (fun q => col q ∈ T) := by
        ext q; simp only [mem_filter, mem_insert, mem_union]; tauto
      have hd : Disjoint (U.filter (fun q => col q = b)) (U.filter (fun q => col q ∈ T)) := by
        rw [disjoint_filter]; intro q _ h1 h2; exact hb (h1 ▸ h2)
      rw [hU, prod_insert hb, ← ih]
      rw [sum_filter_of_imp (P' := fun Q => ∀ B ∈ Q, B ⊆ U.filter (fun q => col q = b) ∨
        B ⊆ U.filter (fun q => col q ∈ T)), sum_PSet_split' hd (fun _ => Iff.rfl)]
      · rw [Finset.sum_mul_sum]
        refine sum_congr rfl fun Q1 hQ1 => ?_
        rw [sum_filter]
        refine sum_congr rfl fun Q2 hQ2 => ?_
        rw [mem_PSet] at hQ1 hQ2
        have h1 : CLQ col Q1 := by
          intro B hB q hq q' hq'
          rw [(mem_filter.1 (hQ1.1 B hB hq)).2, (mem_filter.1 (hQ1.1 B hB hq')).2]
        rw [prod_union (disjoint_PS hd hQ1 hQ2)]
        by_cases h2 : CLQ col Q2
        · rw [ite_eq_left (CLQ_union.2 ⟨h1, h2⟩), ite_eq_left h2]
        · rw [ite_eq_right (fun h => h2 (CLQ_union.1 h).2), ite_eq_right h2]
      · intro Q hQ hcl B hB
        rw [mem_PSet] at hQ
        obtain ⟨q0, hq0⟩ := ne_empty_iff_nonempty.1 (fun h => hQ.2.2.2 (h ▸ hB))
        have hBU := hQ.1 B hB
        have hU' : ∀ q ∈ B, q ∈ U := fun q hq => by
          rcases mem_union.1 (hBU hq) with h | h
          exacts [(mem_filter.1 h).1, (mem_filter.1 h).1]
        by_cases hc : col q0 = b
        · left; intro q hq
          exact mem_filter.2 ⟨hU' q hq, (hcl B hB q hq q0 hq0).trans hc⟩
        · right; intro q hq
          refine mem_filter.2 ⟨hU' q hq, ?_⟩
          rw [hcl B hB q hq q0 hq0]
          rcases mem_union.1 (hBU hq0) with h | h
          · exact absurd (mem_filter.1 h).2 hc
          · exact (mem_filter.1 h).2
  have h := key univ
  rwa [show U.filter (fun q => col q ∈ (univ : Finset (Fin p))) = U from by simp] at h

/-- The fibre over a marked set `M` factors: fully marked pairs on `M` times copy-local pairs on
`Mᶜ`. -/
theorem fiber_eq (col : γ → Fin p) (gA gB : Finset γ → ℝ) (M : Finset γ) :
    ∑ x ∈ (PSet (univ : Finset γ) ×ˢ PSet (univ : Finset γ)).filter
        (fun x => mkSet col x.1 x.2 = M), (∏ B ∈ x.1, gA B) * ∏ C ∈ x.2, gB C =
      (∑ x ∈ (PSet M ×ˢ PSet M).filter (fun x => FMs col M x.1 x.2),
          (∏ B ∈ x.1, gA B) * ∏ C ∈ x.2, gB C) *
        ((∑ Q ∈ (PSet Mᶜ).filter (CLQ col), ∏ B ∈ Q, gA B) *
          ∑ R ∈ (PSet Mᶜ).filter (CLQ col), ∏ C ∈ R, gB C) := by
  have hd : Disjoint M Mᶜ := disjoint_compl_right
  have hu : M ∪ Mᶜ = univ := union_compl M
  calc ∑ x ∈ (PSet (univ : Finset γ) ×ˢ PSet (univ : Finset γ)).filter
        (fun x => mkSet col x.1 x.2 = M), (∏ B ∈ x.1, gA B) * ∏ C ∈ x.2, gB C
      = ∑ Q ∈ (PSet (M ∪ Mᶜ)).filter (fun Q => ∀ B ∈ Q, B ⊆ M ∨ B ⊆ Mᶜ),
          ∑ R ∈ (PSet (M ∪ Mᶜ)).filter (fun Q => ∀ B ∈ Q, B ⊆ M ∨ B ⊆ Mᶜ),
            if mkSet col Q R = M then (∏ B ∈ Q, gA B) * ∏ C ∈ R, gB C else 0 := by
        rw [sum_filter, sum_product, hu, sum_filter]
        refine sum_congr rfl fun Q _ => ?_
        by_cases hQ : ∀ B ∈ Q, B ⊆ M ∨ B ⊆ Mᶜ
        · rw [ite_eq_left hQ, sum_filter]
          refine sum_congr rfl fun R _ => ?_
          by_cases hR : ∀ B ∈ R, B ⊆ M ∨ B ⊆ Mᶜ
          · rw [ite_eq_left hR]
          · rw [ite_eq_right hR, ite_eq_right]
            intro hm; exact hR (hm ▸ splits_right)
        · rw [ite_eq_right hQ]
          refine sum_eq_zero fun R _ => ite_eq_right ?_
          intro hm; exact hQ (hm ▸ splits_left)
    _ = ∑ Q1 ∈ PSet M, ∑ Q2 ∈ PSet Mᶜ, ∑ R1 ∈ PSet M, ∑ R2 ∈ PSet Mᶜ,
          if mkSet col (Q1 ∪ Q2) (R1 ∪ R2) = M then
            (∏ B ∈ Q1 ∪ Q2, gA B) * ∏ C ∈ R1 ∪ R2, gB C else 0 := by
        rw [sum_PSet_split' hd (fun _ => Iff.rfl)]
        refine sum_congr rfl fun Q1 _ => sum_congr rfl fun Q2 _ => ?_
        rw [sum_PSet_split' hd (fun _ => Iff.rfl)]
    _ = ∑ Q1 ∈ PSet M, ∑ Q2 ∈ PSet Mᶜ, ∑ R1 ∈ PSet M, ∑ R2 ∈ PSet Mᶜ,
          if FMs col M Q1 R1 ∧ CLQ col Q2 ∧ CLQ col R2 then
            ((∏ B ∈ Q1, gA B) * ∏ C ∈ R1, gB C) * ((∏ B ∈ Q2, gA B) * ∏ C ∈ R2, gB C)
          else 0 := by
        refine sum_congr rfl fun Q1 hQ1 => sum_congr rfl fun Q2 hQ2 =>
          sum_congr rfl fun R1 hR1 => sum_congr rfl fun R2 hR2 => ?_
        rw [mem_PSet] at hQ1 hQ2 hR1 hR2
        rw [prod_union (disjoint_PS hd hQ1 hQ2), prod_union (disjoint_PS hd hR1 hR2)]
        by_cases h : FMs col M Q1 R1 ∧ CLQ col Q2 ∧ CLQ col R2
        · rw [ite_eq_left ((mkSet_glue hQ1 hR1 hQ2 hR2).2 h), ite_eq_left h]; ring
        · rw [ite_eq_right (fun h' => h ((mkSet_glue hQ1 hR1 hQ2 hR2).1 h')), ite_eq_right h]
    _ = _ := by
        rw [sum_filter, sum_product, sum_filter, sum_filter,
          Finset.sum_mul_sum (s := (PSet Mᶜ)) (t := PSet Mᶜ), Finset.sum_mul]
        refine sum_congr rfl fun Q1 _ => ?_
        rw [Finset.sum_comm (s := PSet Mᶜ) (t := PSet M), Finset.sum_mul_sum]
        refine sum_congr rfl fun R1 _ => sum_congr rfl fun Q2 _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun R2 _ => ?_
        by_cases h1 : FMs col M Q1 R1 <;> by_cases h2 : CLQ col Q2 <;> by_cases h3 : CLQ col R2 <;>
          simp [h1, h2, h3]

/-- **Marked-set decomposition** of a product of two partition sums. -/
theorem pair_marked_decomp (col : γ → Fin p) (gA gB : Finset γ → ℝ) :
    (∑ Q ∈ PSet (univ : Finset γ), ∏ B ∈ Q, gA B) * (∑ R ∈ PSet (univ : Finset γ), ∏ C ∈ R, gB C) =
      ∑ M : Finset γ, (∑ x ∈ (PSet M ×ˢ PSet M).filter (fun x => FMs col M x.1 x.2),
          (∏ B ∈ x.1, gA B) * ∏ C ∈ x.2, gB C) *
        ∏ b : Fin p, ((∑ Q ∈ PSet (Mᶜ.filter (fun q => col q = b)), ∏ B ∈ Q, gA B) *
          ∑ R ∈ PSet (Mᶜ.filter (fun q => col q = b)), ∏ C ∈ R, gB C) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product' (f := fun Q R => (∏ B ∈ Q, gA B) * ∏ C ∈ R, gB C),
    ← Finset.sum_fiberwise (PSet (univ : Finset γ) ×ˢ PSet (univ : Finset γ))
      (fun x => mkSet col x.1 x.2)]
  refine sum_congr rfl fun M _ => ?_
  rw [fiber_eq, sum_CL, sum_CL, ← prod_mul_distrib]

end Decomp

/-! ## 5. Moments of sets of positions, and transport to subtypes -/

section MomS

open MvPowerSeries

variable {γ : Type*} [DecidableEq γ]

/-- The cumulant of the labels of a set of positions. -/
def cumL (S : Finset (Cube n)) (τ : γ → Fin n) (B : Finset γ) : ℝ := cum S (B.toList.map τ)

/-- The formal moment of a set of positions, written as a partition sum (eq. (21)). -/
def momS (S : Finset (Cube n)) (τ : γ → Fin n) (P : Finset γ) : ℝ :=
  ∑ Q ∈ PSet P, ∏ B ∈ Q, cumL S τ B

theorem momS_eq_cc {S : Finset (Cube n)} (hS : S.Nonempty) (τ : γ → Fin n) (P : Finset γ) :
    momS S τ P = constantCoeff (dSet τ P (Tser S)) := by
  have hT : constantCoeff (Tser S) ≠ 0 := by rw [constantCoeff_Tser hS]; exact one_ne_zero
  rw [dSet_FdB τ hT, map_mul, constantCoeff_Tser hS, one_mul, map_sum, momS]
  refine sum_congr rfl fun Q _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun B _ => ?_
  rw [constantCoeff_ellS]; rfl

theorem fmomOn_eq_momS {S : Finset (Cube n)} (hS : S.Nonempty) [Fintype γ] (τ : γ → Fin n) :
    fmomOn S τ = momS S τ univ := by
  rw [momS_eq_cc hS, constantCoeff_dSet_Tser hS]

theorem momS_eq_mo {S : Finset (Cube n)} (hS : S.Nonempty) (τ : γ → Fin n) {P : Finset γ}
    (hinj : Set.InjOn τ P) : momS S τ P = mo S (P.image τ) := by
  rw [momS_eq_cc hS, dSet, fmom_list hS, ite_eq_left]
  · rw [List.toFinset_map, toList_toFinset]
  · exact List.Nodup.map_on (fun x hx y hy h =>
      hinj (mem_coe.2 (mem_toList.1 hx)) (mem_coe.2 (mem_toList.1 hy)) h) (nodup_toList P)

end MomS

section Transport

variable {γ : Type*} [Fintype γ] [DecidableEq γ] (M : Finset γ)

/-- Part-sets on the subtype `M`, read in `γ`. -/
def liftP (Q' : Finset (Finset M)) : Finset (Finset γ) :=
  Q'.image (fun B => B.map (Function.Embedding.subtype _))

/-- Part-sets on `M ⊆ γ`, read on the subtype. -/
def lowerP (Q : Finset (Finset γ)) : Finset (Finset M) := Q.image (fun B => B.subtype (· ∈ M))

variable {M}

lemma mem_map_subtype {B : Finset M} {x : γ} :
    x ∈ B.map (Function.Embedding.subtype _) ↔ ∃ h : x ∈ M, (⟨x, h⟩ : M) ∈ B := by
  simp only [mem_map, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
  · rintro ⟨h, hx⟩; exact ⟨_, hx, rfl⟩

lemma isPS_liftP {Q' : Finset (Finset M)} (h : IsPS (univ : Finset M) Q') : IsPS M (liftP M Q') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB x hx
    obtain ⟨B', -, rfl⟩ := mem_image.1 hB
    exact (mem_map_subtype.1 hx).1
  · intro a ha
    obtain ⟨B', hB', haB'⟩ := h2 ⟨a, ha⟩ (mem_univ _)
    exact ⟨_, mem_image_of_mem _ hB', mem_map_subtype.2 ⟨ha, haB'⟩⟩
  · intro B hB C hC a haB haC
    obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
    obtain ⟨C', hC', rfl⟩ := mem_image.1 hC
    obtain ⟨ha, haB'⟩ := mem_map_subtype.1 haB
    obtain ⟨_, haC'⟩ := mem_map_subtype.1 haC
    rw [h3 B' hB' C' hC' _ haB' haC']
  · intro h
    obtain ⟨B', hB', hB'e⟩ := mem_image.1 h
    exact h4 (map_eq_empty.1 hB'e ▸ hB')

lemma isPS_lowerP {Q : Finset (Finset γ)} (h : IsPS M Q) : IsPS (univ : Finset M) (lowerP M Q) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun _ _ => subset_univ _, ?_, ?_, ?_⟩
  · intro a _
    obtain ⟨B, hB, haB⟩ := h2 a.1 a.2
    exact ⟨_, mem_image_of_mem _ hB, mem_subtype.2 haB⟩
  · intro B hB C hC a haB haC
    obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
    obtain ⟨C', hC', rfl⟩ := mem_image.1 hC
    rw [h3 B' hB' C' hC' _ (mem_subtype.1 haB) (mem_subtype.1 haC)]
  · intro h
    obtain ⟨B, hB, hBe⟩ := mem_image.1 h
    obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.1 (fun h' => h4 (h' ▸ hB))
    have : (⟨a, h1 B hB ha⟩ : M) ∈ B.subtype (· ∈ M) := mem_subtype.2 ha
    rw [hBe] at this
    exact notMem_empty _ this

lemma liftP_lowerP {Q : Finset (Finset γ)} (h : IsPS M Q) : liftP M (lowerP M Q) = Q := by
  unfold liftP lowerP
  rw [image_image]
  conv_rhs => rw [← image_id (s := Q)]
  refine image_congr fun B hB => ?_
  exact subtype_map_of_mem (h.1 B hB)

lemma lowerP_liftP (Q' : Finset (Finset M)) : lowerP M (liftP M Q') = Q' := by
  unfold liftP lowerP
  rw [image_image]
  conv_rhs => rw [← image_id (s := Q')]
  refine image_congr fun B _ => ?_
  ext x
  simp [mem_subtype]

theorem sum_PSet_lift {β : Type*} [AddCommMonoid β] (F : Finset (Finset γ) → β) :
    ∑ Q' ∈ PSet (univ : Finset M), F (liftP M Q') = ∑ Q ∈ PSet M, F Q := by
  refine Finset.sum_nbij' (liftP M) (lowerP M) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro Q' hQ'; exact mem_PSet.2 (isPS_liftP (mem_PSet.1 hQ'))
  · intro Q hQ; exact mem_PSet.2 (isPS_lowerP (mem_PSet.1 hQ))
  · intro Q' _; exact lowerP_liftP Q'
  · intro Q hQ; exact liftP_lowerP (mem_PSet.1 hQ)

lemma prod_liftP {β : Type*} [CommMonoid β] (Q' : Finset (Finset M)) (f : Finset γ → β) :
    ∏ C ∈ liftP M Q', f C = ∏ C ∈ Q', f (C.map (Function.Embedding.subtype _)) :=
  prod_image fun _ _ _ _ h => map_injective _ h

lemma conn_liftP_of {Q' R' : Finset (Finset M)} (x : M) {z : γ}
    (h : conn (liftP M Q') (liftP M R') x.1 z) : ∃ w : M, w.1 = z ∧ conn Q' R' x w := by
  induction h with
  | refl => exact ⟨x, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hl ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    rcases hl with ⟨B, hB, h1, h2⟩ | ⟨B, hB, h1, h2⟩
    · obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
      obtain ⟨hz, hz'⟩ := mem_map_subtype.1 h2
      exact ⟨⟨_, hz⟩, rfl, hw.tail (Or.inl ⟨B', hB', (mem_map_subtype.1 h1).2, hz'⟩)⟩
    · obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
      obtain ⟨hz, hz'⟩ := mem_map_subtype.1 h2
      exact ⟨⟨_, hz⟩, rfl, hw.tail (Or.inr ⟨B', hB', (mem_map_subtype.1 h1).2, hz'⟩)⟩

lemma conn_liftP_iff {Q' R' : Finset (Finset M)} (x y : M) :
    conn (liftP M Q') (liftP M R') x.1 y.1 ↔ conn Q' R' x y := by
  constructor
  · intro h
    obtain ⟨w, hw, hc⟩ := conn_liftP_of x h
    rwa [Subtype.ext hw] at hc
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hl ih =>
      rcases hl with ⟨B, hB, h1, h2⟩ | ⟨B, hB, h1, h2⟩
      · exact ih.tail (Or.inl ⟨_, mem_image_of_mem _ hB, mem_map_of_mem _ h1, mem_map_of_mem _ h2⟩)
      · exact ih.tail (Or.inr ⟨_, mem_image_of_mem _ hB, mem_map_of_mem _ h1, mem_map_of_mem _ h2⟩)

lemma FMs_liftP_iff {p : ℕ} (col : γ → Fin p) (Q' R' : Finset (Finset M)) :
    FMs col M (liftP M Q') (liftP M R') ↔ ∀ q : M, ∃ q' : M, conn Q' R' q q' ∧ col q'.1 ≠ col q.1 := by
  constructor
  · intro h q
    obtain ⟨z, hz, hc⟩ := h q.1 q.2
    obtain ⟨w, rfl, hw⟩ := conn_liftP_of q hz
    exact ⟨w, hw, hc⟩
  · intro h q hq
    obtain ⟨q', hc, hcol⟩ := h ⟨q, hq⟩
    exact ⟨q'.1, (conn_liftP_iff ⟨q, hq⟩ q').2 hc, hcol⟩

end Transport

section FinpartConn

variable {δ : Type*} [Fintype δ] [DecidableEq δ]

theorem reachable_iff_conn (π σ : Finpartition (univ : Finset δ)) (x y : δ) :
    (posGraph π σ).Reachable x y ↔ conn π.parts σ.parts x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  have hl : ∀ a b, link π.parts σ.parts a b ↔ (π.part a = π.part b ∨ σ.part a = σ.part b) := by
    intro a b
    constructor
    · rintro (⟨B, hB, ha, hb⟩ | ⟨B, hB, ha, hb⟩)
      · exact Or.inl ((π.part_eq_of_mem hB ha).trans (π.part_eq_of_mem hB hb).symm)
      · exact Or.inr ((σ.part_eq_of_mem hB ha).trans (σ.part_eq_of_mem hB hb).symm)
    · rintro (h | h)
      · exact Or.inl ⟨π.part a, π.part_mem.2 (mem_univ a), π.mem_part (mem_univ a),
          h ▸ π.mem_part (mem_univ b)⟩
      · exact Or.inr ⟨σ.part a, σ.part_mem.2 (mem_univ a), σ.mem_part (mem_univ a),
          h ▸ σ.mem_part (mem_univ b)⟩
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih =>
      rw [posGraph, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with h | h
      · exact ih.tail ((hl _ _).2 h)
      · exact ih.tail (link_symm ((hl _ _).2 h))
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hlk ih =>
      by_cases hbc : b = c
      · rwa [← hbc]
      · refine ih.tail ?_
        rw [posGraph, SimpleGraph.fromRel_adj]
        exact ⟨hbc, Or.inl ((hl b c).1 hlk)⟩

theorem fullyMarked_iff {p : ℕ} (col : δ → Fin p) (π σ : Finpartition (univ : Finset δ)) :
    FullyMarked col π σ ↔ ∀ q, ∃ q', conn π.parts σ.parts q q' ∧ col q' ≠ col q := by
  unfold FullyMarked
  simp only [reachable_iff_conn]

end FinpartConn

/-! ## 6. The regrouping of Section 5.2 -/

section Regroup

variable {p k : ℕ}

open Classical in
/-- Transport of the fully-marked pair sum from partitions of the subtype `M` to part-sets of
`M ⊆ γ`. -/
theorem FMsum_transport {A B : Finset (Cube n)} (hA : A.Nonempty) (hB : B.Nonempty)
    {γ : Type*} [Fintype γ] [DecidableEq γ] (col : γ → Fin p) (M : Finset γ) (colM : M → Fin p)
    (hcol : ∀ q, colM q = col q.1) (τ : γ → Fin n) :
    ∑ πσ ∈ (univ : Finset (Finpartition (univ : Finset M) × Finpartition (univ : Finset M))).filter
        (fun πσ => FullyMarked colM πσ.1 πσ.2),
      (∏ C ∈ πσ.1.parts, cumT A (fun q : C => τ q.1.1)) * ∏ C ∈ πσ.2.parts, cumT B (fun q : C => τ q.1.1)
    = ∑ x ∈ (PSet M ×ˢ PSet M).filter (fun x => FMs col M x.1 x.2),
        (∏ C ∈ x.1, cumL A τ C) * ∏ C ∈ x.2, cumL B τ C := by
  have hcum : ∀ (S : Finset (Cube n)), S.Nonempty → ∀ C : Finset M,
      cumT S (fun q : C => τ q.1.1) = cumL S τ (C.map (Function.Embedding.subtype _)) := by
    intro S hS C
    refine (cumT_eq_cum hS C (fun x : M => τ x.1)).trans (cum_perm hS ?_)
    rw [show (fun x : M => τ x.1) = τ ∘ Subtype.val from rfl, ← List.map_map]
    refine List.Perm.map τ ?_
    rw [List.perm_ext_iff_of_nodup ((nodup_toList C).map Subtype.val_injective) (nodup_toList _)]
    intro a
    simp
  have hFM : ∀ π σ : Finpartition (univ : Finset M),
      FullyMarked colM π σ ↔ FMs col M (liftP M π.parts) (liftP M σ.parts) := by
    intro π σ
    rw [fullyMarked_iff, FMs_liftP_iff]
    simp only [hcol]
  let G : Finset (Finset γ) → Finset (Finset γ) → ℝ := fun Q R =>
    if FMs col M Q R then (∏ C ∈ Q, cumL A τ C) * ∏ C ∈ R, cumL B τ C else 0
  rw [sum_filter, ← univ_product_univ, sum_product]
  calc ∑ π : Finpartition (univ : Finset M), ∑ σ : Finpartition (univ : Finset M),
        (if FullyMarked colM (π, σ).1 (π, σ).2 then
          (∏ C ∈ (π, σ).1.parts, cumT A (fun q : C => τ q.1.1)) *
            ∏ C ∈ (π, σ).2.parts, cumT B (fun q : C => τ q.1.1) else 0)
      = ∑ π : Finpartition (univ : Finset M), ∑ σ : Finpartition (univ : Finset M),
          G (liftP M π.parts) (liftP M σ.parts) := by
        refine sum_congr rfl fun π _ => sum_congr rfl fun σ _ => ?_
        simp only [G]
        by_cases h : FullyMarked colM π σ
        · rw [ite_eq_left h, ite_eq_left ((hFM π σ).1 h), prod_liftP, prod_liftP]
          simp only [hcum A hA, hcum B hB]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hFM π σ).2 h'))]
    _ = ∑ Q' ∈ PSet (univ : Finset M), ∑ R' ∈ PSet (univ : Finset M),
          G (liftP M Q') (liftP M R') := by
        rw [sum_finpartition_eq (univ : Finset M)
          (fun Q' => ∑ σ : Finpartition (univ : Finset M), G (liftP M Q') (liftP M σ.parts))]
        exact sum_congr rfl fun Q' _ =>
          sum_finpartition_eq (univ : Finset M) (fun R' => G (liftP M Q') (liftP M R'))
    _ = ∑ Q ∈ PSet M, ∑ R ∈ PSet M, G Q R := by
        rw [← sum_PSet_lift (M := M) (fun Q => ∑ R ∈ PSet M, G Q R)]
        exact sum_congr rfl fun Q' _ => sum_PSet_lift (fun R => G (liftP M Q') R)
    _ = _ := by rw [sum_filter, sum_product]

end Regroup

section RegroupMain

variable {p k : ℕ}

open Classical in
/-- The active blocks of copy `b` that carry no marked position. -/
def Sb (S : Finset (Fin k)) (M : Finset (Fin p × S)) (b : Fin p) : Finset (Fin k) :=
  (S.attach.filter (fun a => ((b, a) : Fin p × S) ∉ M)).map (Function.Embedding.subtype _)

open Classical in
/-- The fixed indices of copy `b`: the marked labels on marked positions, `fix` elsewhere. -/
def fixb (S : Finset (Fin k)) (fix : Fin k → Fin n) (M : Finset (Fin p × S)) (t : M → Fin n)
    (b : Fin p) : Fin k → Fin n :=
  fun a => if h : a ∈ S then
    (if hm : ((b, ⟨a, h⟩) : Fin p × S) ∈ M then t ⟨(b, ⟨a, h⟩), hm⟩ else fix a) else fix a

open Classical in
theorem phiSec_eq (A B : Finset (Cube n)) (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    (S : Finset (Fin k)) (fix : Fin k → Fin n) (M : Finset (Fin p × S)) (b : Fin p)
    (t : M → Fin n) :
    phiSec A B Bk e S fix M b t = if ∀ q : M, t q ∈ Bk.blk q.1.2 then
      secScore A B Bk e (Sb S M b) (fixb S fix M t b) else 0 := rfl

theorem mem_secTuples {Bk : Blocks n k} {S : Finset (Fin k)} {fix : Fin k → Fin n}
    {i : Fin k → Fin n} :
    i ∈ secTuples Bk S fix ↔ ∀ a, (a ∈ S → i a ∈ Bk.blk a) ∧ (a ∉ S → i a = fix a) := by
  unfold secTuples
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun a => ?_
  by_cases h : a ∈ S <;> simp [h]

theorem mem_Sb {S : Finset (Fin k)} {M : Finset (Fin p × S)} {b : Fin p} {a : Fin k} :
    a ∈ Sb S M b ↔ ∃ h : a ∈ S, ((b, ⟨a, h⟩) : Fin p × S) ∉ M := by
  classical
  unfold Sb
  simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨a', ha', rfl⟩; exact ⟨a'.2, ha'⟩
  · rintro ⟨h, hm⟩; exact ⟨⟨a, h⟩, hm, rfl⟩

theorem momS_Ufil {A : Finset (Cube n)} (hA : A.Nonempty) {Bk : Blocks n k} {S : Finset (Fin k)}
    {fix : Fin k → Fin n} {I : Fin p → Fin k → Fin n} (hI : ∀ b, I b ∈ secTuples Bk S fix)
    (M : Finset (Fin p × S)) (b : Fin p) :
    momS A (fun q : Fin p × S => I q.1 q.2) (Mᶜ.filter (fun q => q.1 = b)) =
      mo A ((Sb S M b).image (I b)) := by
  rw [momS_eq_mo hA]
  · congr 1
    ext v
    simp only [mem_image, mem_filter, mem_compl, mem_Sb]
    constructor
    · rintro ⟨⟨b', a⟩, ⟨hM, hb'⟩, rfl⟩
      simp only at hb'
      subst hb'
      exact ⟨a.1, ⟨a.2, hM⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hM⟩, rfl⟩
      exact ⟨(b, ⟨a, ha⟩), ⟨hM, rfl⟩, rfl⟩
  · rintro ⟨b1, a1⟩ h1 ⟨b2, a2⟩ h2 h
    simp only [coe_filter, mem_compl] at h1 h2
    obtain ⟨-, h1b⟩ := h1
    obtain ⟨-, h2b⟩ := h2
    simp only at h h1b h2b
    rw [h1b, h2b] at h
    by_cases ha : a1 = a2
    · exact Prod.ext (h1b.trans h2b.symm) ha
    · exfalso
      have m1 := (mem_secTuples.1 (hI b) a1.1).1 a1.2
      have m2 := (mem_secTuples.1 (hI b) a2.1).1 a2.2
      rw [h] at m1
      exact disjoint_left.1 (Bk.disj a1.1 a2.1 (fun h' => ha (Subtype.ext h'))) m1 m2

theorem fiber_adm {Bk : Blocks n k} {S : Finset (Fin k)} {fix : Fin k → Fin n}
    {M : Finset (Fin p × S)} {t : M → Fin n} (hadm : ∀ q : M, t q ∈ Bk.blk q.1.2) :
    (Fintype.piFinset (fun _ : Fin p => secTuples Bk S fix)).filter
        (fun I => (fun q : M => I q.1.1 q.1.2) = t) =
      Fintype.piFinset (fun b => secTuples Bk (Sb S M b) (fixb S fix M t b)) := by
  classical
  ext I
  rw [mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
  simp only [mem_secTuples, mem_Sb]
  constructor
  · rintro ⟨hI, ht⟩ b a
    constructor
    · rintro ⟨h, _⟩; exact (hI b a).1 h
    · intro hn
      by_cases h : a ∈ S
      · have hm : ((b, ⟨a, h⟩) : Fin p × S) ∈ M := by
          by_contra hm; exact hn ⟨h, hm⟩
        simp only [fixb, h, hm, ↓reduceDIte]
        exact congrFun ht ⟨(b, ⟨a, h⟩), hm⟩
      · simp only [fixb, h, ↓reduceDIte]
        exact (hI b a).2 h
  · intro hJ
    refine ⟨fun b a => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · by_cases hm : ((b, ⟨a, h⟩) : Fin p × S) ∈ M
      · have := (hJ b a).2 (fun ⟨_, hm'⟩ => hm' hm)
        simp only [fixb, h, hm, ↓reduceDIte] at this
        rw [this]
        exact hadm ⟨(b, ⟨a, h⟩), hm⟩
      · exact (hJ b a).1 ⟨h, hm⟩
    · have := (hJ b a).2 (fun ⟨h', _⟩ => h h')
      simpa only [fixb, h, ↓reduceDIte] using this
    · funext q
      obtain ⟨⟨b, ⟨a, h⟩⟩, hm⟩ := q
      have := (hJ b a).2 (fun ⟨_, hm'⟩ => hm' hm)
      simpa only [fixb, h, hm, ↓reduceDIte] using this

theorem fiber_nadm {Bk : Blocks n k} {S : Finset (Fin k)} {fix : Fin k → Fin n}
    {M : Finset (Fin p × S)} {t : M → Fin n} (hn : ¬ ∀ q : M, t q ∈ Bk.blk q.1.2) :
    (Fintype.piFinset (fun _ : Fin p => secTuples Bk S fix)).filter
        (fun I => (fun q : M => I q.1.1 q.1.2) = t) = ∅ := by
  classical
  rw [filter_eq_empty_iff]
  intro I hI ht
  apply hn
  intro q
  rw [← ht]
  exact (mem_secTuples.1 (Fintype.mem_piFinset.1 hI q.1.1) q.1.2.1).1 q.1.2.2

end RegroupMain

section RegroupProof

variable {p k : ℕ}

open Classical in
theorem regroup_M {A B : Finset (Cube n)} (hA : A.Nonempty) (hB : B.Nonempty)
    (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ) (S : Finset (Fin k)) (fix : Fin k → Fin n)
    (M : Finset (Fin p × S)) :
    ∑ I ∈ Fintype.piFinset (fun _ : Fin p => secTuples Bk S fix),
      (∏ b, e (I b)) *
        ((∑ x ∈ (PSet M ×ˢ PSet M).filter (fun x => FMs (fun q : Fin p × S => q.1) M x.1 x.2),
          (∏ C ∈ x.1, cumL A (fun q : Fin p × S => I q.1 q.2) C) *
            ∏ C ∈ x.2, cumL B (fun q : Fin p × S => I q.1 q.2) C) *
        ∏ b, (momS A (fun q : Fin p × S => I q.1 q.2) (Mᶜ.filter (fun q => q.1 = b)) *
          momS B (fun q : Fin p × S => I q.1 q.2) (Mᶜ.filter (fun q => q.1 = b))))
    = ∑ t : M → Fin n, (∏ b, phiSec A B Bk e S fix M b t) *
        ∑ πσ ∈ (univ : Finset (Finpartition (univ : Finset M) × Finpartition (univ : Finset M))).filter
            (fun πσ => FullyMarked (colOf M) πσ.1 πσ.2),
          (∏ C ∈ πσ.1.parts, cumT A (fun q : C => t q)) * ∏ C ∈ πσ.2.parts, cumT B (fun q : C => t q) := by
  rw [← Finset.sum_fiberwise _ (fun I : Fin p → Fin k → Fin n => (fun q : M => I q.1.1 q.1.2))]
  refine sum_congr rfl fun t _ => ?_
  set FMP := ∑ πσ ∈ (univ : Finset (Finpartition (univ : Finset M) ×
      Finpartition (univ : Finset M))).filter (fun πσ => FullyMarked (colOf M) πσ.1 πσ.2),
      (∏ C ∈ πσ.1.parts, cumT A (fun q : C => t q)) * ∏ C ∈ πσ.2.parts, cumT B (fun q : C => t q)
    with hFMP
  have hF : ∀ I ∈ (Fintype.piFinset (fun _ : Fin p => secTuples Bk S fix)).filter
      (fun I : Fin p → Fin k → Fin n => (fun q : M => I q.1.1 q.1.2) = t),
      (∏ b, e (I b)) *
        ((∑ x ∈ (PSet M ×ˢ PSet M).filter (fun x => FMs (fun q : Fin p × S => q.1) M x.1 x.2),
          (∏ C ∈ x.1, cumL A (fun q : Fin p × S => I q.1 q.2) C) *
            ∏ C ∈ x.2, cumL B (fun q : Fin p × S => I q.1 q.2) C) *
        ∏ b, (momS A (fun q : Fin p × S => I q.1 q.2) (Mᶜ.filter (fun q => q.1 = b)) *
          momS B (fun q : Fin p × S => I q.1 q.2) (Mᶜ.filter (fun q => q.1 = b))))
      = FMP * ∏ b, (e (I b) * (mo A ((Sb S M b).image (I b)) * mo B ((Sb S M b).image (I b)))) := by
    intro I hI
    rw [mem_filter, Fintype.mem_piFinset] at hI
    obtain ⟨hI, rfl⟩ := hI
    rw [← FMsum_transport hA hB (fun q : Fin p × S => q.1) M (colOf M) (fun _ => rfl)
      (fun q : Fin p × S => I q.1 q.2)]
    simp only [momS_Ufil hA hI, momS_Ufil hB hI]
    simp only [prod_mul_distrib, hFMP]
    ring
  rw [sum_congr rfl hF, ← mul_sum]
  by_cases hadm : ∀ q : M, t q ∈ Bk.blk q.1.2
  · rw [fiber_adm hadm, ← prod_univ_sum (fun b => secTuples Bk (Sb S M b) (fixb S fix M t b))
      (fun b i => e i * (mo A ((Sb S M b).image i) * mo B ((Sb S M b).image i))), mul_comm]
    congr 1
    refine prod_congr rfl fun b _ => ?_
    rw [phiSec_eq, ite_eq_left hadm]
    rfl
  · rw [fiber_nadm hadm, sum_empty, mul_zero]
    obtain ⟨q, hq⟩ := not_forall.1 hadm
    rw [prod_eq_zero (mem_univ q.1.1), zero_mul]
    rw [phiSec_eq, ite_eq_right]
    intro h
    exact hq (h q)

set_option linter.unusedVariables false in
open Classical in
theorem regroup {A B : Finset (Cube n)} (hA : A.Nonempty) (hB : B.Nonempty) {k : ℕ}
    (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ) (S : Finset (Fin k)) (fix : Fin k → Fin n)
    (p : ℕ) :
    formalPow A B Bk e S fix p =
      ∑ M : Finset (Fin p × S),
        ∑ πσ ∈ (univ : Finset (Finpartition (univ : Finset M) × Finpartition (univ : Finset M))).filter
            (fun πσ => FullyMarked (colOf M) πσ.1 πσ.2),
          pairContr πσ.1 πσ.2 (fun C u => cumT A u) (fun C u => cumT B u)
            (phiSec A B Bk e S fix M) := by
  unfold formalPow
  have h1 : ∀ I : Fin p → Fin k → Fin n,
      fmomOn A (fun q : Fin p × S => I q.1 q.2) * fmomOn B (fun q : Fin p × S => I q.1 q.2) =
        ∑ M : Finset (Fin p × S),
          (∑ x ∈ (PSet M ×ˢ PSet M).filter (fun x => FMs (fun q : Fin p × S => q.1) M x.1 x.2),
            (∏ C ∈ x.1, cumL A (fun q : Fin p × S => I q.1 q.2) C) *
              ∏ C ∈ x.2, cumL B (fun q : Fin p × S => I q.1 q.2) C) *
          ∏ b, (momS A (fun q : Fin p × S => I q.1 q.2) (Mᶜ.filter (fun q => q.1 = b)) *
            momS B (fun q : Fin p × S => I q.1 q.2) (Mᶜ.filter (fun q => q.1 = b))) := by
    intro I
    rw [fmomOn_eq_momS hA, fmomOn_eq_momS hB]
    exact pair_marked_decomp (fun q : Fin p × S => q.1) _ _
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun M _ => ?_
  rw [regroup_M hA hB]
  unfold pairContr
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun πσ _ => ?_
  ring

end RegroupProof

/-! ## 7. The empty marked set, counting, and the section factors -/

section Rest

variable {p k : ℕ}

lemma parts_eq_empty_of_isEmpty {δ : Type*} [Fintype δ] [DecidableEq δ] [IsEmpty δ]
    (π : Finpartition (univ : Finset δ)) : π.parts = ∅ := by
  rw [Finpartition.parts_eq_empty_iff, univ_eq_empty, bot_eq_empty]

lemma Sb_empty (S : Finset (Fin k)) (b : Fin p) : Sb S (∅ : Finset (Fin p × S)) b = S := by
  ext a
  rw [mem_Sb]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, notMem_empty _⟩⟩

lemma fixb_empty (S : Finset (Fin k)) (fix : Fin k → Fin n) (t : (∅ : Finset (Fin p × S)) → Fin n)
    (b : Fin p) : fixb S fix ∅ t b = fix := by
  funext a
  unfold fixb
  split_ifs with h hm
  · exact absurd hm (notMem_empty _)
  · rfl
  · rfl

lemma phiSec_empty (A B : Finset (Cube n)) (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    (S : Finset (Fin k)) (fix : Fin k → Fin n) (b : Fin p) (t : (∅ : Finset (Fin p × S)) → Fin n) :
    phiSec A B Bk e S fix ∅ b t = secScore A B Bk e S fix := by
  rw [phiSec_eq, ite_eq_left (fun q => absurd q.2 (notMem_empty _)), Sb_empty, fixb_empty]

set_option linter.unusedVariables false in
open Classical in
theorem regroup_empty {A B : Finset (Cube n)} {k : ℕ} (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    (S : Finset (Fin k)) (fix : Fin k → Fin n) (p : ℕ) :
    ∑ πσ ∈ (univ : Finset (Finpartition (univ : Finset (∅ : Finset (Fin p × S))) ×
        Finpartition (univ : Finset (∅ : Finset (Fin p × S))))).filter
          (fun πσ => FullyMarked (colOf ∅) πσ.1 πσ.2),
      pairContr πσ.1 πσ.2 (fun C u => cumT A u) (fun C u => cumT B u)
        (phiSec A B Bk e S fix ∅) = secScore A B Bk e S fix ^ p := by
  have hval : ∀ πσ : Finpartition (univ : Finset (∅ : Finset (Fin p × S))) ×
      Finpartition (univ : Finset (∅ : Finset (Fin p × S))),
      pairContr πσ.1 πσ.2 (fun _ u => cumT A u) (fun _ u => cumT B u)
        (phiSec A B Bk e S fix ∅) = secScore A B Bk e S fix ^ p := by
    intro πσ
    unfold pairContr
    rw [parts_eq_empty_of_isEmpty, parts_eq_empty_of_isEmpty]
    simp only [prod_empty, mul_one]
    rw [Fintype.sum_unique]
    simp only [phiSec_empty]
    rw [prod_const, card_univ, Fintype.card_fin]
  rw [sum_congr rfl (fun x _ => hval x), sum_const]
  have hone : ((univ : Finset (Finpartition (univ : Finset (∅ : Finset (Fin p × S))) ×
        Finpartition (univ : Finset (∅ : Finset (Fin p × S))))).filter
          (fun πσ => FullyMarked (colOf ∅) πσ.1 πσ.2)).card = 1 := by
    rw [card_eq_one]
    refine ⟨(⊥, ⊥), ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _
      have h : ∀ π π' : Finpartition (univ : Finset (∅ : Finset (Fin p × S))), π = π' :=
        fun π π' => Finpartition.ext (by rw [parts_eq_empty_of_isEmpty, parts_eq_empty_of_isEmpty])
      exact Prod.ext (h _ _) (h _ _)
    · intro _ q
      exact absurd q.2 (notMem_empty _)
  rw [hone, one_smul]

theorem card_finpartition_le (γ : Type*) [Fintype γ] [DecidableEq γ] :
    (Fintype.card (Finpartition (univ : Finset γ)) : ℝ) ≤ (Fintype.card γ : ℝ) ^ Fintype.card γ := by
  set m := Fintype.card γ
  let eq := Fintype.equivFin γ
  let minE : (s : Finset γ) → s.Nonempty → Fin m := fun s hs => (s.image eq).min' (hs.image eq)
  have minE_congr : ∀ s s' (hs : s.Nonempty) (hs' : s'.Nonempty), s = s' → minE s hs = minE s' hs' := by
    rintro s _ hs hs' rfl; rfl
  have minE_mem : ∀ s (hs : s.Nonempty), ∃ a ∈ s, eq a = minE s hs := fun s hs =>
    mem_image.1 (min'_mem _ _)
  let f : Finpartition (univ : Finset γ) → γ → Fin m := fun π q =>
    minE (π.part q) ⟨q, π.mem_part (mem_univ q)⟩
  have key : ∀ π : Finpartition (univ : Finset γ), ∀ q q', q' ∈ π.part q ↔ f π q' = f π q := by
    intro π q q'
    constructor
    · intro h
      exact minE_congr (π.part q') (π.part q) ⟨q', π.mem_part (mem_univ q')⟩
        ⟨q, π.mem_part (mem_univ q)⟩ (π.part_eq_of_mem (π.part_mem.2 (mem_univ q)) h)
    · intro h
      obtain ⟨a, ha, hea⟩ := minE_mem (π.part q) ⟨q, π.mem_part (mem_univ q)⟩
      obtain ⟨a', ha', hea'⟩ := minE_mem (π.part q') ⟨q', π.mem_part (mem_univ q')⟩
      have : a = a' := eq.injective (hea.trans (h.symm.trans hea'.symm))
      subst this
      have h1 := π.part_eq_of_mem (π.part_mem.2 (mem_univ q)) ha
      have h2 := π.part_eq_of_mem (π.part_mem.2 (mem_univ q')) ha'
      rw [← h1, h2]
      exact π.mem_part (mem_univ q')
  have hinj : Function.Injective f := by
    intro π π' h
    have hp : ∀ q, π.part q = π'.part q := by
      intro q; ext q'; rw [key π, key π', h]
    apply Finpartition.ext
    ext B
    constructor
    · intro hB
      obtain ⟨q, hq⟩ := π.nonempty_of_mem_parts hB
      rw [← π.part_eq_of_mem hB hq, hp]
      exact π'.part_mem.2 (mem_univ q)
    · intro hB
      obtain ⟨q, hq⟩ := π'.nonempty_of_mem_parts hB
      rw [← π'.part_eq_of_mem hB hq, ← hp]
      exact π.part_mem.2 (mem_univ q)
  have := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fun, Fintype.card_fin] at this
  exact_mod_cast this

theorem card_marked_sets {p k : ℕ} (S : Finset (Fin k)) (t : Fin p → ℕ) :
    ((univ.filter (fun M : Finset (Fin p × S) => ∀ b, (M.filter (fun q => q.1 = b)).card = t b)).card : ℝ)
      ≤ ∏ b, (S.card : ℝ) ^ t b := by
  classical
  let φ : Finset (Fin p × S) → Fin p → Finset S := fun M b => (M.filter (fun q => q.1 = b)).image Prod.snd
  have hcard : ∀ M : Finset (Fin p × S), ∀ b, (φ M b).card = (M.filter (fun q => q.1 = b)).card := by
    intro M b
    refine card_image_of_injOn ?_
    rintro ⟨b1, a1⟩ h1 ⟨b2, a2⟩ h2 h
    simp only [coe_filter, Set.mem_ofPred_eq] at h1 h2
    simp only at h
    exact Prod.ext (h1.2.trans h2.2.symm) h
  have hmem : ∀ M : Finset (Fin p × S), ∀ q : Fin p × S, q ∈ M ↔ q.2 ∈ φ M q.1 := by
    intro M q
    simp only [φ, mem_image, mem_filter]
    constructor
    · intro h; exact ⟨q, ⟨h, rfl⟩, rfl⟩
    · rintro ⟨q', ⟨h, h1⟩, h2⟩
      rwa [← Prod.ext h1 h2]
  have hle : (univ.filter (fun M : Finset (Fin p × S) =>
      ∀ b, (M.filter (fun q => q.1 = b)).card = t b)).card ≤
        (Fintype.piFinset (fun b => powersetCard (t b) (univ : Finset S))).card := by
    refine card_le_card_of_injOn φ ?_ ?_
    · intro M hM
      rw [coe_filter, Set.mem_ofPred_eq] at hM
      rw [mem_coe, Fintype.mem_piFinset]
      intro b
      rw [mem_powersetCard, hcard, hM.2]
      exact ⟨subset_univ _, rfl⟩
    · intro M _ M' _ h
      ext q
      rw [hmem M, hmem M', h]
  rw [Fintype.card_piFinset] at hle
  simp only [card_powersetCard, card_univ, Fintype.card_coe] at hle
  have h2 : ∏ b, (S.card).choose (t b) ≤ ∏ b, S.card ^ t b :=
    prod_le_prod fun b _ => Nat.choose_le_pow _ _
  have := hle.trans h2
  exact_mod_cast this

end Rest

section SecFactor

variable {p k : ℕ}

theorem card_Sb (S : Finset (Fin k)) (M : Finset (Fin p × S)) (b : Fin p) :
    (Sb S M b).card = S.card - (M.filter (fun q => q.1 = b)).card := by
  classical
  have h1 : (S.attach.filter (fun a => ((b, a) : Fin p × S) ∈ M)).card =
      (M.filter (fun q => q.1 = b)).card := by
    refine card_nbij' (fun a => (b, a)) (fun q => q.2) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [coe_filter, Set.mem_ofPred_eq] at ha ⊢
      exact ⟨ha.2, by simp⟩
    · intro q hq
      simp only [coe_filter, Set.mem_ofPred_eq] at hq ⊢
      refine ⟨mem_attach _ _, ?_⟩
      rw [show ((b, q.2) : Fin p × S) = q from Prod.ext hq.2.symm rfl]
      exact hq.1
    · intro a _; rfl
    · intro q hq
      simp only [coe_filter, Set.mem_ofPred_eq] at hq
      exact Prod.ext hq.2.symm rfl
  have h2 := card_filter_add_card_filter_not (s := S.attach)
    (fun a => ((b, a) : Fin p × S) ∈ M)
  rw [card_attach, h1] at h2
  unfold Sb
  rw [card_map]
  omega

lemma mem_secs_of {Bk : Blocks n k} {S' : Finset (Fin k)} {fix' : Fin k → Fin n} {r : ℕ}
    (hc : S'.card = r) (hf : ∀ a, fix' a ∈ Bk.blk a) : (S', fix') ∈ secs Bk r := by
  unfold secs
  rw [mem_product, mem_filter, Fintype.mem_piFinset]
  exact ⟨⟨mem_univ _, hc⟩, hf⟩

lemma abs_secScore_le_Msec {A B : Finset (Cube n)} {Bk : Blocks n k} {e : (Fin k → Fin n) → ℝ}
    {S' : Finset (Fin k)} {fix' : Fin k → Fin n} {r : ℕ} (h : (S', fix') ∈ secs Bk r) :
    |secScore A B Bk e S' fix'| ≤ Msec A B Bk e r := by
  unfold Msec
  have h1 := NNReal.coe_le_coe.2 (Finset.le_sup
    (f := fun σ : Finset (Fin k) × (Fin k → Fin n) => ‖secScore A B Bk e σ.1 σ.2‖₊) h)
  dsimp only at h1
  rwa [coe_nnNorm, Real.norm_eq_abs] at h1

lemma Msec_nonneg (A B : Finset (Cube n)) (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ) (r : ℕ) :
    0 ≤ Msec A B Bk e r := NNReal.coe_nonneg _

lemma fixb_mem {Bk : Blocks n k} {S : Finset (Fin k)} {fix : Fin k → Fin n}
    (hfix : ∀ a, fix a ∈ Bk.blk a) {M : Finset (Fin p × S)} {b : Fin p} {t : M → Fin n}
    (ht : ∀ q : M, q.1.1 = b → t q ∈ Bk.blk q.1.2) (a : Fin k) :
    fixb S fix M t b a ∈ Bk.blk a := by
  unfold fixb
  split_ifs with h hm
  · exact ht ⟨(b, ⟨a, h⟩), hm⟩ rfl
  · exact hfix a
  · exact hfix a

theorem phiSec_le {A B : Finset (Cube n)} {k : ℕ} (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    (S : Finset (Fin k)) (fix : Fin k → Fin n) (hfix : ∀ a, fix a ∈ Bk.blk a) {p : ℕ}
    (M : Finset (Fin p × S)) (b : Fin p) (t : M → Fin n) :
    |phiSec A B Bk e S fix M b t| ≤ Msec A B Bk e (S.card - (M.filter (fun q => q.1 = b)).card) := by
  rw [phiSec_eq]
  split_ifs with hadm
  · exact abs_secScore_le_Msec (mem_secs_of (card_Sb S M b)
      (fixb_mem hfix (fun q _ => hadm q)))
  · rw [abs_zero]; exact Msec_nonneg _ _ _ _ _

/-! ### `phiSec_local` and `phiSec_unmarked` are false as stated

The blueprint's `phiSec` tests `t q ∈ Bk.blk` on all marked positions `q`, of every colour.
So `phiSec M b t` depends on the labels of other colours (it vanishes as soon as one marked label
of another copy leaves its block), and `phiSec_local` and `phiSec_unmarked` fail.
The products `∏ b, phiSec M b t` that enter `regroup` are not affected.
The corrected factor `phiSecL` tests only the positions of colour `b`. -/

/-- The two-copy counterexample: `n = 2`, one block `{0}`, the marked set is the single position
of copy `1`, and the cells are a single point. -/
def cexBk : Blocks 2 1 where
  blk := fun _ => {0}
  ne := fun _ => singleton_nonempty _
  disj := fun a b h => absurd (Subsingleton.elim a b) h

lemma cex_secScore_pos (S' : Finset (Fin 1)) (fix' : Fin 1 → Fin 2) :
    0 < secScore {fun _ => true} {fun _ => true} cexBk (fun _ => 1) S' fix' := by
  unfold secScore
  have hterm : ∀ i : Fin 1 → Fin 2,
      (1 : ℝ) * (mo {fun _ => true} (S'.image i) * mo {fun _ => true} (S'.image i)) = 1 := by
    intro i
    simp only [mo, avgOn, sum_singleton, card_singleton, Nat.cast_one, div_one, one_mul]
    rw [← sq, chi_sq]
  simp only [hterm, sum_const, nsmul_eq_mul, mul_one, Nat.cast_pos]
  rw [card_pos, secTuples, Fintype.piFinset_nonempty]
  intro a
  split_ifs
  · exact singleton_nonempty _
  · exact singleton_nonempty _

/-- The marked set `{(1, 0)}` in `Fin 2 × univ`. -/
def cexM : Finset (Fin 2 × (univ : Finset (Fin 1))) := {(1, ⟨0, mem_univ 0⟩)}

theorem phiSec_local_false : ¬ ∀ (t t' : cexM → Fin 2), (∀ q, colOf cexM q = 0 → t q = t' q) →
    phiSec {fun _ => true} {fun _ => true} cexBk (fun _ => 1) univ (fun _ => 0) cexM 0 t =
      phiSec {fun _ => true} {fun _ => true} cexBk (fun _ => 1) univ (fun _ => 0) cexM 0 t' := by
  intro h
  have hq : ∀ q : cexM, q.1 = (1, ⟨0, mem_univ 0⟩) := fun q => mem_singleton.1 q.2
  have h1 := h (fun _ => 1) (fun _ => 0) (fun q hq0 => by
    simp only [colOf, hq q] at hq0
    exact absurd hq0 (by decide))
  rw [phiSec_eq, phiSec_eq, ite_eq_right, ite_eq_left] at h1
  · exact (cex_secScore_pos _ _).ne' h1.symm
  · intro q; simp [cexBk]
  · intro hall
    have := hall ⟨(1, ⟨0, mem_univ 0⟩), mem_singleton_self _⟩
    simp [cexBk] at this

theorem phiSec_unmarked_false :
    ¬ ∀ (t : cexM → Fin 2), cexM.filter (fun q => q.1 = 0) = ∅ →
      phiSec {fun _ => true} {fun _ => true} cexBk (fun _ => 1) univ (fun _ => 0) cexM 0 t =
        secScore {fun _ => true} {fun _ => true} cexBk (fun _ => 1) univ (fun _ => 0) := by
  intro h
  have h1 := h (fun _ => 1) (by decide)
  rw [phiSec_eq, ite_eq_right] at h1
  · exact (cex_secScore_pos _ _).ne' h1.symm
  · intro hall
    have := hall ⟨(1, ⟨0, mem_univ 0⟩), mem_singleton_self _⟩
    simp [cexBk] at this

set_option linter.unusedVariables false in
/-- The blueprint statement `phiSec_local` (section 4.5) is false. -/
theorem phiSec_local_not : ¬ ∀ {m : ℕ} {A B : Finset (Cube m)} {k : ℕ} (Bk : Blocks m k)
    (e : (Fin k → Fin m) → ℝ) (S : Finset (Fin k)) (fix : Fin k → Fin m) {p : ℕ}
    (M : Finset (Fin p × S)) (b : Fin p) (t t' : M → Fin m) (h : ∀ q, colOf M q = b → t q = t' q),
    phiSec A B Bk e S fix M b t = phiSec A B Bk e S fix M b t' := fun H =>
  phiSec_local_false fun t t' h =>
    H (A := {fun _ => true}) (B := {fun _ => true}) cexBk (fun _ => 1) univ (fun _ => 0) cexM 0 t t' h

set_option linter.unusedVariables false in
/-- The blueprint statement `phiSec_unmarked` (section 4.5) is false. -/
theorem phiSec_unmarked_not : ¬ ∀ {m : ℕ} {A B : Finset (Cube m)} {k : ℕ} (Bk : Blocks m k)
    (e : (Fin k → Fin m) → ℝ) (S : Finset (Fin k)) (fix : Fin k → Fin m) {p : ℕ}
    (M : Finset (Fin p × S)) (b : Fin p) (hb : M.filter (fun q => q.1 = b) = ∅) (t : M → Fin m),
    phiSec A B Bk e S fix M b t = secScore A B Bk e S fix := fun H =>
  phiSec_unmarked_false fun t hb =>
    H (A := {fun _ => true}) (B := {fun _ => true}) cexBk (fun _ => 1) univ (fun _ => 0) cexM 0 hb t

open Classical in
/-- Corrected section factor: the block test only on the marked positions of colour `b`. -/
def phiSecL (A B : Finset (Cube n)) {k : ℕ} (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    (S : Finset (Fin k)) (fix : Fin k → Fin n) {p : ℕ} (M : Finset (Fin p × S)) (b : Fin p)
    (t : M → Fin n) : ℝ :=
  if ∀ q : M, q.1.1 = b → t q ∈ Bk.blk q.1.2 then secScore A B Bk e (Sb S M b) (fixb S fix M t b)
  else 0

theorem phiSecL_local {A B : Finset (Cube n)} {k : ℕ} (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    (S : Finset (Fin k)) (fix : Fin k → Fin n) {p : ℕ} (M : Finset (Fin p × S)) (b : Fin p)
    (t t' : M → Fin n) (h : ∀ q, colOf M q = b → t q = t' q) :
    phiSecL A B Bk e S fix M b t = phiSecL A B Bk e S fix M b t' := by
  have hf : fixb S fix M t b = fixb S fix M t' b := by
    funext a
    unfold fixb
    split_ifs with ha hm
    · exact h _ rfl
    · rfl
    · rfl
  have hc : (∀ q : M, q.1.1 = b → t q ∈ Bk.blk q.1.2) ↔ (∀ q : M, q.1.1 = b → t' q ∈ Bk.blk q.1.2) :=
    forall_congr' fun q => imp_congr_right fun hq => by rw [h q hq]
  unfold phiSecL
  rw [hf]
  by_cases h1 : ∀ q : M, q.1.1 = b → t q ∈ Bk.blk q.1.2
  · rw [ite_eq_left h1, ite_eq_left (hc.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hc.2 h2))]

theorem phiSecL_le {A B : Finset (Cube n)} {k : ℕ} (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    (S : Finset (Fin k)) (fix : Fin k → Fin n) (hfix : ∀ a, fix a ∈ Bk.blk a) {p : ℕ}
    (M : Finset (Fin p × S)) (b : Fin p) (t : M → Fin n) :
    |phiSecL A B Bk e S fix M b t| ≤ Msec A B Bk e (S.card - (M.filter (fun q => q.1 = b)).card) := by
  unfold phiSecL
  split_ifs with hadm
  · exact abs_secScore_le_Msec (mem_secs_of (card_Sb S M b) (fixb_mem hfix hadm))
  · rw [abs_zero]; exact Msec_nonneg _ _ _ _ _

theorem phiSecL_unmarked {A B : Finset (Cube n)} {k : ℕ} (Bk : Blocks n k)
    (e : (Fin k → Fin n) → ℝ) (S : Finset (Fin k)) (fix : Fin k → Fin n) {p : ℕ}
    (M : Finset (Fin p × S)) (b : Fin p) (hb : M.filter (fun q => q.1 = b) = ∅) (t : M → Fin n) :
    phiSecL A B Bk e S fix M b t = secScore A B Bk e S fix := by
  have hnot : ∀ a : S, ((b, a) : Fin p × S) ∉ M := by
    intro a ha
    have : ((b, a) : Fin p × S) ∈ M.filter (fun q => q.1 = b) := mem_filter.2 ⟨ha, rfl⟩
    rw [hb] at this
    exact notMem_empty _ this
  have hS : Sb S M b = S := by
    ext a
    rw [mem_Sb]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, hnot ⟨a, h⟩⟩⟩
  have hf : fixb S fix M t b = fix := by
    funext a
    unfold fixb
    split_ifs with h hm
    · exact absurd hm (hnot ⟨a, h⟩)
    · rfl
    · rfl
  unfold phiSecL
  rw [ite_eq_left, hS, hf]
  intro q hq
  exact absurd (hq ▸ q.2 : ((b, q.1.2) : Fin p × S) ∈ M) (hnot q.1.2)

theorem prod_phiSecL {A B : Finset (Cube n)} {k : ℕ} (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ)
    (S : Finset (Fin k)) (fix : Fin k → Fin n) {p : ℕ} (M : Finset (Fin p × S)) (t : M → Fin n) :
    ∏ b, phiSecL A B Bk e S fix M b t = ∏ b, phiSec A B Bk e S fix M b t := by
  by_cases hadm : ∀ q : M, t q ∈ Bk.blk q.1.2
  · refine prod_congr rfl fun b _ => ?_
    unfold phiSecL
    rw [phiSec_eq, ite_eq_left hadm, ite_eq_left (fun q _ => hadm q)]
  · obtain ⟨q, hq⟩ := not_forall.1 hadm
    rw [prod_eq_zero (mem_univ q.1.1), prod_eq_zero (mem_univ q.1.1)]
    · rw [phiSec_eq, ite_eq_right hadm]
    · unfold phiSecL
      rw [ite_eq_right]
      intro h
      exact hq (h q rfl)

lemma pairContr_phiSecL {A B : Finset (Cube n)} {k : ℕ} (Bk : Blocks n k)
    (e : (Fin k → Fin n) → ℝ) (S : Finset (Fin k)) (fix : Fin k → Fin n) {p : ℕ}
    (M : Finset (Fin p × S)) (π σ : Finpartition (univ : Finset M))
    (κA κB : (B : Finset M) → (B → Fin n) → ℝ) :
    pairContr π σ κA κB (phiSecL A B Bk e S fix M) = pairContr π σ κA κB (phiSec A B Bk e S fix M) := by
  unfold pairContr
  simp only [prod_phiSecL]

set_option linter.unusedVariables false in
open Classical in
/-- `regroup` with the corrected, colour-local section factor. -/
theorem regroupL {A B : Finset (Cube n)} (hA : A.Nonempty) (hB : B.Nonempty) {k : ℕ}
    (Bk : Blocks n k) (e : (Fin k → Fin n) → ℝ) (S : Finset (Fin k)) (fix : Fin k → Fin n)
    (p : ℕ) :
    formalPow A B Bk e S fix p =
      ∑ M : Finset (Fin p × S),
        ∑ πσ ∈ (univ : Finset (Finpartition (univ : Finset M) × Finpartition (univ : Finset M))).filter
            (fun πσ => FullyMarked (colOf M) πσ.1 πσ.2),
          pairContr πσ.1 πσ.2 (fun C u => cumT A u) (fun C u => cumT B u)
            (phiSecL A B Bk e S fix M) := by
  rw [regroup hA hB]
  simp only [pairContr_phiSecL]

set_option linter.unusedVariables false in
open Classical in
theorem regroupL_empty {A B : Finset (Cube n)} {k : ℕ} (Bk : Blocks n k)
    (e : (Fin k → Fin n) → ℝ) (S : Finset (Fin k)) (fix : Fin k → Fin n) (p : ℕ) :
    ∑ πσ ∈ (univ : Finset (Finpartition (univ : Finset (∅ : Finset (Fin p × S))) ×
        Finpartition (univ : Finset (∅ : Finset (Fin p × S))))).filter
          (fun πσ => FullyMarked (colOf ∅) πσ.1 πσ.2),
      pairContr πσ.1 πσ.2 (fun C u => cumT A u) (fun C u => cumT B u)
        (phiSecL A B Bk e S fix ∅) = secScore A B Bk e S fix ^ p := by
  simp only [pairContr_phiSecL]
  exact regroup_empty Bk e S fix p

end SecFactor

end XorFG.Choi

#print axioms XorFG.Choi.sum_rho
#print axioms XorFG.Choi.W_ge_one
#print axioms XorFG.Choi.mixture_uniform
#print axioms XorFG.Choi.fn_corr
#print axioms XorFG.Choi.formal_vanish
#print axioms XorFG.Choi.formalPow_vanish
#print axioms XorFG.Choi.regroup
#print axioms XorFG.Choi.regroup_empty
#print axioms XorFG.Choi.card_finpartition_le
#print axioms XorFG.Choi.card_marked_sets
#print axioms XorFG.Choi.phiSec_le
#print axioms XorFG.Choi.phiSec_local_not
#print axioms XorFG.Choi.phiSec_unmarked_not
#print axioms XorFG.Choi.phiSecL_local
#print axioms XorFG.Choi.phiSecL_le
#print axioms XorFG.Choi.phiSecL_unmarked
#print axioms XorFG.Choi.prod_phiSecL
#print axioms XorFG.Choi.regroupL
#print axioms XorFG.Choi.regroupL_empty
#print axioms XorFG.Choi.pair_marked_decomp
#print axioms XorFG.Choi.FMsum_transport
#print axioms XorFG.Choi.sum_PSet_split
#print axioms XorFG.Choi.sum_CL
#print axioms XorFG.Choi.mkSet_glue
#print axioms XorFG.Choi.momS_eq_mo
#print axioms XorFG.Choi.fmomOn_eq_momS
