import XorFG.Choi.Defs

/-!
# Choi, Lemma 5 and eq. (23): one operator in every marked tree

Blueprint section 4.6. Three layers:
1. `ordered_contraction`: the colour schedule as a general linear-algebra lemma.
2. `exists_orientation`: orientation of the bipartite multigraph of two partitions.
3. `lemma5`: eq. (23).
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace XorFG.Choi

variable {n : ℕ}

/-! ## 0. Boxes of index functions -/

section Box

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Index functions that agree with `t` outside `A`. -/
def box (A : Finset E) (t : E → Fin n) : Finset (E → Fin n) :=
  Fintype.piFinset (fun e => if e ∈ A then univ else {t e})

lemma mem_box {A : Finset E} {t t' : E → Fin n} : t' ∈ box A t ↔ ∀ e, e ∉ A → t' e = t e := by
  unfold box
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun e => ?_
  by_cases h : e ∈ A <;> simp [h]

lemma self_mem_box (A : Finset E) (t : E → Fin n) : t ∈ box A t := mem_box.2 fun _ _ => rfl

lemma box_empty (t : E → Fin n) : box (∅ : Finset E) t = {t} := by
  ext t'
  simp only [mem_box, Finset.notMem_empty, not_false_eq_true, true_implies, mem_singleton]
  exact ⟨fun h => funext h, fun h e => by rw [h]⟩

lemma box_univ (t : E → Fin n) : box (univ : Finset E) t = univ := by
  ext t'
  simp [mem_box]

lemma box_congr {A : Finset E} {t t' : E → Fin n} (h : ∀ e, e ∉ A → t e = t' e) :
    box A t = box A t' := by
  ext s
  simp only [mem_box]
  exact forall_congr' fun e => imp_congr_right fun he => by rw [h e he]

/-- Fubini for boxes over two disjoint coordinate sets. -/
lemma sum_box_union {A B : Finset E} (hAB : Disjoint A B) (t : E → Fin n)
    (F : (E → Fin n) → ℝ) :
    ∑ t' ∈ box (A ∪ B) t, F t' = ∑ t₁ ∈ box A t, ∑ t₂ ∈ box B t₁, F t₂ := by
  classical
  rw [← Finset.sum_finset_product' ((box A t ×ˢ box (A ∪ B) t).filter
      (fun pr => pr.2 ∈ box B pr.1)) (box A t) (fun t₁ => box B t₁)
      (f := fun _ t₂ => F t₂)]
  · symm
    refine Finset.sum_nbij' (fun pr => pr.2)
      (fun t' => ((fun e => if e ∈ B then t e else t' e), t')) ?_ ?_ ?_ ?_ ?_
    · intro pr hpr
      simp only [mem_filter, mem_product] at hpr
      exact hpr.1.2
    · intro t' ht'
      simp only [mem_filter, mem_product]
      rw [mem_box] at ht'
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_box]
        intro e he
        by_cases heB : e ∈ B
        · simp [heB]
        · simp only [heB, ite_false]
          exact ht' e (by simp [he, heB])
      · exact mem_box.2 ht'
      · rw [mem_box]
        intro e he
        simp [he]
    · intro pr hpr
      simp only [mem_filter, mem_product] at hpr
      obtain ⟨⟨h1, _⟩, h3⟩ := hpr
      rw [mem_box] at h1 h3
      ext1
      · funext e
        by_cases heB : e ∈ B
        · simp only [heB, ite_true]
          exact (h1 e (Finset.disjoint_right.1 hAB heB)).symm
        · simp only [heB, ite_false]
          exact h3 e heB
      · rfl
    · intro t' _
      rfl
    · intro _ _
      rfl
  · intro pr
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rw [mem_box] at h1 h3 ⊢
      intro e he
      rw [h3 e (fun h => he (mem_union_right _ h)), h1 e (fun h => he (mem_union_left _ h))]

/-- A sum over a box equals a sum over functions on an index type parametrising the box. -/
lemma sum_box_param {A : Finset E} (t : E → Fin n) {β : Type*} [Fintype β] [DecidableEq β]
    (j : β → E) (hsurj : ∀ e ∈ A, ∃ b, j b = e)
    (fill : (β → Fin n) → (E → Fin n)) (h1 : ∀ s b, fill s (j b) = s b)
    (h2 : ∀ s e, e ∉ A → fill s e = t e) (G : (E → Fin n) → ℝ) :
    ∑ s : β → Fin n, G (fill s) = ∑ t' ∈ box A t, G t' := by
  refine Finset.sum_nbij' fill (fun t' => fun b => t' (j b)) ?_ ?_ ?_ ?_ ?_
  · intro s _
    exact mem_box.2 (h2 s)
  · intro _ _
    exact mem_coe.2 (mem_univ _)
  · intro s _
    funext b
    exact h1 s b
  · intro t' ht'
    have ht'' := mem_box.1 ht'
    funext e
    by_cases he : e ∈ A
    · obtain ⟨b, rfl⟩ := hsurj e he
      exact h1 _ b
    · rw [h2 _ e he, ht'' e he]
  · intro _ _
    rfl

end Box

/-! ## 1. Oriented networks and the ordered contraction -/

section Lemma5

structure ONet (p : ℕ) (E V : Type*) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] where
  tail : E → V
  head : E → V
  col : E → ℕ
  cut : V → ℕ
  ne : ∀ e, tail e ≠ head e
  col_pos : ∀ e, 1 ≤ col e
  col_le : ∀ e, col e ≤ p
  compat : ∀ e, cut (tail e) < col e ∧ col e ≤ cut (head e)

variable {p : ℕ} {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def ONet.ins (N : ONet p E V) (v : V) : Finset E := univ.filter (fun e => N.head e = v)
def ONet.outs (N : ONet p E V) (v : V) : Finset E := univ.filter (fun e => N.tail e = v)
def ONet.inc (N : ONet p E V) (v : V) : Finset E := N.ins v ∪ N.outs v

namespace OC

variable (N : ONet p E V)

lemma mem_ins {v : V} {e : E} : e ∈ N.ins v ↔ N.head e = v := by simp [ONet.ins]
lemma mem_outs {v : V} {e : E} : e ∈ N.outs v ↔ N.tail e = v := by simp [ONet.outs]
lemma mem_inc {v : V} {e : E} : e ∈ N.inc v ↔ N.head e = v ∨ N.tail e = v := by
  simp [ONet.inc, ONet.ins, ONet.outs]

lemma disj_outs_ins (v : V) : Disjoint (N.outs v) (N.ins v) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [mem_outs] at h1
  rw [mem_ins] at h2
  exact N.ne e (h1.trans h2.symm)

lemma inc_eq (v : V) : N.inc v = N.outs v ∪ N.ins v := by
  unfold ONet.inc
  exact Finset.union_comm _ _

/-- A set of applied vertices `SV` and applied colour stages `SP` that is closed under the
schedule: the head of an edge comes after its colour stage, which comes after its tail. -/
def Closed (SV : Finset V) (SP : Finset ℕ) : Prop :=
  ∀ e, (N.head e ∈ SV → N.col e ∈ SP) ∧ (N.col e ∈ SP → N.tail e ∈ SV)

/-- Edges already summed. -/
def dead (SV : Finset V) : Finset E := univ.filter (fun e => N.head e ∈ SV)

/-- Edges created and not yet consumed. -/
def live (SV : Finset V) : Finset E := univ.filter (fun e => N.tail e ∈ SV ∧ N.head e ∉ SV)

lemma mem_dead {SV : Finset V} {e : E} : e ∈ dead N SV ↔ N.head e ∈ SV := by simp [dead]
lemma mem_live {SV : Finset V} {e : E} : e ∈ live N SV ↔ N.tail e ∈ SV ∧ N.head e ∉ SV := by
  simp [live]

variable (T : (v : V) → (N.inc v → Fin n) → ℝ) (φ : ℕ → (E → Fin n) → ℝ)

/-- A vertex tensor read on a full index function. -/
def Tf (v : V) (t : E → Fin n) : ℝ := T v (fun e => t e)

def prodS (SV : Finset V) (SP : Finset ℕ) (t : E → Fin n) : ℝ :=
  (∏ v ∈ SV, Tf N T v t) * ∏ b ∈ SP, φ b t

/-- The state after applying `SV` and `SP`: the partial contraction over the dead edges. -/
def alpha (SV : Finset V) (SP : Finset ℕ) (t : E → Fin n) : ℝ :=
  ∑ t' ∈ box (dead N SV) t, prodS N T φ SV SP t'

lemma Tf_congr {v : V} {t t' : E → Fin n} (h : ∀ e ∈ N.inc v, t e = t' e) :
    Tf N T v t = Tf N T v t' := by
  unfold Tf
  congr 1
  funext e
  exact h e.1 e.2

variable {N T φ}

lemma prodS_congr (hφ : ∀ b t t', (∀ e, N.col e = b → t e = t' e) → φ b t = φ b t')
    {SV : Finset V} {SP : Finset ℕ} {t t' : E → Fin n}
    (h : ∀ e, (N.head e ∈ SV ∨ N.tail e ∈ SV ∨ N.col e ∈ SP) → t e = t' e) :
    prodS N T φ SV SP t = prodS N T φ SV SP t' := by
  unfold prodS
  congr 1
  · refine Finset.prod_congr rfl fun v hv => Tf_congr N T fun e he => h e ?_
    rcases (mem_inc N).1 he with h1 | h1
    · exact Or.inl (h1 ▸ hv)
    · exact Or.inr (Or.inl (h1 ▸ hv))
  · refine Finset.prod_congr rfl fun b hb => hφ b t t' fun e he => h e ?_
    exact Or.inr (Or.inr (he ▸ hb))

lemma alpha_congr (hφ : ∀ b t t', (∀ e, N.col e = b → t e = t' e) → φ b t = φ b t')
    {SV : Finset V} {SP : Finset ℕ} (hC : Closed N SV SP) {t t' : E → Fin n}
    (h : ∀ e ∈ live N SV, t e = t' e) : alpha N T φ SV SP t = alpha N T φ SV SP t' := by
  unfold alpha
  refine Finset.sum_nbij' (fun s => fun e => if e ∈ dead N SV then s e else t' e)
    (fun s => fun e => if e ∈ dead N SV then s e else t e) ?_ ?_ ?_ ?_ ?_
  · intro s _
    rw [mem_box]
    intro e he
    simp [he]
  · intro s _
    rw [mem_box]
    intro e he
    simp [he]
  · intro s hs
    have hs' := mem_box.1 hs
    funext e
    by_cases he : e ∈ dead N SV
    · simp [he]
    · simp [he, hs' e he]
  · intro s hs
    have hs' := mem_box.1 hs
    funext e
    by_cases he : e ∈ dead N SV
    · simp [he]
    · simp [he, hs' e he]
  · intro s hs
    have hs' := mem_box.1 hs
    refine prodS_congr hφ fun e he => ?_
    by_cases hd : e ∈ dead N SV
    · simp [hd]
    · simp only [hd, ite_false]
      have hhead : N.head e ∉ SV := fun h' => hd ((mem_dead N).2 h')
      have htail : N.tail e ∈ SV := by
        rcases he with h1 | h1 | h1
        · exact absurd h1 hhead
        · exact h1
        · exact ((hC e).2 h1)
      rw [hs' e hd]
      exact h e ((mem_live N).2 ⟨htail, hhead⟩)

lemma alpha_insertP (hφ : ∀ b t t', (∀ e, N.col e = b → t e = t' e) → φ b t = φ b t')
    {SV : Finset V} {SP : Finset ℕ} (hC : Closed N SV SP) {b : ℕ} (hb : b ∉ SP)
    (t : E → Fin n) : alpha N T φ SV (insert b SP) t = φ b t * alpha N T φ SV SP t := by
  unfold alpha
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' ht' => ?_
  have hφb : φ b t' = φ b t := by
    refine hφ b t' t fun e he => (mem_box.1 ht') e fun hd => hb ?_
    rw [← he]
    exact (hC e).1 ((mem_dead N).1 hd)
  unfold prodS
  rw [Finset.prod_insert hb, hφb]
  ring

lemma alpha_insertV {SV : Finset V} {SP : Finset ℕ} (hC : Closed N SV SP) {v : V} (hv : v ∉ SV)
    (t : E → Fin n) :
    alpha N T φ (insert v SV) SP t =
      ∑ t₁ ∈ box (N.ins v) t, Tf N T v t₁ * alpha N T φ SV SP t₁ := by
  have hdead : dead N (insert v SV) = N.ins v ∪ dead N SV := by
    ext e
    simp [mem_dead, mem_ins]
  have hdisj : Disjoint (N.ins v) (dead N SV) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_ins] at h1
    rw [mem_dead] at h2
    exact hv (h1 ▸ h2)
  unfold alpha
  rw [hdead, sum_box_union hdisj]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' ht' => ?_
  have hT : Tf N T v t' = Tf N T v t₁ := by
    refine Tf_congr N T fun e he => (mem_box.1 ht') e fun hd => ?_
    rw [mem_dead] at hd
    rcases (mem_inc N).1 he with h1 | h1
    · exact hv (h1 ▸ hd)
    · exact hv (h1 ▸ (hC e).2 ((hC e).1 hd))
  unfold prodS
  rw [Finset.prod_insert hv, hT]
  ring

/-- The one analytic lemma: `‖(T ⊗ I) g‖₂ ≤ D ‖g‖₂`, read in boxes. -/
lemma op_bound (v : V) (D : ℝ)
    (hT : FlatLe (T v) ((univ : Finset (N.inc v)).filter (fun e => N.head e.1 = v)) D)
    (g : (E → Fin n) → ℝ) (hg : ∀ t t', (∀ e, e ∉ N.outs v → t e = t' e) → g t = g t')
    (t₂ : E → Fin n) :
    ∑ t ∈ box (N.outs v) t₂, (∑ t₁ ∈ box (N.ins v) t, Tf N T v t₁ * g t₁) ^ 2
      ≤ D ^ 2 * ∑ t ∈ box (N.ins v) t₂, (g t) ^ 2 := by
  set w : (E → Fin n) → ℝ := fun t => ∑ t₁ ∈ box (N.ins v) t, Tf N T v t₁ * g t₁ with hw_def
  have hw : ∀ t t', (∀ e, e ∉ N.ins v → t e = t' e) → w t = w t' := by
    intro t t' h
    simp only [hw_def]
    rw [box_congr h]
  set L := ∑ t ∈ box (N.outs v) t₂, (w t) ^ 2 with hL_def
  set G := ∑ t ∈ box (N.ins v) t₂, (g t) ^ 2 with hG_def
  have hL : L = ∑ t ∈ box (N.inc v) t₂, Tf N T v t * g t * w t := by
    rw [hL_def, inc_eq N v, sum_box_union (disj_outs_ins N v)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sq]
    nth_rewrite 1 [show w t = ∑ t₁ ∈ box (N.ins v) t, Tf N T v t₁ * g t₁ from rfl]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
    rw [hw t t₁ fun e he => ((mem_box.1 ht₁) e he).symm]
  -- the three parametrisations
  set U : Finset (N.inc v) := (univ : Finset (N.inc v)).filter (fun e => N.head e.1 = v)
    with hU_def
  have hmemU : ∀ a : N.inc v, a ∈ U ↔ N.head a.1 = v := by
    intro a
    simp [hU_def]
  have hmemUc : ∀ a : N.inc v, a ∈ Uᶜ ↔ N.tail a.1 = v := by
    intro a
    rw [Finset.mem_compl, hmemU]
    rcases (mem_inc N).1 a.2 with h | h
    · exact ⟨fun h' => absurd h h', fun h' => absurd (h'.trans h.symm) (N.ne a.1)⟩
    · exact ⟨fun _ => h, fun _ h' => N.ne a.1 (h.trans h'.symm)⟩
  have hinsinc : ∀ {e}, e ∈ N.ins v → e ∈ N.inc v := fun h => mem_union_left _ h
  have houtsinc : ∀ {e}, e ∈ N.outs v → e ∈ N.inc v := fun h => mem_union_right _ h
  let fillU : (U → Fin n) → (E → Fin n) := fun s e =>
    if h : e ∈ N.ins v then s ⟨⟨e, hinsinc h⟩, (hmemU _).2 ((mem_ins N).1 h)⟩ else t₂ e
  let fillC : ((Uᶜ : Finset (N.inc v)) → Fin n) → (E → Fin n) := fun s e =>
    if h : e ∈ N.outs v then s ⟨⟨e, houtsinc h⟩, (hmemUc _).2 ((mem_outs N).1 h)⟩ else t₂ e
  let fillI : (N.inc v → Fin n) → (E → Fin n) := fun s e =>
    if h : e ∈ N.inc v then s ⟨e, h⟩ else t₂ e
  have eU : ∑ s : U → Fin n, (g (fillU s)) ^ 2 = G := by
    refine sum_box_param t₂ (fun a => a.1.1) ?_ fillU ?_ ?_ (fun t => (g t) ^ 2)
    · intro e he
      exact ⟨⟨⟨e, hinsinc he⟩, (hmemU _).2 ((mem_ins N).1 he)⟩, rfl⟩
    · intro s a
      have ha : a.1.1 ∈ N.ins v := (mem_ins N).2 ((hmemU _).1 a.2)
      simp only [fillU, dite_eq_left ha]
    · intro s e he
      simp only [fillU, dite_eq_right he]
  have eC : ∑ s : (Uᶜ : Finset (N.inc v)) → Fin n, (w (fillC s)) ^ 2 = L := by
    refine sum_box_param t₂ (fun a => a.1.1) ?_ fillC ?_ ?_ (fun t => (w t) ^ 2)
    · intro e he
      exact ⟨⟨⟨e, houtsinc he⟩, (hmemUc _).2 ((mem_outs N).1 he)⟩, rfl⟩
    · intro s a
      have ha : a.1.1 ∈ N.outs v := (mem_outs N).2 ((hmemUc _).1 a.2)
      simp only [fillC, dite_eq_left ha]
    · intro s e he
      simp only [fillC, dite_eq_right he]
  have eI : ∑ x : N.inc v → Fin n, T v x * g (fillU (fun a => x a)) * w (fillC (fun a => x a))
      = L := by
    rw [hL]
    rw [← sum_box_param t₂ (fun a => a.1) (fun e he => ⟨⟨e, he⟩, rfl⟩) fillI
      (fun s a => by simp only [fillI, dite_eq_left a.2])
      (fun s e he => by simp only [fillI, dite_eq_right he])
      (fun t => Tf N T v t * g t * w t)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : Tf N T v (fillI x) = T v x := by
      unfold Tf
      congr 1
      funext e
      simp only [fillI, dite_eq_left e.2]
    have h2 : g (fillU (fun a => x a)) = g (fillI x) := by
      refine hg _ _ fun e he => ?_
      by_cases hi : e ∈ N.ins v
      · simp only [fillU, fillI, dite_eq_left hi, dite_eq_left (hinsinc hi)]
      · have hc : e ∉ N.inc v := by
          rw [inc_eq N v, Finset.mem_union, not_or]
          exact ⟨he, hi⟩
        simp only [fillU, fillI, dite_eq_right hi, dite_eq_right hc]
    have h3 : w (fillC (fun a => x a)) = w (fillI x) := by
      refine hw _ _ fun e he => ?_
      by_cases ho : e ∈ N.outs v
      · simp only [fillC, fillI, dite_eq_left ho, dite_eq_left (houtsinc ho)]
      · have hc : e ∉ N.inc v := by
          rw [inc_eq N v, Finset.mem_union, not_or]
          exact ⟨ho, he⟩
        simp only [fillC, fillI, dite_eq_right ho, dite_eq_right hc]
    rw [h1, h2, h3]
  have key := hT (fun s => g (fillU s)) (fun s => w (fillC s))
  rw [eI] at key
  unfold frob at key
  rw [eU, eC] at key
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hLle : L ≤ D * Real.sqrt G * Real.sqrt L := le_trans (le_abs_self L) key
  rcases hL0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) hG0
  · have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hpos
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0
    have hsG : Real.sqrt G * Real.sqrt G = G := Real.mul_self_sqrt hG0
    have h1 : Real.sqrt L ≤ D * Real.sqrt G := by
      by_contra hc
      push Not at hc
      have : D * Real.sqrt G * Real.sqrt L < Real.sqrt L * Real.sqrt L :=
        mul_lt_mul_of_pos_right hc hsL
      linarith
    have h2 : (Real.sqrt L) ^ 2 ≤ (D * Real.sqrt G) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    calc L = (Real.sqrt L) ^ 2 := by rw [sq, hsq]
      _ ≤ (D * Real.sqrt G) ^ 2 := h2
      _ = D ^ 2 * G := by rw [mul_pow, sq (Real.sqrt G), hsG]

variable (N T φ) (Dv : V → ℝ) (Φ : ℕ → ℝ)

/-- The invariant: the `ℓ²` norm of the state on the live edges is bounded by the product of the
costs of the applied operations. -/
def Claim (SV : Finset V) (SP : Finset ℕ) : Prop :=
  ∀ t₀ : E → Fin n, ∑ t ∈ box (live N SV) t₀, (alpha N T φ SV SP t) ^ 2
    ≤ ((∏ v ∈ SV, Dv v) * ∏ b ∈ SP, Φ b) ^ 2

variable {N T φ Dv Φ}

lemma claim_empty : Claim N T φ Dv Φ ∅ ∅ := by
  intro t₀
  have hl : live N (∅ : Finset V) = ∅ := by ext e; simp [mem_live]
  have hd : dead N (∅ : Finset V) = ∅ := by ext e; simp [mem_dead]
  simp [hl, hd, box_empty, alpha, prodS]

lemma claim_insertP (hφ : ∀ b t t', (∀ e, N.col e = b → t e = t' e) → φ b t = φ b t')
    (hΦ0 : ∀ b, 0 ≤ Φ b) (hΦ : ∀ b t, |φ b t| ≤ Φ b)
    {SV : Finset V} {SP : Finset ℕ} (hC : Closed N SV SP) {b : ℕ} (hb : b ∉ SP)
    (h : Claim N T φ Dv Φ SV SP) : Claim N T φ Dv Φ SV (insert b SP) := by
  intro t₀
  have hrw : ∀ t, (alpha N T φ SV (insert b SP) t) ^ 2 = (φ b t) ^ 2 * (alpha N T φ SV SP t) ^ 2 := by
    intro t
    rw [alpha_insertP hφ hC hb, mul_pow]
  simp_rw [hrw]
  calc ∑ t ∈ box (live N SV) t₀, (φ b t) ^ 2 * (alpha N T φ SV SP t) ^ 2
      ≤ ∑ t ∈ box (live N SV) t₀, (Φ b) ^ 2 * (alpha N T φ SV SP t) ^ 2 := by
        refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [sq_le_sq, abs_of_nonneg (hΦ0 b)]
        exact hΦ b t
    _ = (Φ b) ^ 2 * ∑ t ∈ box (live N SV) t₀, (alpha N T φ SV SP t) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (Φ b) ^ 2 * ((∏ v ∈ SV, Dv v) * ∏ b ∈ SP, Φ b) ^ 2 :=
        mul_le_mul_of_nonneg_left (h t₀) (sq_nonneg _)
    _ = ((∏ v ∈ SV, Dv v) * ∏ b ∈ insert b SP, Φ b) ^ 2 := by
        rw [Finset.prod_insert hb]
        ring

lemma claim_insertV (hφ : ∀ b t t', (∀ e, N.col e = b → t e = t' e) → φ b t = φ b t')
    {SV : Finset V} {SP : Finset ℕ} (hC : Closed N SV SP) (hC' : Closed N (insert v SV) SP)
    (hv : v ∉ SV)
    (hT : FlatLe (T v) ((univ : Finset (N.inc v)).filter (fun e => N.head e.1 = v)) (Dv v))
    (h : Claim N T φ Dv Φ SV SP) : Claim N T φ Dv Φ (insert v SV) SP := by
  intro t₀
  set R := live N SV \ N.ins v with hR
  have hins_live : N.ins v ⊆ live N SV := by
    intro e he
    rw [mem_ins] at he
    rw [mem_live]
    refine ⟨?_, he ▸ hv⟩
    have h1 : N.tail e ∈ insert v SV := (hC' e).2 ((hC' e).1 (by rw [he]; exact mem_insert_self _ _))
    rcases Finset.mem_insert.1 h1 with h2 | h2
    · exact absurd (h2.trans he.symm) (N.ne e)
    · exact h2
  have hlive : live N SV = R ∪ N.ins v := (Finset.sdiff_union_of_subset hins_live).symm
  have hdisjR : Disjoint R (N.ins v) := Finset.sdiff_disjoint
  have hlive' : live N (insert v SV) = R ∪ N.outs v := by
    ext e
    simp only [mem_live, hR, Finset.mem_union, Finset.mem_sdiff, mem_ins, mem_outs,
      Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      push Not at h2
      rcases h1 with h1 | h1
      · exact Or.inr h1
      · exact Or.inl ⟨⟨h1, h2.2⟩, h2.1⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | h1)
      · exact ⟨Or.inr h1, by push Not; exact ⟨h3, h2⟩⟩
      · refine ⟨Or.inl h1, ?_⟩
        push Not
        refine ⟨fun h' => N.ne e (h1.trans h'.symm), fun h' => hv ?_⟩
        rw [← h1]
        exact (hC e).2 ((hC e).1 h')
  have hdisjR' : Disjoint R (N.outs v) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [hR, Finset.mem_sdiff, mem_live] at h1
    rw [mem_outs] at h2
    exact hv (h2 ▸ h1.1.1)
  have hg : ∀ t t', (∀ e, e ∉ N.outs v → t e = t' e) →
      alpha N T φ SV SP t = alpha N T φ SV SP t' := by
    intro t t' htt
    refine alpha_congr hφ hC fun e he => htt e fun ho => ?_
    rw [mem_outs] at ho
    rw [mem_live] at he
    exact hv (ho ▸ he.1)
  calc ∑ t ∈ box (live N (insert v SV)) t₀, (alpha N T φ (insert v SV) SP t) ^ 2
      = ∑ t₂ ∈ box R t₀, ∑ t ∈ box (N.outs v) t₂,
          (∑ t₁ ∈ box (N.ins v) t, Tf N T v t₁ * alpha N T φ SV SP t₁) ^ 2 := by
        rw [hlive', sum_box_union hdisjR']
        simp_rw [alpha_insertV hC hv]
    _ ≤ ∑ t₂ ∈ box R t₀, (Dv v) ^ 2 * ∑ t ∈ box (N.ins v) t₂, (alpha N T φ SV SP t) ^ 2 :=
        Finset.sum_le_sum fun t₂ _ => op_bound v (Dv v) hT _ hg t₂
    _ = (Dv v) ^ 2 * ∑ t ∈ box (live N SV) t₀, (alpha N T φ SV SP t) ^ 2 := by
        rw [hlive, sum_box_union hdisjR, Finset.mul_sum]
    _ ≤ (Dv v) ^ 2 * ((∏ v ∈ SV, Dv v) * ∏ b ∈ SP, Φ b) ^ 2 :=
        mul_le_mul_of_nonneg_left (h t₀) (sq_nonneg _)
    _ = ((∏ v ∈ insert v SV, Dv v) * ∏ b ∈ SP, Φ b) ^ 2 := by
        rw [Finset.prod_insert hv]
        ring

lemma claim_all
    (hT : ∀ v, FlatLe (T v) ((univ : Finset (N.inc v)).filter (fun e => N.head e.1 = v)) (Dv v))
    (hφ : ∀ b t t', (∀ e, N.col e = b → t e = t' e) → φ b t = φ b t')
    (hΦ0 : ∀ b, 0 ≤ Φ b) (hΦ : ∀ b t, |φ b t| ≤ Φ b) :
    ∀ k, ∀ (SV : Finset V) (SP : Finset ℕ), SV.card + SP.card = k → Closed N SV SP →
      Claim N T φ Dv Φ SV SP := by
  intro k
  induction k with
  | zero =>
    intro SV SP hk _
    have h1 : SV = ∅ := Finset.card_eq_zero.1 (by omega)
    have h2 : SP = ∅ := Finset.card_eq_zero.1 (by omega)
    subst h1 h2
    exact claim_empty
  | succ k ih =>
    intro SV SP hk hC
    by_cases hcase : ∃ b ∈ SP, ∀ v ∈ SV, N.cut v < b
    · obtain ⟨b, hb, hbv⟩ := hcase
      have hC' : Closed N SV (SP.erase b) := by
        intro e
        refine ⟨fun he => ?_, fun he => (hC e).2 (Finset.mem_of_mem_erase he)⟩
        refine Finset.mem_erase.2 ⟨fun hcb => ?_, (hC e).1 he⟩
        have := hbv _ he
        have := (N.compat e).2
        omega
      have hcard : SV.card + (SP.erase b).card = k := by
        rw [Finset.card_erase_of_mem hb]
        have := Finset.card_pos.2 ⟨b, hb⟩
        omega
      have := claim_insertP hφ hΦ0 hΦ hC' (Finset.notMem_erase b SP) (ih SV (SP.erase b) hcard hC')
      rwa [Finset.insert_erase hb] at this
    · push Not at hcase
      have hSV : SV.Nonempty := by
        rcases Finset.eq_empty_or_nonempty SV with h | h
        · rcases Finset.eq_empty_or_nonempty SP with h' | ⟨b, hb⟩
          · subst h h'
            simp at hk
          · obtain ⟨v, hv, _⟩ := hcase b hb
            subst h
            simp at hv
        · exact h
      obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image SV N.cut hSV
      have hbv : ∀ b ∈ SP, b ≤ N.cut v := by
        intro b hb
        obtain ⟨v', hv', hle⟩ := hcase b hb
        exact le_trans hle (hvmax v' hv')
      have hC' : Closed N (SV.erase v) SP := by
        intro e
        refine ⟨fun he => (hC e).1 (Finset.mem_of_mem_erase he), fun he => ?_⟩
        refine Finset.mem_erase.2 ⟨fun htv => ?_, (hC e).2 he⟩
        have h1 := hbv _ he
        have h2 := (N.compat e).1
        rw [htv] at h2
        omega
      have hcard : (SV.erase v).card + SP.card = k := by
        rw [Finset.card_erase_of_mem hv]
        have := Finset.card_pos.2 ⟨v, hv⟩
        omega
      have hC'' : Closed N (insert v (SV.erase v)) SP := by
        rwa [Finset.insert_erase hv]
      have := claim_insertV hφ hC' hC'' (Finset.notMem_erase v SV) (hT v)
        (ih (SV.erase v) SP hcard hC')
      rwa [Finset.insert_erase hv] at this

end OC

open OC in
theorem ordered_contraction (N : ONet p E V) (T : (v : V) → (N.inc v → Fin n) → ℝ) (Dv : V → ℝ)
    (hD : ∀ v, 0 ≤ Dv v)
    (hT : ∀ v, FlatLe (T v) ((univ : Finset (N.inc v)).filter (fun e => N.head e.1 = v)) (Dv v))
    (φ : ℕ → (E → Fin n) → ℝ) (hφ : ∀ b t t', (∀ e, N.col e = b → t e = t' e) → φ b t = φ b t')
    (Φ : ℕ → ℝ) (hΦ0 : ∀ b, 0 ≤ Φ b) (hΦ : ∀ b t, |φ b t| ≤ Φ b) :
    |∑ t : E → Fin n, (∏ b ∈ Finset.Icc 1 p, φ b t) * ∏ v, T v (fun e => t e)|
      ≤ (∏ v, Dv v) * ∏ b ∈ Finset.Icc 1 p, Φ b := by
  have hX : 0 ≤ (∏ v, Dv v) * ∏ b ∈ Finset.Icc 1 p, Φ b :=
    mul_nonneg (Finset.prod_nonneg fun v _ => hD v) (Finset.prod_nonneg fun b _ => hΦ0 b)
  rcases isEmpty_or_nonempty (E → Fin n) with hE | ⟨⟨t₀⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty, abs_zero]
    exact hX
  have hC : Closed N (univ : Finset V) (Finset.Icc 1 p) := by
    intro e
    exact ⟨fun _ => Finset.mem_Icc.2 ⟨N.col_pos e, N.col_le e⟩, fun _ => mem_univ _⟩
  have h := claim_all hT hφ hΦ0 hΦ _ univ (Finset.Icc 1 p) rfl hC t₀
  have hl : live N (univ : Finset V) = ∅ := by ext e; simp [mem_live]
  have hd : dead N (univ : Finset V) = univ := by ext e; simp [mem_dead]
  rw [hl, box_empty, Finset.sum_singleton] at h
  have h2 : alpha N T φ univ (Finset.Icc 1 p) t₀ =
      ∑ t : E → Fin n, (∏ b ∈ Finset.Icc 1 p, φ b t) * ∏ v, T v (fun e => t e) := by
    unfold alpha
    rw [hd, box_univ]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold prodS Tf
    ring
  rw [← h2]
  have := sq_le_sq.1 h
  rwa [abs_of_nonneg hX] at this

/-! ## 2. Orientation of the bipartite multigraph -/

namespace Orient

variable {γ W : Type*} [Fintype γ] [DecidableEq γ] [Fintype W] [DecidableEq W] (a b : γ → W)

/-- Tail and head of an edge under the orientation `dir` (`true`: from `a` to `b`). -/
def tl (dir : γ → Bool) (q : γ) : W := if dir q then a q else b q
def hd (dir : γ → Bool) (q : γ) : W := if dir q then b q else a q

/-- Vertices touched by a set of edges. -/
def Vof (F : Finset γ) : Finset W := F.image a ∪ F.image b

/-- Degree in the multigraph with edge set `F`. -/
def deg (F : Finset γ) (x : W) : ℕ := (F.filter (fun q => a q = x ∨ b q = x)).card

/-- Hereditary forest condition: every nonempty edge set touches more vertices than it has edges. -/
def Forest (F : Finset γ) : Prop := ∀ G ⊆ F, G.Nonempty → G.card < (Vof a b G).card

variable {a b}

lemma tl_inc (dir : γ → Bool) (q : γ) : a q = tl a b dir q ∨ b q = tl a b dir q := by
  unfold tl; cases dir q <;> simp

lemma hd_inc (dir : γ → Bool) (q : γ) : a q = hd a b dir q ∨ b q = hd a b dir q := by
  unfold hd; cases dir q <;> simp

lemma tl_ne_hd (hab : ∀ q, a q ≠ b q) (dir : γ → Bool) (q : γ) : tl a b dir q ≠ hd a b dir q := by
  unfold tl hd; cases dir q <;> simp [hab q, (hab q).symm]

lemma inc_tl_or_hd (dir : γ → Bool) {q : γ} {x : W} (h : a q = x ∨ b q = x) :
    x = tl a b dir q ∨ x = hd a b dir q := by
  unfold tl hd; cases dir q <;> simp <;> tauto

lemma mem_Vof {F : Finset γ} {x : W} : x ∈ Vof a b F ↔ ∃ q ∈ F, a q = x ∨ b q = x := by
  simp only [Vof, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
    · exact ⟨q, hq, Or.inl h⟩
    · exact ⟨q, hq, Or.inr h⟩
  · rintro ⟨q, hq, h | h⟩
    · exact Or.inl ⟨q, hq, h⟩
    · exact Or.inr ⟨q, hq, h⟩

lemma Vof_insert (q : γ) (F : Finset γ) :
    Vof a b (insert q F) = insert (a q) (insert (b q) (Vof a b F)) := by
  ext x
  simp only [Vof, Finset.mem_union, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro (⟨q', h1 | h1, h2⟩ | ⟨q', h1 | h1, h2⟩)
    · subst h1; exact Or.inl h2.symm
    · exact Or.inr (Or.inr (Or.inl ⟨q', h1, h2⟩))
    · subst h1; exact Or.inr (Or.inl h2.symm)
    · exact Or.inr (Or.inr (Or.inr ⟨q', h1, h2⟩))
  · rintro (h | h | ⟨q', h1, h2⟩ | ⟨q', h1, h2⟩)
    · exact Or.inl ⟨q, Or.inl rfl, h.symm⟩
    · exact Or.inr ⟨q, Or.inl rfl, h.symm⟩
    · exact Or.inl ⟨q', Or.inr h1, h2⟩
    · exact Or.inr ⟨q', Or.inr h1, h2⟩

lemma card_Vof_le (F : Finset γ) : (Vof a b F).card ≤ 2 * F.card := by
  unfold Vof
  calc (F.image a ∪ F.image b).card ≤ (F.image a).card + (F.image b).card := card_union_le _ _
    _ ≤ F.card + F.card := add_le_add card_image_le card_image_le
    _ = 2 * F.card := by ring

lemma handshake (hab : ∀ q, a q ≠ b q) (F : Finset γ) :
    ∑ x ∈ Vof a b F, deg a b F x = 2 * F.card := by
  unfold deg
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have h : ∀ q ∈ F, ∑ x ∈ Vof a b F, (if a q = x ∨ b q = x then 1 else 0) = 2 := by
    intro q hq
    rw [← Finset.card_filter]
    have : (Vof a b F).filter (fun x => a q = x ∨ b q = x) = {a q, b q} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact ⟨mem_Vof.2 ⟨q, hq, Or.inl h.symm⟩, Or.inl h.symm⟩
        · exact ⟨mem_Vof.2 ⟨q, hq, Or.inr h.symm⟩, Or.inr h.symm⟩
    rw [this, Finset.card_pair (hab q)]
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm]

lemma exists_leaf (hab : ∀ q, a q ≠ b q) {F : Finset γ} (hcard : F.card < (Vof a b F).card)
    (v₀ : W) : ∃ u ∈ Vof a b F, u ≠ v₀ ∧ deg a b F u = 1 := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ u ∈ Vof a b F, 1 ≤ deg a b F u := by
    intro u hu
    obtain ⟨q, hq, h⟩ := mem_Vof.1 hu
    exact Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨hq, h⟩⟩
  have h2 : ∀ u ∈ (Vof a b F).erase v₀, 2 ≤ deg a b F u := by
    intro u hu
    obtain ⟨hne, hu⟩ := Finset.mem_erase.1 hu
    have := hpos u hu
    have := hcon u hu hne
    omega
  set S := ∑ x ∈ (Vof a b F).erase v₀, deg a b F x with hS
  have hsum : 2 * ((Vof a b F).erase v₀).card ≤ S := by
    have := Finset.card_nsmul_le_sum _ _ 2 h2
    rw [smul_eq_mul, mul_comm] at this
    exact this
  by_cases hv : v₀ ∈ Vof a b F
  · have htot : deg a b F v₀ + S = 2 * F.card := by
      rw [hS, Finset.add_sum_erase _ _ hv]
      exact handshake hab F
    have := hpos v₀ hv
    rw [Finset.card_erase_of_mem hv] at hsum
    have : 1 ≤ (Vof a b F).card := Finset.card_pos.2 ⟨v₀, hv⟩
    omega
  · have htot : S = 2 * F.card := by
      rw [hS, Finset.erase_eq_of_notMem hv]
      exact handshake hab F
    rw [Finset.erase_eq_of_notMem hv] at hsum
    omega

/-- Leaf-removal induction: a forest admits an orientation with prescribed directions at `v₀` in
which every other vertex is a source or a sink. -/
theorem orient_forest (hab : ∀ q, a q ≠ b q) (v₀ : W) (P : γ → Prop) [DecidablePred P] :
    ∀ F : Finset γ, Forest a b F →
      ∃ dir : γ → Bool, (∀ q ∈ F, (a q = v₀ ∨ b q = v₀) → (tl a b dir q = v₀ ↔ P q)) ∧
        (∀ u, u ≠ v₀ → ∃ s : Bool, ∀ q ∈ F, (a q = u ∨ b q = u) → (tl a b dir q = u ↔ s = true)) := by
  suffices H : ∀ k (F : Finset γ), F.card = k → Forest a b F →
      ∃ dir : γ → Bool, (∀ q ∈ F, (a q = v₀ ∨ b q = v₀) → (tl a b dir q = v₀ ↔ P q)) ∧
        (∀ u, u ≠ v₀ → ∃ s : Bool, ∀ q ∈ F, (a q = u ∨ b q = u) → (tl a b dir q = u ↔ s = true)) from
    fun F hF => H _ F rfl hF
  intro k
  induction k with
  | zero =>
    intro F hF _
    have : F = ∅ := Finset.card_eq_zero.1 hF
    subst this
    exact ⟨fun _ => true, by simp, fun u _ => ⟨true, by simp⟩⟩
  | succ k ih =>
    intro F hFk hF
    have hne : F.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨u, _, huv, hdeg⟩ := exists_leaf hab (hF F subset_rfl hne) v₀
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 hdeg
    have heF : e ∈ F ∧ (a e = u ∨ b e = u) := by
      have : e ∈ F.filter (fun q => a q = u ∨ b q = u) := by rw [he]; exact mem_singleton_self e
      exact Finset.mem_filter.1 this
    have huniq : ∀ q ∈ F, (a q = u ∨ b q = u) → q = e := by
      intro q hq h
      have : q ∈ F.filter (fun q => a q = u ∨ b q = u) := Finset.mem_filter.2 ⟨hq, h⟩
      rw [he] at this
      exact mem_singleton.1 this
    have hF' : Forest a b (F.erase e) := fun G hG hGne => hF G (hG.trans (erase_subset _ _)) hGne
    have hk : (F.erase e).card = k := by rw [Finset.card_erase_of_mem heF.1]; omega
    obtain ⟨dir', h1', h2'⟩ := ih (F.erase e) hk hF'
    set w := if a e = u then b e else a e with hw_def
    have hwu : w ≠ u := by
      rw [hw_def]
      split_ifs with h
      · rw [← h]; exact (hab e).symm
      · exact h
    have hinc_e : ∀ x, (a e = x ∨ b e = x) → x = u ∨ x = w := by
      intro x hx
      rw [hw_def]
      split_ifs with h
      · rcases hx with hx | hx
        · exact Or.inl (hx.symm.trans h)
        · exact Or.inr hx.symm
      · rcases heF.2 with h' | h'
        · exact absurd h' h
        · rcases hx with hx | hx
          · exact Or.inr hx.symm
          · exact Or.inl (hx.symm.trans h')
    have hwinc : a e = w ∨ b e = w := by
      rw [hw_def]; split_ifs <;> simp
    have hmemF' : ∀ q ∈ F, q ≠ e → q ∈ F.erase e := fun q hq hqe => Finset.mem_erase.2 ⟨hqe, hq⟩
    -- the value on the leaf edge
    have upd_ne : ∀ (val : Bool) q, q ≠ e → tl a b (Function.update dir' e val) q = tl a b dir' q := by
      intro val q hq
      simp [tl, Function.update_of_ne hq]
    have upd_eq : ∀ (val : Bool), tl a b (Function.update dir' e val) e =
        if val then a e else b e := by
      intro val
      simp [tl]
    by_cases hw0 : w = v₀
    · refine ⟨Function.update dir' e (decide ((a e = v₀) ↔ P e)), ?_, ?_⟩
      · intro q hq hqv
        by_cases hqe : q = e
        · subst hqe
          rw [upd_eq]
          by_cases ha : a q = v₀
          · have hb' : b q ≠ v₀ := fun h => hab q (ha.trans h.symm)
            by_cases hp : P q <;> simp [ha, hp, hb']
          · have hb : b q = v₀ := hqv.resolve_left ha
            by_cases hp : P q
            · simp [ha, hp, hb]
            · simp [ha, hp]
        · rw [upd_ne _ q hqe]
          exact h1' q (hmemF' q hq hqe) hqv
      · intro x hx
        by_cases hxu : x = u
        · subst hxu
          refine ⟨decide (tl a b (Function.update dir' e (decide ((a e = v₀) ↔ P e))) e = x), ?_⟩
          intro q hq hqx
          have := huniq q hq hqx
          subst this
          simp
        · obtain ⟨s, hs⟩ := h2' x hx
          refine ⟨s, fun q hq hqx => ?_⟩
          by_cases hqe : q = e
          · subst hqe
            rcases hinc_e x hqx with h | h
            · exact absurd h hxu
            · exact absurd (h.trans hw0) hx
          · rw [upd_ne _ q hqe]
            exact hs q (hmemF' q hq hqe) hqx
    · obtain ⟨sw, hsw⟩ := h2' w hw0
      refine ⟨Function.update dir' e (decide ((a e = w) ↔ sw = true)), ?_, ?_⟩
      · intro q hq hqv
        by_cases hqe : q = e
        · subst hqe
          rcases hinc_e v₀ hqv with h | h
          · exact absurd h.symm huv
          · exact absurd h.symm hw0
        · rw [upd_ne _ q hqe]
          exact h1' q (hmemF' q hq hqe) hqv
      · intro x hx
        by_cases hxu : x = u
        · subst hxu
          refine ⟨decide (tl a b (Function.update dir' e (decide ((a e = w) ↔ sw = true))) e = x), ?_⟩
          intro q hq hqx
          have := huniq q hq hqx
          subst this
          simp
        · by_cases hxw : x = w
          · rw [hxw]
            refine ⟨sw, fun q hq hqx => ?_⟩
            by_cases hqe : q = e
            · subst hqe
              rw [upd_eq]
              by_cases ha : a q = w
              · have hb : b q ≠ w := fun h => hab q (ha.trans h.symm)
                cases sw <;> simp [ha, hb]
              · have hb : b q = w := hwinc.resolve_left ha
                cases sw <;> simp [ha, hb]
            · rw [upd_ne _ q hqe]
              exact hsw q (hmemF' q hq hqe) hqx
          · obtain ⟨s, hs⟩ := h2' x hx
            refine ⟨s, fun q hq hqx => ?_⟩
            by_cases hqe : q = e
            · subst hqe
              rcases hinc_e x hqx with h | h
              · exact absurd h hxu
              · exact absurd h hxw
            · rw [upd_ne _ q hqe]
              exact hs q (hmemF' q hq hqe) hqx

/-! ### Components read on the position graph -/

variable (G : SimpleGraph γ)

open Classical in
/-- The component of an edge, as a set of edges (positions). -/
def comp (q₀ : γ) : Finset γ := univ.filter (G.Reachable q₀)

variable {G}

lemma mem_comp {q₀ q : γ} : q ∈ comp G q₀ ↔ G.Reachable q₀ q := by simp [comp]

lemma comp_eq_iff {q q' : γ} : comp G q = comp G q' ↔ G.Reachable q q' := by
  constructor
  · intro h
    have : q' ∈ comp G q := by rw [h]; exact mem_comp.2 (SimpleGraph.Reachable.refl _)
    exact mem_comp.1 this
  · intro h
    ext r
    simp only [mem_comp]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- Counting in a connected multigraph: growing a nonempty edge set `F` inside a component, every
new vertex costs a new edge. -/
lemma comp_count (hG : ∀ q q', G.Adj q q' → a q = a q' ∨ b q = b q') (q₀ : γ) :
    ∀ F ⊆ comp G q₀, F.Nonempty →
      (Vof a b (comp G q₀)).card + F.card ≤ (comp G q₀).card + (Vof a b F).card := by
  set K := comp G q₀ with hK
  suffices H : ∀ m (F : Finset γ), F ⊆ K → F.Nonempty → (K \ F).card = m →
      (Vof a b K).card + F.card ≤ K.card + (Vof a b F).card from
    fun F h1 h2 => H _ F h1 h2 rfl
  intro m
  induction m with
  | zero =>
    intro F hFK _ hm
    have : K ⊆ F := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hm)
    have hKF : K = F := subset_antisymm this hFK
    rw [hKF]
    omega
  | succ m ih =>
    intro F hFK hne hm
    by_cases hsub : Vof a b K ⊆ Vof a b F
    · have := Finset.card_le_card hsub
      have := Finset.card_le_card hFK
      omega
    · obtain ⟨y, hyK, hyF⟩ := Finset.not_subset.1 hsub
      obtain ⟨qy, hqyK, hqy⟩ := mem_Vof.1 hyK
      have hqyF : qy ∉ F := fun h => hyF (mem_Vof.2 ⟨qy, h, hqy⟩)
      obtain ⟨qF, hqF⟩ := hne
      have hreach : G.Reachable qF qy := (mem_comp.1 (hFK hqF)).symm.trans (mem_comp.1 hqyK)
      obtain ⟨pw⟩ := hreach
      obtain ⟨d, _, hd1, hd2⟩ := pw.exists_boundary_dart (F : Set γ) hqF hqyF
      have hd1' : d.fst ∈ F := hd1
      have hd2' : d.snd ∉ F := hd2
      have hadj : G.Adj d.fst d.snd := d.adj
      have hqK : d.snd ∈ K := mem_comp.2 ((mem_comp.1 (hFK hd1')).trans hadj.reachable)
      have hF'K : insert d.snd F ⊆ K := Finset.insert_subset hqK hFK
      have hm' : (K \ insert d.snd F).card = m := by
        have : K \ insert d.snd F = (K \ F).erase d.snd := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
          tauto
        rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hqK, hd2'⟩), hm]
        rfl
      have h := ih (insert d.snd F) hF'K (Finset.insert_nonempty _ _) hm'
      rw [Finset.card_insert_of_notMem hd2'] at h
      have hV : (Vof a b (insert d.snd F)).card ≤ (Vof a b F).card + 1 := by
        rw [Vof_insert]
        rcases hG _ _ hadj with h' | h'
        · have hm : a d.snd ∈ insert (b d.snd) (Vof a b F) :=
            Finset.mem_insert_of_mem (mem_Vof.2 ⟨d.fst, hd1', Or.inl h'⟩)
          rw [Finset.insert_eq_of_mem hm]
          exact Finset.card_insert_le _ _
        · have hm : b d.snd ∈ Vof a b F := mem_Vof.2 ⟨d.fst, hd1', Or.inr h'⟩
          rw [Finset.insert_eq_of_mem hm]
          exact Finset.card_insert_le _ _
      omega

/-- A multicoloured component has a vertex with two incident edges of different colours. -/
lemma exists_root (hG : ∀ q q', G.Adj q q' → a q = a q' ∨ b q = b q') (col : γ → ℕ) (q₀ : γ)
    (hfm : ∃ q', G.Reachable q₀ q' ∧ col q' ≠ col q₀) :
    ∃ v₀ : W, ∃ x ∈ comp G q₀, ∃ y ∈ comp G q₀,
      (a x = v₀ ∨ b x = v₀) ∧ (a y = v₀ ∨ b y = v₀) ∧ col x < col y := by
  obtain ⟨q', ⟨pw⟩, hc⟩ := hfm
  obtain ⟨d, hd, hd1, hd2⟩ :=
    pw.exists_boundary_dart {x | col x = col q₀} (show col q₀ = col q₀ from rfl) hc
  have hd1' : col d.fst = col q₀ := hd1
  have hd2' : ¬ col d.snd = col q₀ := hd2
  have hx : d.fst ∈ comp G q₀ := mem_comp.2
    (SimpleGraph.Walk.reachable_of_mem_support pw.start_mem_support
      (pw.dart_fst_mem_support_of_mem_darts hd))
  have hy : d.snd ∈ comp G q₀ := mem_comp.2 ((mem_comp.1 hx).trans d.adj.reachable)
  have hne : col d.fst ≠ col d.snd := fun h => hd2' (h ▸ hd1')
  rcases hG _ _ d.adj with h | h
  · rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨a d.fst, d.fst, hx, d.snd, hy, Or.inl rfl, Or.inl h.symm, hl⟩
    · exact ⟨a d.fst, d.snd, hy, d.fst, hx, Or.inl h.symm, Or.inl rfl, hl⟩
  · rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨b d.fst, d.fst, hx, d.snd, hy, Or.inr rfl, Or.inr h.symm, hl⟩
    · exact ⟨b d.fst, d.snd, hy, d.fst, hx, Or.inr h.symm, Or.inr rfl, hl⟩

/-- The orientation theorem on an abstract bipartite multigraph whose components are read on a
graph `G` of edges sharing a vertex. -/
theorem orient_main (hab : ∀ q q', a q ≠ b q')
    (hG : ∀ q q', G.Adj q q' → a q = a q' ∨ b q = b q')
    (hG' : ∀ q q', q ≠ q' → (a q = a q' ∨ b q = b q') → G.Adj q q')
    (hcov : ∀ x : W, ∃ q, a q = x ∨ b q = x) (p : ℕ) (col : γ → ℕ) (hcol : ∀ q, col q < p)
    (hfm : ∀ q, ∃ q', G.Reachable q q' ∧ col q' ≠ col q) :
    ∃ (dir : γ → Bool) (cut : W → ℕ),
      (∀ q, cut (tl a b dir q) ≤ col q ∧ col q < cut (hd a b dir q)) ∧
      (univ.filter (fun x => (∀ q, hd a b dir q ≠ x) ∨ (∀ q, tl a b dir q ≠ x))).card
        ≤ Fintype.card γ := by
  classical
  have hab' : ∀ q, a q ≠ b q := fun q => hab q q
  rcases isEmpty_or_nonempty W with hW | hW
  · refine ⟨fun _ => true, fun _ => 0, fun q => (hW.false (a q)).elim, ?_⟩
    simp [Finset.univ_eq_empty]
  have hsame : ∀ {q q' : γ} {x : W}, (a q = x ∨ b q = x) → (a q' = x ∨ b q' = x) →
      comp G q = comp G q' := by
    intro q q' x h h'
    rw [comp_eq_iff]
    by_cases hqq : q = q'
    · rw [hqq]
    · refine (hG' q q' hqq ?_).reachable
      rcases h with h | h <;> rcases h' with h' | h'
      · exact Or.inl (h.trans h'.symm)
      · exact absurd (h.trans h'.symm) (hab q q')
      · exact absurd (h'.trans h.symm) (hab q' q)
      · exact Or.inr (h.trans h'.symm)
  have hself : ∀ q, q ∈ comp G q := fun q => mem_comp.2 (SimpleGraph.Reachable.refl _)
  let RootOK : Finset γ → W × ℕ → Prop := fun C r => ∃ x ∈ C, ∃ y ∈ C,
    (a x = r.1 ∨ b x = r.1) ∧ (a y = r.1 ∨ b y = r.1) ∧ col x < col y ∧ r.2 = col y
  let root : Finset γ → W × ℕ := fun C => Classical.epsilon (RootOK C)
  have hroot : ∀ q, RootOK (comp G q) (root (comp G q)) := by
    intro q
    apply Classical.epsilon_spec
    obtain ⟨v₀, x, hx, y, hy, h1, h2, h3⟩ := exists_root hG col q (hfm q)
    exact ⟨(v₀, col y), x, hx, y, hy, h1, h2, h3, rfl⟩
  let OrientOK : Finset γ → (W × ℕ) → (γ → Bool) → Prop := fun C r dir =>
    (∀ q ∈ C, (a q = r.1 ∨ b q = r.1) → (tl a b dir q = r.1 ↔ r.2 ≤ col q)) ∧
    (∀ u, u ≠ r.1 → ∃ s : Bool, ∀ q ∈ C, (a q = u ∨ b q = u) → (tl a b dir q = u ↔ s = true))
  let odir : Finset γ → (γ → Bool) := fun C => Classical.epsilon (OrientOK C (root C))
  have hodir : ∀ q, Forest a b (comp G q) →
      OrientOK (comp G q) (root (comp G q)) (odir (comp G q)) := by
    intro q hF
    apply Classical.epsilon_spec
    exact orient_forest hab' (root (comp G q)).1 (fun q' => (root (comp G q)).2 ≤ col q') _ hF
  let dir : γ → Bool := fun q => if Forest a b (comp G q) then odir (comp G q) q else true
  let eq : W → γ := fun x => Classical.choose (hcov x)
  have heq : ∀ x, a (eq x) = x ∨ b (eq x) = x := fun x => Classical.choose_spec (hcov x)
  let cut : W → ℕ := fun x =>
    if Forest a b (comp G (eq x)) ∧ x = (root (comp G (eq x))).1 then (root (comp G (eq x))).2
    else if (∀ q, (a q = x ∨ b q = x) → tl a b dir q = x) then 0 else p
  have hcutr : ∀ x, Forest a b (comp G (eq x)) → x = (root (comp G (eq x))).1 →
      cut x = (root (comp G (eq x))).2 := by
    intro x h1 h2
    simp only [cut]
    rw [ite_eq_left ⟨h1, h2⟩]
  have hcut0 : ∀ x, ¬ (Forest a b (comp G (eq x)) ∧ x = (root (comp G (eq x))).1) →
      (∀ q, (a q = x ∨ b q = x) → tl a b dir q = x) → cut x = 0 := by
    intro x h1 h2
    simp only [cut]
    rw [ite_eq_right h1, ite_eq_left h2]
  have hcutp : ∀ x, ¬ (Forest a b (comp G (eq x)) ∧ x = (root (comp G (eq x))).1) →
      ¬ (∀ q, (a q = x ∨ b q = x) → tl a b dir q = x) → cut x = p := by
    intro x h1 h2
    simp only [cut]
    rw [ite_eq_right h1, ite_eq_right h2]
  refine ⟨dir, cut, ?_, ?_⟩
  · intro q
    have hCx : ∀ x, (a q = x ∨ b q = x) → comp G (eq x) = comp G q :=
      fun x hx => hsame (heq x) hx
    have htl := tl_inc (a := a) (b := b) dir q
    have hhd := hd_inc (a := a) (b := b) dir q
    have hne := tl_ne_hd hab' dir q
    by_cases hFC : Forest a b (comp G q)
    · have htlC : ∀ q', comp G q' = comp G q → tl a b dir q' = tl a b (odir (comp G q)) q' := by
        intro q' h
        have : dir q' = odir (comp G q) q' := by
          simp only [dir]
          rw [h, ite_eq_left hFC]
        simp only [tl, this]
      obtain ⟨hO1, hO2⟩ := hodir q hFC
      constructor
      · set x := tl a b dir q with hx
        have hcx := hCx x htl
        by_cases hxr : x = (root (comp G q)).1
        · rw [hcutr x (by rw [hcx]; exact hFC) (by rw [hcx]; exact hxr), hcx]
          have := (hO1 q (hself q) (hxr ▸ htl)).1
          rw [← htlC q rfl] at this
          exact this hxr
        · obtain ⟨s, hs⟩ := hO2 x hxr
          have hst : s = true := by
            have := (hs q (hself q) htl).1
            rw [← htlC q rfl] at this
            exact this rfl
          rw [hcut0 x (by rw [hcx]; exact fun h => hxr h.2) ?_]
          · exact Nat.zero_le _
          · intro q' hq'
            have hcq : comp G q' = comp G q := (hsame hq' htl)
            rw [htlC q' hcq]
            exact (hs q' (by rw [← hcq]; exact hself q') hq').2 hst
      · set y := hd a b dir q with hy
        have hcy := hCx y hhd
        by_cases hyr : y = (root (comp G q)).1
        · rw [hcutr y (by rw [hcy]; exact hFC) (by rw [hcy]; exact hyr), hcy]
          have h1 := hO1 q (hself q) (hyr ▸ hhd)
          rw [← htlC q rfl] at h1
          have : ¬ (root (comp G q)).2 ≤ col q := fun h => hne ((h1.2 h).trans hyr.symm)
          omega
        · rw [hcutp y (by rw [hcy]; exact fun h => hyr h.2) ?_]
          · exact hcol q
          · intro h
            exact hne (h q hhd)
    · have hdirC : ∀ q', comp G q' = comp G q → dir q' = true := by
        intro q' h
        simp only [dir]
        rw [h, ite_eq_right hFC]
      have htq : tl a b dir q = a q := by simp [tl, hdirC q rfl]
      have hhq : hd a b dir q = b q := by simp [hd, hdirC q rfl]
      rw [htq, hhq]
      constructor
      · rw [hcut0 (a q) (by rw [hCx (a q) (Or.inl rfl)]; exact fun h => hFC h.1) ?_]
        · exact Nat.zero_le _
        · intro q' hq'
          have ha : a q' = a q := hq'.resolve_right fun h => hab q q' h.symm
          have hcq : comp G q' = comp G q := hsame hq' (Or.inl rfl)
          simp [tl, hdirC q' hcq, ha]
      · rw [hcutp (b q) (by rw [hCx (b q) (Or.inr rfl)]; exact fun h => hFC h.1) ?_]
        · exact hcol q
        · intro h
          have := h q (Or.inr rfl)
          rw [htq] at this
          exact hab' q this
  · set Pu := univ.filter (fun x => (∀ q, hd a b dir q ≠ x) ∨ (∀ q, tl a b dir q ≠ x)) with hPu
    have hcount1 : Pu.card = ∑ C ∈ univ.image (comp G),
        (Pu.filter (fun x => comp G (eq x) = C)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_image_of_mem _ (mem_univ _))
    have hcount2 : Fintype.card γ = ∑ C ∈ univ.image (comp G),
        (univ.filter (fun q => comp G q = C)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun q _ => Finset.mem_image_of_mem _ (mem_univ _))
    rw [hcount1, hcount2]
    refine Finset.sum_le_sum fun C hC => ?_
    obtain ⟨q₀, _, rfl⟩ := Finset.mem_image.1 hC
    have hfib : univ.filter (fun q => comp G q = comp G q₀) = comp G q₀ := by
      ext q
      simp only [Finset.mem_filter, mem_univ, true_and, mem_comp, comp_eq_iff]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [hfib]
    have hsubV : Pu.filter (fun x => comp G (eq x) = comp G q₀) ⊆ Vof a b (comp G q₀) := by
      intro x hx
      have h := (Finset.mem_filter.1 hx).2
      exact mem_Vof.2 ⟨eq x, h ▸ hself (eq x), heq x⟩
    by_cases hFC : Forest a b (comp G q₀)
    · obtain ⟨xr, hxr, yr, hyr, h1, h2, h3, h4⟩ := hroot q₀
      obtain ⟨hO1, -⟩ := hodir q₀ hFC
      have htlC : ∀ q', q' ∈ comp G q₀ → tl a b dir q' = tl a b (odir (comp G q₀)) q' := by
        intro q' hq'
        have hc : comp G q' = comp G q₀ := (comp_eq_iff.2 (mem_comp.1 hq')).symm
        have : dir q' = odir (comp G q₀) q' := by
          simp only [dir]
          rw [hc, ite_eq_left hFC]
        simp only [tl, this]
      have hrnot : (root (comp G q₀)).1 ∉ Pu := by
        rw [hPu, Finset.mem_filter]
        push Not
        intro _
        refine ⟨⟨xr, ?_⟩, ⟨yr, ?_⟩⟩
        · have hx1 := hO1 xr hxr h1
          rw [← htlC xr hxr] at hx1
          have hnt : tl a b dir xr ≠ (root (comp G q₀)).1 := fun h => by
            have := hx1.1 h
            omega
          rcases inc_tl_or_hd dir h1 with h | h
          · exact absurd h.symm hnt
          · exact h.symm
        · have hy1 := hO1 yr hyr h2
          rw [← htlC yr hyr] at hy1
          exact hy1.2 (le_of_eq h4)
      have hsub2 : Pu.filter (fun x => comp G (eq x) = comp G q₀) ⊆
          (Vof a b (comp G q₀)).erase (root (comp G q₀)).1 := by
        intro x hx
        refine Finset.mem_erase.2 ⟨fun h => hrnot ?_, hsubV hx⟩
        rw [← h]
        exact (Finset.mem_filter.1 hx).1
      have hcl := comp_count hG q₀ {q₀}
        (Finset.singleton_subset_iff.2 (hself q₀)) (Finset.singleton_nonempty _)
      have hV1 := card_Vof_le (a := a) (b := b) ({q₀} : Finset γ)
      have hrV : (root (comp G q₀)).1 ∈ Vof a b (comp G q₀) := mem_Vof.2 ⟨yr, hyr, h2⟩
      rw [Finset.card_singleton] at hcl hV1
      calc _ ≤ _ := Finset.card_le_card hsub2
        _ = (Vof a b (comp G q₀)).card - 1 := Finset.card_erase_of_mem hrV
        _ ≤ (comp G q₀).card := by omega
    · unfold Forest at hFC
      push Not at hFC
      obtain ⟨F, hFsub, hFne, hFle⟩ := hFC
      have hcl := comp_count hG q₀ F hFsub hFne
      calc _ ≤ _ := Finset.card_le_card hsubV
        _ ≤ _ := by omega

end Orient

/-! ## 3. The pair-of-partitions network and Lemma 5 -/

/-- Each edge is incident to exactly two vertices, so incidences number `2|E|`. -/
lemma OC.sum_card_inc (N : ONet p E V) : ∑ v, (N.inc v).card = 2 * Fintype.card E := by
  have h : ∀ v, (N.inc v).card = ∑ e, if N.head e = v ∨ N.tail e = v then 1 else 0 := by
    intro v
    rw [← Finset.card_filter]
    congr 1
    ext e
    simp [OC.mem_inc]
  simp_rw [h]
  rw [Finset.sum_comm]
  have h2 : ∀ e, ∑ v, (if N.head e = v ∨ N.tail e = v then 1 else 0) = 2 := by
    intro e
    rw [← Finset.card_filter]
    have : univ.filter (fun v => N.head e = v ∨ N.tail e = v) = {N.head e, N.tail e} := by
      ext v
      simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
    rw [this, Finset.card_pair (N.ne e).symm]
  simp_rw [h2]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm]

/-- Sums over functions on a subtype that is everything. -/
lemma sum_restrict_univ {σ : Type*} [Fintype σ] [DecidableEq σ] (U : Finset σ)
    (hU : ∀ x, x ∈ U) (g : (U → Fin n) → ℝ) :
    ∑ t : σ → Fin n, g (fun a => t a) = ∑ s : U → Fin n, g s :=
  Fintype.sum_equiv (Equiv.arrowCongr (Equiv.subtypeUnivEquiv hU).symm (Equiv.refl _)) _ _
    (fun _ => rfl)

lemma frob_empty {σ : Type*} [Fintype σ] [DecidableEq σ] (U : Finset σ) (hU : ∀ x, x ∉ U)
    (u : (U → Fin n) → ℝ) (s₀ : U → Fin n) : frob u = |u s₀| := by
  have : IsEmpty U := ⟨fun a => hU a.1 a.2⟩
  unfold frob
  rw [Fintype.sum_unique, Subsingleton.elim (default : U → Fin n) s₀, Real.sqrt_sq_eq_abs]

lemma abs_sum_mul_le_frob {β : Type*} [Fintype β] (f g : β → ℝ) :
    |∑ t, f t * g t| ≤ frob f * frob g := by
  unfold frob
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- A Frobenius bound gives the bilinear bound for the trivial splits. -/
lemma flat_of_frob {σ : Type*} [Fintype σ] [DecidableEq σ] (K : (σ → Fin n) → ℝ) (U : Finset σ)
    (hU : U = ∅ ∨ U = univ) (D : ℝ) (hK : frob K ≤ D) : FlatLe K U D := by
  intro u v
  rcases hU with rfl | rfl
  · -- `u` is a scalar
    have hc : ∀ x, x ∈ (∅ : Finset σ)ᶜ := fun x => by simp
    have he : ∀ x, x ∉ (∅ : Finset σ) := fun x => by simp
    have : IsEmpty (∅ : Finset σ) := ⟨fun a => he a.1 a.2⟩
    have hu : ∀ t : σ → Fin n, u (fun a => t a) = u default := fun t => congrArg u (Subsingleton.elim _ _)
    simp_rw [hu]
    have hsum : ∑ t : σ → Fin n, K t * u default * v (fun a => t a) =
        u default * ∑ t : σ → Fin n, K t * v (fun a => t a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum, abs_mul, frob_empty _ he u default]
    have hv : frob (fun t : σ → Fin n => v (fun a => t a)) = frob v := by
      unfold frob
      rw [sum_restrict_univ _ hc (fun s => v s ^ 2)]
    have h1 := abs_sum_mul_le_frob K (fun t : σ → Fin n => v (fun a => t a))
    rw [hv] at h1
    have h2 : 0 ≤ frob v := Real.sqrt_nonneg _
    calc |u default| * |∑ t : σ → Fin n, K t * v (fun a => t a)|
        ≤ |u default| * (frob K * frob v) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |u default| * (D * frob v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK h2) (abs_nonneg _)
      _ = D * |u default| * frob v := by ring
  · -- `v` is a scalar
    have hc : ∀ x, x ∉ (univ : Finset σ)ᶜ := fun x => by simp
    have hu' : ∀ x, x ∈ (univ : Finset σ) := fun x => mem_univ x
    have : IsEmpty ((univ : Finset σ)ᶜ : Finset σ) := ⟨fun a => hc a.1 a.2⟩
    have hv : ∀ t : σ → Fin n, v (fun a => t a) = v default :=
      fun t => congrArg v (Subsingleton.elim _ _)
    simp_rw [hv]
    have hsum : ∑ t : σ → Fin n, K t * u (fun a => t a) * v default =
        v default * ∑ t : σ → Fin n, K t * u (fun a => t a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum, abs_mul, frob_empty _ hc v default]
    have hu : frob (fun t : σ → Fin n => u (fun a => t a)) = frob u := by
      unfold frob
      rw [sum_restrict_univ _ hu' (fun s => u s ^ 2)]
    have h1 := abs_sum_mul_le_frob K (fun t : σ → Fin n => u (fun a => t a))
    rw [hu] at h1
    have h2 : 0 ≤ frob u := Real.sqrt_nonneg _
    calc |v default| * |∑ t : σ → Fin n, K t * u (fun a => t a)|
        ≤ |v default| * (frob K * frob u) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |v default| * (D * frob u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK h2) (abs_nonneg _)
      _ = D * frob u * |v default| := by ring

/-- The bilinear bound at one vertex of the network, from the Frobenius bound (sources and sinks)
or the operator bound (vertices with both incoming and outgoing edges). -/
lemma vertex_flat {W : Type*} [Fintype W] [DecidableEq W] {γ : Type*} [Fintype γ] [DecidableEq γ]
    (N : ONet p γ W) (v : W) (S : Finset γ) (hS : N.inc v = S) (K : (S → Fin n) → ℝ) (D ℓ : ℝ)
    (hF : frob K ≤ D ^ S.card * Real.sqrt ℓ)
    (hop : ∀ U : Finset S, U.Nonempty → U ≠ univ → FlatLe K U (D ^ S.card)) :
    FlatLe (fun x : N.inc v → Fin n => K (fun q => x ⟨q.1, hS ▸ q.2⟩))
      ((univ : Finset (N.inc v)).filter (fun e => N.head e.1 = v))
      (D ^ (N.inc v).card * (if N.ins v = ∅ ∨ N.outs v = ∅ then Real.sqrt ℓ else 1)) := by
  subst hS
  show FlatLe K _ _
  set U := (univ : Finset (N.inc v)).filter (fun e => N.head e.1 = v) with hU
  by_cases hp : N.ins v = ∅ ∨ N.outs v = ∅
  · rw [ite_eq_left hp]
    refine flat_of_frob K U ?_ _ hF
    rcases hp with h | h
    · left
      ext a
      simp only [hU, Finset.mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro ha
      have : a.1 ∈ N.ins v := (OC.mem_ins N).2 ha
      rw [h] at this
      simp at this
    · right
      ext a
      simp only [hU, Finset.mem_filter, mem_univ, true_and, iff_true]
      rcases (OC.mem_inc N).1 a.2 with h' | h'
      · exact h'
      · have : a.1 ∈ N.outs v := (OC.mem_outs N).2 h'
        rw [h] at this
        simp at this
  · rw [ite_eq_right hp, mul_one]
    push Not at hp
    obtain ⟨h1, h2⟩ := hp
    refine hop U ?_ ?_
    · obtain ⟨e, he⟩ := h1
      refine ⟨⟨e, mem_union_left _ he⟩, ?_⟩
      simp only [hU, Finset.mem_filter, mem_univ, true_and]
      exact (OC.mem_ins N).1 he
    · obtain ⟨e, he⟩ := h2
      intro hUu
      have : (⟨e, mem_union_right _ he⟩ : N.inc v) ∈ U := by rw [hUu]; exact mem_univ _
      simp only [hU, Finset.mem_filter, mem_univ, true_and] at this
      exact N.ne e (((OC.mem_outs N).1 he).trans this.symm)

lemma prod_Icc_shift (p : ℕ) (f : Fin p → ℝ) :
    ∏ b ∈ Finset.Icc 1 p, (if h : 1 ≤ b ∧ b ≤ p then f ⟨b - 1, by omega⟩ else 1) = ∏ b, f b := by
  symm
  refine Finset.prod_bij (fun (b : Fin p) _ => b.val + 1) ?_ ?_ ?_ ?_
  · intro b _
    simp only [Finset.mem_Icc]
    omega
  · intro b₁ _ b₂ _ h
    exact Fin.ext (by omega)
  · intro b hb
    simp only [Finset.mem_Icc] at hb
    exact ⟨⟨b - 1, by omega⟩, mem_univ _, by simp only; omega⟩
  · intro b _
    have h : 1 ≤ b.val + 1 ∧ b.val + 1 ≤ p := ⟨by omega, b.2⟩
    rw [dite_eq_left h]
    congr 1

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

abbrev PVert (π σ : Finpartition (univ : Finset γ)) := {B // B ∈ π.parts} ⊕ {C // C ∈ σ.parts}

def endA (π σ : Finpartition (univ : Finset γ)) (q : γ) : PVert π σ :=
  Sum.inl ⟨π.part q, π.part_mem.2 (mem_univ q)⟩
def endB (π σ : Finpartition (univ : Finset γ)) (q : γ) : PVert π σ :=
  Sum.inr ⟨σ.part q, σ.part_mem.2 (mem_univ q)⟩

theorem exists_orientation (col : γ → Fin p) (π σ : Finpartition (univ : Finset γ))
    (hfm : FullyMarked col π σ) :
    ∃ N : ONet p γ (PVert π σ),
      (∀ q, (N.tail q = endA π σ q ∧ N.head q = endB π σ q) ∨
            (N.tail q = endB π σ q ∧ N.head q = endA π σ q)) ∧
      (∀ q, N.col q = (col q : ℕ) + 1) ∧
      (univ.filter (fun v => N.ins v = ∅ ∨ N.outs v = ∅)).card ≤ Fintype.card γ := by
  have hab : ∀ q q', endA π σ q ≠ endB π σ q' := by intro q q'; simp [endA, endB]
  have hA : ∀ q q', endA π σ q = endA π σ q' ↔ π.part q = π.part q' := by
    intro q q'; simp [endA]
  have hB : ∀ q q', endB π σ q = endB π σ q' ↔ σ.part q = σ.part q' := by
    intro q q'; simp [endB]
  have hG : ∀ q q', (posGraph π σ).Adj q q' →
      endA π σ q = endA π σ q' ∨ endB π σ q = endB π σ q' := by
    intro q q' h
    simp only [posGraph, SimpleGraph.fromRel_adj] at h
    rw [hA, hB]
    rcases h.2 with h | h
    · exact h
    · rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  have hG' : ∀ q q', q ≠ q' → (endA π σ q = endA π σ q' ∨ endB π σ q = endB π σ q') →
      (posGraph π σ).Adj q q' := by
    intro q q' hne h
    rw [hA, hB] at h
    simp only [posGraph, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl h⟩
  have hcov : ∀ x : PVert π σ, ∃ q, endA π σ q = x ∨ endB π σ q = x := by
    rintro (⟨B, hB⟩ | ⟨C, hC⟩)
    · obtain ⟨q, hq⟩ := π.nonempty_of_mem_parts hB
      exact ⟨q, Or.inl (by simp [endA, π.part_eq_of_mem hB hq])⟩
    · obtain ⟨q, hq⟩ := σ.nonempty_of_mem_parts hC
      exact ⟨q, Or.inr (by simp [endB, σ.part_eq_of_mem hC hq])⟩
  have hfm' : ∀ q, ∃ q', (posGraph π σ).Reachable q q' ∧ (col q' : ℕ) ≠ (col q : ℕ) := by
    intro q
    obtain ⟨q', h1, h2⟩ := hfm q
    exact ⟨q', h1, fun h => h2 (Fin.ext h)⟩
  obtain ⟨dir, cut, hcomp, hcount⟩ := Orient.orient_main hab hG hG' hcov p
    (fun q => (col q : ℕ)) (fun q => (col q).2) hfm'
  let N : ONet p γ (PVert π σ) :=
    { tail := Orient.tl (endA π σ) (endB π σ) dir
      head := Orient.hd (endA π σ) (endB π σ) dir
      col := fun q => (col q : ℕ) + 1
      cut := cut
      ne := Orient.tl_ne_hd (fun q => hab q q) dir
      col_pos := fun q => Nat.le_add_left 1 _
      col_le := fun q => (col q).2
      compat := fun q => ⟨Nat.lt_succ_of_le (hcomp q).1, (hcomp q).2⟩ }
  refine ⟨N, ?_, fun q => rfl, ?_⟩
  · intro q
    simp only [N, Orient.tl, Orient.hd]
    cases dir q <;> simp
  · have : univ.filter (fun v => N.ins v = ∅ ∨ N.outs v = ∅) =
        univ.filter (fun x => (∀ q, Orient.hd (endA π σ) (endB π σ) dir q ≠ x) ∨
          (∀ q, Orient.tl (endA π σ) (endB π σ) dir q ≠ x)) := by
      apply Finset.filter_congr
      intro v _
      simp [ONet.ins, ONet.outs, N, Finset.filter_eq_empty_iff]
    rw [this]
    exact hcount

theorem lemma5 (col : γ → Fin p) (π σ : Finpartition (univ : Finset γ)) (hfm : FullyMarked col π σ)
    (κA κB : (B : Finset γ) → (B → Fin n) → ℝ) (D ℓ : ℝ) (hD : 1 ≤ D) (hℓ : 1 ≤ ℓ)
    (hAF : ∀ B ∈ π.parts, frob (κA B) ≤ D ^ B.card * Real.sqrt ℓ)
    (hAop : ∀ B ∈ π.parts, ∀ U : Finset B, U.Nonempty → U ≠ univ → FlatLe (κA B) U (D ^ B.card))
    (hBF : ∀ C ∈ σ.parts, frob (κB C) ≤ D ^ C.card * Real.sqrt ℓ)
    (hBop : ∀ C ∈ σ.parts, ∀ U : Finset C, U.Nonempty → U ≠ univ → FlatLe (κB C) U (D ^ C.card))
    (φ : Fin p → (γ → Fin n) → ℝ) (hloc : ∀ b t t', (∀ q, col q = b → t q = t' q) → φ b t = φ b t')
    (Φ : Fin p → ℝ) (hΦ0 : ∀ b, 0 ≤ Φ b) (hΦ : ∀ b t, |φ b t| ≤ Φ b) :
    |pairContr π σ κA κB φ|
      ≤ D ^ (2 * Fintype.card γ) * ℓ ^ ((Fintype.card γ : ℝ) / 2) * ∏ b, Φ b := by
  obtain ⟨N, hor, hcol, hcnt⟩ := exists_orientation col π σ hfm
  -- the vertex of a part is incident exactly to the positions of that part
  have hincA : ∀ (B : Finset γ) (hB : B ∈ π.parts), N.inc (Sum.inl ⟨B, hB⟩) = B := by
    intro B hB
    ext q
    rw [OC.mem_inc]
    have h1 : endA π σ q = Sum.inl ⟨B, hB⟩ ↔ q ∈ B := by
      simp only [endA, Sum.inl.injEq, Subtype.mk.injEq]
      exact ⟨fun h => h ▸ π.mem_part_self.2 (mem_univ q), fun h => π.part_eq_of_mem hB h⟩
    have h2 : endB π σ q ≠ Sum.inl ⟨B, hB⟩ := by simp [endB]
    rcases hor q with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh]
    · exact ⟨fun h => h.elim (fun h' => absurd h' h2) h1.1, fun h => Or.inr (h1.2 h)⟩
    · exact ⟨fun h => h.elim h1.1 (fun h' => absurd h' h2), fun h => Or.inl (h1.2 h)⟩
  have hincB : ∀ (C : Finset γ) (hC : C ∈ σ.parts), N.inc (Sum.inr ⟨C, hC⟩) = C := by
    intro C hC
    ext q
    rw [OC.mem_inc]
    have h1 : endB π σ q = Sum.inr ⟨C, hC⟩ ↔ q ∈ C := by
      simp only [endB, Sum.inr.injEq, Subtype.mk.injEq]
      exact ⟨fun h => h ▸ σ.mem_part_self.2 (mem_univ q), fun h => σ.part_eq_of_mem hC h⟩
    have h2 : endA π σ q ≠ Sum.inr ⟨C, hC⟩ := by simp [endA]
    rcases hor q with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh]
    · exact ⟨fun h => h.elim h1.1 (fun h' => absurd h' h2), fun h => Or.inl (h1.2 h)⟩
    · exact ⟨fun h => h.elim (fun h' => absurd h' h2) h1.1, fun h => Or.inr (h1.2 h)⟩
  let T : (v : PVert π σ) → (N.inc v → Fin n) → ℝ := fun v =>
    match v with
    | Sum.inl B => fun x => κA B.1 (fun q => x ⟨q.1, by rw [hincA B.1 B.2]; exact q.2⟩)
    | Sum.inr C => fun x => κB C.1 (fun q => x ⟨q.1, by rw [hincB C.1 C.2]; exact q.2⟩)
  let Dv : PVert π σ → ℝ := fun v =>
    D ^ (N.inc v).card * (if N.ins v = ∅ ∨ N.outs v = ∅ then Real.sqrt ℓ else 1)
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hsℓ : 1 ≤ Real.sqrt ℓ := Real.one_le_sqrt.2 hℓ
  have hDv : ∀ v, 0 ≤ Dv v := by
    intro v
    refine mul_nonneg (pow_nonneg hD0 _) ?_
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact zero_le_one
  have hT : ∀ v, FlatLe (T v) ((univ : Finset (N.inc v)).filter (fun e => N.head e.1 = v)) (Dv v) := by
    rintro (⟨B, hB⟩ | ⟨C, hC⟩)
    · exact vertex_flat N _ B (hincA B hB) (κA B) D ℓ (hAF B hB) (hAop B hB)
    · exact vertex_flat N _ C (hincB C hC) (κB C) D ℓ (hBF C hC) (hBop C hC)
  -- colour stages
  let φ' : ℕ → (γ → Fin n) → ℝ := fun b t =>
    if h : 1 ≤ b ∧ b ≤ p then φ ⟨b - 1, by omega⟩ t else 1
  let Φ' : ℕ → ℝ := fun b => if h : 1 ≤ b ∧ b ≤ p then Φ ⟨b - 1, by omega⟩ else 1
  have hφ' : ∀ b t t', (∀ q, N.col q = b → t q = t' q) → φ' b t = φ' b t' := by
    intro b t t' h
    simp only [φ']
    split_ifs with hb
    · refine hloc _ t t' fun q hq => h q ?_
      rw [hcol q, hq]
      simp only
      omega
    · rfl
  have hΦ0' : ∀ b, 0 ≤ Φ' b := by
    intro b
    simp only [Φ']
    split_ifs
    · exact hΦ0 _
    · exact zero_le_one
  have hΦ' : ∀ b t, |φ' b t| ≤ Φ' b := by
    intro b t
    simp only [φ', Φ']
    split_ifs
    · exact hΦ _ _
    · simp
  have key := ordered_contraction N T Dv hDv hT φ' hφ' Φ' hΦ0' hΦ'
  have hφprod : ∀ t, ∏ b ∈ Finset.Icc 1 p, φ' b t = ∏ b, φ b t :=
    fun t => prod_Icc_shift p (fun b => φ b t)
  have hΦprod : ∏ b ∈ Finset.Icc 1 p, Φ' b = ∏ b, Φ b := prod_Icc_shift p Φ
  have hTprod : ∀ t : γ → Fin n, ∏ v, T v (fun e => t e) =
      (∏ B ∈ π.parts, κA B (fun q => t q)) * ∏ C ∈ σ.parts, κB C (fun q => t q) := by
    intro t
    rw [Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_coe_sort π.parts (fun B => κA B (fun q => t q))
    · exact Finset.prod_coe_sort σ.parts (fun C => κB C (fun q => t q))
  have hpc : pairContr π σ κA κB φ =
      ∑ t : γ → Fin n, (∏ b ∈ Finset.Icc 1 p, φ' b t) * ∏ v, T v (fun e => t e) := by
    unfold pairContr
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hφprod, hTprod, mul_assoc]
  rw [hpc]
  rw [hΦprod] at key
  -- the vertex costs
  have hDprod : ∏ v, Dv v ≤ D ^ (2 * Fintype.card γ) * ℓ ^ ((Fintype.card γ : ℝ) / 2) := by
    have h1 : ∏ v, Dv v = D ^ (2 * Fintype.card γ) *
        Real.sqrt ℓ ^ (univ.filter (fun v => N.ins v = ∅ ∨ N.outs v = ∅)).card := by
      simp only [Dv]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, OC.sum_card_inc, Finset.prod_ite,
        Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD0 _)
    calc Real.sqrt ℓ ^ (univ.filter (fun v => N.ins v = ∅ ∨ N.outs v = ∅)).card
        ≤ Real.sqrt ℓ ^ Fintype.card γ := pow_le_pow_right₀ hsℓ hcnt
      _ = ℓ ^ ((Fintype.card γ : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_trans zero_le_one hℓ)]
        congr 1
        ring
  calc _ ≤ (∏ v, Dv v) * ∏ b, Φ b := key
    _ ≤ D ^ (2 * Fintype.card γ) * ℓ ^ ((Fintype.card γ : ℝ) / 2) * ∏ b, Φ b :=
        mul_le_mul_of_nonneg_right hDprod (Finset.prod_nonneg fun b _ => hΦ0 b)

end Lemma5

end XorFG.Choi

#print axioms XorFG.Choi.ordered_contraction
#print axioms XorFG.Choi.exists_orientation
#print axioms XorFG.Choi.lemma5
#print axioms XorFG.Choi.Orient.orient_forest
#print axioms XorFG.Choi.Orient.orient_main
