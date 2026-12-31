import XorFG.Interval
import XorFG.BDG

/-!
# Section 5-6 results with Doob and BDG discharged

Each theorem below is the corresponding statement of `XorFG.Interval` with the classical
hypotheses `Hyp.Doob`, `Hyp.BDGvec`, `Hyp.BDGscalar` replaced by their proofs in
`XorFG.BDG`. The only remaining hypotheses are the Section 4 inputs (clean-tail, pointwise
mean bounds, C-energy) and the parameter conditions, exactly as in `XorFG.Interval`.
-/

namespace XorFG.Discharged
open XorFG XorFG.Prob XorFG.Interval Finset XorFG.Contraction
open scoped RealInnerProductSpace
open Matrix
open scoped Matrix

variable {Ω : Type} [Fintype Ω]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem qproj   (P : FinProb Ω) (F : Filt Ω)
    (A : Ω → W) (g : ℕ → Ω → W) (hg : ∀ t, g t = condE P (F.σ t) A) {p : ℕ} (hp : 1 ≤ p)
    {M : ℝ} (hM : 0 ≤ M) {l h : ℕ} (hlh : l ≤ h) (hclean : CleanTail P F A g (2 * p) M l)
    (θ : Ω → W) (hθ : Meas (F.σ l) θ) (hθ1 : ∀ ω, ‖θ ω‖ ≤ 1) (ω : Ω) :
    condMom P (F.σ l) (2 * p)
      (fun ω' => ∑ t ∈ Ioc l h, ⟪g t ω' - g (t - 1) ω', θ ω'⟫ ^ 2) ω ≤ 128 * p * M := by
  apply Interval.qproj BDG.doob BDG.bdg_vec <;> assumption

theorem qg  (P : FinProb Ω) (F : Filt Ω) (g : ℕ → Ω → W)
    (hgm : IsMart P F g) (hg0 : ∀ ω, g 0 ω = 0) {B : ℝ} (hgB : ∀ t ω, ‖g t ω‖ ^ 2 ≤ 8 * B)
    (n j : ℕ) (hj : 2 ≤ j) : mom P j (sqFun g n) ≤ 64 * j * B := by
  apply Interval.qg BDG.bdg_vec <;> assumption

theorem prop_dyadic_QY   (P : FinProb Ω) (F : Filt Ω)
    (A A' : Ω → W) (g h : ℕ → Ω → W)
    (hg : ∀ t, g t = condE P (F.σ t) A) (hh : ∀ t, h t = condE P (F.σ t) A')
    (hg0 : ∀ ω, g 0 ω = 0) (hh0 : ∀ ω, h 0 ω = 0)
    {B : ℝ} (hgB : ∀ t ω, ‖g t ω‖ ^ 2 ≤ 8 * B) (hhB : ∀ t ω, ‖h t ω‖ ^ 2 ≤ 8 * B)
    {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) {ell : ℕ}
    (hT : (2 ^ ell : ℝ) ^ ((2 * p : ℝ)⁻¹) ≤ 2)
    (hcg : ∀ l < 2 ^ ell, CleanTail P F A g (2 * p) M l)
    (hch : ∀ l < 2 ^ ell, CleanTail P F A' h (2 * p) M l)
    (D0 : W →L[ℝ] W) (hD0 : ∀ x, ‖D0 x‖ ≤ ‖x‖) :
    mom P p (QY D0 g h ell) ≤ P0 ell p M B := by
  apply Interval.prop_dyadic_QY BDG.doob BDG.bdg_vec <;> assumption

theorem prop_dyadic_Y   
    (P : FinProb Ω) (F : Filt Ω) (A A' : Ω → W) (g h : ℕ → Ω → W)
    (hg : ∀ t, g t = condE P (F.σ t) A) (hh : ∀ t, h t = condE P (F.σ t) A')
    (hg0 : ∀ ω, g 0 ω = 0) (hh0 : ∀ ω, h 0 ω = 0)
    {B : ℝ} (hgB : ∀ t ω, ‖g t ω‖ ^ 2 ≤ 8 * B) (hhB : ∀ t ω, ‖h t ω‖ ^ 2 ≤ 8 * B)
    (halt : ∀ t ω, g (t + 1) ω = g t ω ∨ h (t + 1) ω = h t ω)
    {p : ℕ} (hp : 2 ≤ p) {M : ℝ} (hM : 0 ≤ M) {ell : ℕ}
    (hT : (2 ^ ell : ℝ) ^ ((2 * p : ℝ)⁻¹) ≤ 2)
    (hcg : ∀ l < 2 ^ ell, CleanTail P F A g (2 * p) M l)
    (hch : ∀ l < 2 ^ ell, CleanTail P F A' h (2 * p) M l)
    (D0 : W →L[ℝ] W) (hD0 : ∀ x, ‖D0 x‖ ≤ ‖x‖) (hsa : ∀ x y, ⟪D0 x, y⟫ = ⟪x, D0 y⟫) :
    mom P p (fun ω => maxFun (Yproc D0 g h) (2 ^ ell) ω ^ 2) ≤ 16 * p ^ 2 * P0 ell p M B := by
  apply Interval.prop_dyadic_Y BDG.doob BDG.bdg_vec BDG.bdg_scalar <;> assumption

theorem prop_dyadic_max_QY   (P : FinProb Ω) (F : Filt Ω)
    (A A' : Ω → W) (g h : ℕ → Ω → W)
    (hg : ∀ t, g t = condE P (F.σ t) A) (hh : ∀ t, h t = condE P (F.σ t) A')
    (hg0 : ∀ ω, g 0 ω = 0) (hh0 : ∀ ω, h 0 ω = 0)
    {B : ℝ} (hgB : ∀ t ω, ‖g t ω‖ ^ 2 ≤ 8 * B) (hhB : ∀ t ω, ‖h t ω‖ ^ 2 ≤ 8 * B)
    {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M) {ell : ℕ}
    (hT : (2 ^ ell : ℝ) ^ ((2 * p : ℝ)⁻¹) ≤ 2)
    (hcg : ∀ l < 2 ^ ell, CleanTail P F A g (2 * p) M l)
    (hch : ∀ l < 2 ^ ell, CleanTail P F A' h (2 * p) M l)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (D : ι → W →L[ℝ] W)
    (hD : ∀ i ∈ s, ∀ x, ‖D i x‖ ≤ ‖x‖) {R : ℝ} (hR : (s.card : ℝ) ≤ R)
    (hRp : R ^ ((p : ℝ)⁻¹) ≤ 2) :
    mom P p (fun ω => s.sup' hs (fun i => QY (D i) g h ell ω)) ≤ 2 * P0 ell p M B := by
  apply Interval.prop_dyadic_max_QY BDG.doob BDG.bdg_vec <;> assumption

theorem prop_dyadic_max_Y   
    (P : FinProb Ω) (F : Filt Ω) (A A' : Ω → W) (g h : ℕ → Ω → W)
    (hg : ∀ t, g t = condE P (F.σ t) A) (hh : ∀ t, h t = condE P (F.σ t) A')
    (hg0 : ∀ ω, g 0 ω = 0) (hh0 : ∀ ω, h 0 ω = 0)
    {B : ℝ} (hgB : ∀ t ω, ‖g t ω‖ ^ 2 ≤ 8 * B) (hhB : ∀ t ω, ‖h t ω‖ ^ 2 ≤ 8 * B)
    (halt : ∀ t ω, g (t + 1) ω = g t ω ∨ h (t + 1) ω = h t ω)
    {p : ℕ} (hp : 2 ≤ p) {M : ℝ} (hM : 0 ≤ M) {ell : ℕ}
    (hT : (2 ^ ell : ℝ) ^ ((2 * p : ℝ)⁻¹) ≤ 2)
    (hcg : ∀ l < 2 ^ ell, CleanTail P F A g (2 * p) M l)
    (hch : ∀ l < 2 ^ ell, CleanTail P F A' h (2 * p) M l)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (D : ι → W →L[ℝ] W)
    (hD : ∀ i ∈ s, ∀ x, ‖D i x‖ ≤ ‖x‖) (hsa : ∀ i ∈ s, ∀ x y, ⟪D i x, y⟫ = ⟪x, D i y⟫)
    {R : ℝ} (hR : (s.card : ℝ) ≤ R) (hRp : R ^ ((p : ℝ)⁻¹) ≤ 2) :
    mom P p (fun ω => s.sup' hs (fun i => maxFun (Yproc (D i) g h) (2 ^ ell) ω ^ 2))
      ≤ 32 * p ^ 2 * P0 ell p M B := by
  apply Interval.prop_dyadic_max_Y BDG.doob BDG.bdg_vec BDG.bdg_scalar <;> assumption

theorem contract_bob [DecidableEq κ] 
    (P : FinProb Ω) (F : Filt Ω) [Nonempty ι]
    {η : Matrix ι κ ℝ} (hη : IsSignMatrix η)
    (Ab Av : Ω → EuclideanSpace ℝ κ) (Au : Ω → EuclideanSpace ℝ ι)
    (b v : ℕ → Ω → EuclideanSpace ℝ κ) (u : ℕ → Ω → EuclideanSpace ℝ ι)
    (hb : ∀ t, b t = condE P (F.σ t) Ab) (hv : ∀ t, v t = condE P (F.σ t) Av)
    (hu : ∀ t, u t = condE P (F.σ t) Au)
    (hb0 : ∀ ω, b 0 ω = 0) (hv0 : ∀ ω, v 0 ω = 0) (hu0 : ∀ ω, u 0 ω = 0)
    {B : ℝ} (hbB : ∀ t ω, ‖b t ω‖ ^ 2 ≤ 8 * B) (hvB : ∀ t ω, ‖v t ω‖ ^ 2 ≤ 8 * B)
    (huB : ∀ t ω, ‖u t ω‖ ^ 2 ≤ 8 * B)
    (halt : ∀ t ω, b (t + 1) ω = b t ω ∨ v (t + 1) ω = v t ω)
    {p : ℕ} (hp : 2 ≤ p) {M : ℝ} (hM : 0 ≤ M) {ell : ℕ} (hell : 1 ≤ ell)
    (hT : (2 ^ ell : ℝ) ^ ((2 * p : ℝ)⁻¹) ≤ 2)
    (hcb : ∀ l < 2 ^ ell, CleanTail P F Ab b (2 * p) M l)
    (hcv : ∀ l < 2 ^ ell, CleanTail P F Av v (2 * p) M l)
    {R : ℝ} (hR : (Fintype.card ι : ℝ) ≤ R) (hRp : R ^ ((p : ℝ)⁻¹) ≤ 2)
    (C1 : ℕ → Ω → Matrix ι κ ℝ) (good : ℕ → Ω → Prop) [∀ t ω, Decidable (good t ω)]
    (hBob : ∀ t ω, good t ω → b t ω = b (t - 1) ω)
    (hCenergy : E P (fun ω => ∑ t ∈ Icc 1 (2 ^ ell),
      if good t ω then frobSq (C1 t ω - C1 (t - 1) ω) else 0) ≤ 64 * (8 * M) * B) :
    E P (fun ω => ∑ t ∈ Icc 1 (2 ^ ell), if good t ω then
        sqNorm (J η (Vmat C1 u v t ω - Vmat C1 u v (t - 1) ω) *ᵥ ⇑(b t ω)) else 0)
      ≤ 2 ^ 15 * p ^ 2 * B * P0 ell p M B := by
  apply Interval.contract_bob BDG.doob BDG.bdg_vec BDG.bdg_scalar <;> assumption

theorem contract_bob_transpose [DecidableEq ι]  
     (P : FinProb Ω) (F : Filt Ω) [Nonempty κ]
    {η : Matrix ι κ ℝ} (hη : IsSignMatrix η)
    (Aa Au : Ω → EuclideanSpace ℝ ι) (Av : Ω → EuclideanSpace ℝ κ)
    (a u : ℕ → Ω → EuclideanSpace ℝ ι) (v : ℕ → Ω → EuclideanSpace ℝ κ)
    (ha : ∀ t, a t = condE P (F.σ t) Aa) (hu : ∀ t, u t = condE P (F.σ t) Au)
    (hv : ∀ t, v t = condE P (F.σ t) Av)
    (ha0 : ∀ ω, a 0 ω = 0) (hu0 : ∀ ω, u 0 ω = 0) (hv0 : ∀ ω, v 0 ω = 0)
    {B : ℝ} (haB : ∀ t ω, ‖a t ω‖ ^ 2 ≤ 8 * B) (huB : ∀ t ω, ‖u t ω‖ ^ 2 ≤ 8 * B)
    (hvB : ∀ t ω, ‖v t ω‖ ^ 2 ≤ 8 * B)
    (halt : ∀ t ω, a (t + 1) ω = a t ω ∨ u (t + 1) ω = u t ω)
    {p : ℕ} (hp : 2 ≤ p) {M : ℝ} (hM : 0 ≤ M) {ell : ℕ} (hell : 1 ≤ ell)
    (hT : (2 ^ ell : ℝ) ^ ((2 * p : ℝ)⁻¹) ≤ 2)
    (hca : ∀ l < 2 ^ ell, CleanTail P F Aa a (2 * p) M l)
    (hcu : ∀ l < 2 ^ ell, CleanTail P F Au u (2 * p) M l)
    {R : ℝ} (hR : (Fintype.card κ : ℝ) ≤ R) (hRp : R ^ ((p : ℝ)⁻¹) ≤ 2)
    (C1 : ℕ → Ω → Matrix ι κ ℝ) (good : ℕ → Ω → Prop) [∀ t ω, Decidable (good t ω)]
    (hBob : ∀ t ω, good t ω → a t ω = a (t - 1) ω)
    (hCenergy : E P (fun ω => ∑ t ∈ Icc 1 (2 ^ ell),
      if good t ω then frobSq (C1 t ω - C1 (t - 1) ω) else 0) ≤ 64 * (8 * M) * B) :
    E P (fun ω => ∑ t ∈ Icc 1 (2 ^ ell), if good t ω then
        sqNorm ((J η (Vmat C1 u v t ω - Vmat C1 u v (t - 1) ω))ᵀ *ᵥ ⇑(a t ω)) else 0)
      ≤ 2 ^ 15 * p ^ 2 * B * P0 ell p M B := by
  apply Interval.contract_bob_transpose BDG.doob BDG.bdg_vec BDG.bdg_scalar <;> assumption

end XorFG.Discharged
#print axioms XorFG.Discharged.qproj
#print axioms XorFG.Discharged.qg
#print axioms XorFG.Discharged.prop_dyadic_QY
#print axioms XorFG.Discharged.prop_dyadic_Y
#print axioms XorFG.Discharged.prop_dyadic_max_QY
#print axioms XorFG.Discharged.prop_dyadic_max_Y
#print axioms XorFG.Discharged.contract_bob
#print axioms XorFG.Discharged.contract_bob_transpose
