import XorFG.Refine
import XorFG.CorHyp

/-!
# Section 8 of Correia: restrictions, the cross Hessian bound, the promise, Corollary 2

Part A. Walsh coefficients `ghat`, multilinear extension `ext`, the rounding identity
`ext g w = Σ_z wt w z g z`, Fourier inversion, `|ext g| ≤ 1`.
Part B. Bridge `Fin (2·2^m) ≃ Var m`, the coefficient function `cfib`, `Bounded`.
Part C. Restriction closure: every (random) restriction of the XOR fiber of a randomized
protocol of cost `≤ d` is the XOR fiber of a randomized protocol of cost `≤ d`.
Part D. eq (hessian) and the four-point bound: `CrossHess`.
Part E. The `Forr ∘ XOR` promise problem and `Promise`.
Part F. Corollary 2 from `GaussStep`.

See `NOTES_Restrict.md`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace XorFG.Restrict

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

/-! ## Part A. Walsh coefficients and the multilinear extension on `Cube n` -/

section PartA

variable {n : ℕ}

/-- Walsh–Fourier coefficient `ĝ(S) = E_z[g(z) χ_S(z)]`. -/
def ghat (g : Cube n → ℝ) (S : Finset (Fin n)) : ℝ := avg (fun z => g z * chi S z)

theorem hhat_eq_ghat (C : Omega n → ℝ) (S : Finset (Fin n)) : hhat C S = ghat (hfib C) S := rfl

/-- Multilinear extension `f(w) = Σ_S ĝ(S) Π_{i∈S} w_i`. -/
def ext (g : Cube n → ℝ) (w : Fin n → ℝ) : ℝ := ∑ S : Finset (Fin n), ghat g S * ∏ i ∈ S, w i

/-- Rounding weight: the probability of `z` under independent signs with means `w`. -/
def wt (w : Fin n → ℝ) (z : Cube n) : ℝ := ∏ i, (1 + w i * sgn (z i)) / 2

lemma two_pow_card : (∏ _i : Fin n, (2 : ℝ)) = 2 ^ n := by
  rw [prod_const, card_univ, Fintype.card_fin]

/-- **Rounding identity.** `f(w) = E[g(Z)]`, `Z_i` independent signs with `E Z_i = w_i`. -/
theorem ext_eq_sum_wt (g : Cube n → ℝ) (w : Fin n → ℝ) : ext g w = ∑ z, wt w z * g z := by
  have h1 : ∀ z : Cube n, ∑ S : Finset (Fin n), chi S z * ∏ i ∈ S, w i =
      ∏ i, (1 + w i * sgn (z i)) := by
    intro z
    rw [Finset.prod_one_add, Finset.powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    rw [chi, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  have h2 : ∀ z : Cube n, wt w z = (∏ i, (1 + w i * sgn (z i))) / 2 ^ n := by
    intro z
    rw [wt, prod_div_distrib, two_pow_card]
  simp only [ext, ghat, avg_eq, h2]
  calc ∑ S : Finset (Fin n), (∑ z, g z * chi S z) / 2 ^ n * ∏ i ∈ S, w i
      = ∑ z, g z * (∑ S : Finset (Fin n), chi S z * ∏ i ∈ S, w i) / 2 ^ n := by
        simp only [sum_div, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun z _ => sum_congr rfl fun S _ => by ring
    _ = ∑ z, (∏ i, (1 + w i * sgn (z i))) / 2 ^ n * g z := by
        refine sum_congr rfl fun z _ => ?_
        rw [h1]; ring

lemma wt_nonneg {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) (z : Cube n) : 0 ≤ wt w z := by
  refine prod_nonneg fun i _ => ?_
  have h := abs_le.1 (hw i)
  cases z i <;> simp [sgn] <;> linarith [h.1, h.2]

lemma sum_wt (w : Fin n → ℝ) : ∑ z, wt w z = 1 := by
  simp only [wt]
  rw [sum_prod_cube (fun i b => (1 + w i * sgn b) / 2)]
  refine prod_eq_one fun i _ => ?_
  simp [sgn]; ring

lemma wt_sign (z z' : Cube n) : wt (fun i => sgn (z i)) z' = if z = z' then 1 else 0 := by
  have : ∀ i, (1 + sgn (z i) * sgn (z' i)) / 2 = if z i = z' i then (1 : ℝ) else 0 := by
    intro i; cases z i <;> cases z' i <;> norm_num [sgn]
  simp only [wt, this, Fintype.prod_boole, funext_iff]
  congr 1

/-- **Fourier inversion.** At a sign point the extension equals the function. -/
theorem ext_sign (g : Cube n → ℝ) (z : Cube n) : ext g (fun i => sgn (z i)) = g z := by
  rw [ext_eq_sum_wt]
  simp only [wt_sign, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem abs_ext_le {g : Cube n → ℝ} (hg : ∀ z, |g z| ≤ 1) {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    |ext g w| ≤ 1 := by
  rw [ext_eq_sum_wt]
  calc |∑ z, wt w z * g z| ≤ ∑ z, |wt w z * g z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, wt w z := by
        refine sum_le_sum fun z _ => ?_
        rw [abs_mul, abs_of_nonneg (wt_nonneg hw z)]
        exact mul_le_of_le_one_right (wt_nonneg hw z) (hg z)
    _ = 1 := sum_wt w

/-- Bob's input in the fiber of `z` above Alice's `x`. -/
def yz (x z : Cube n) : Cube n := fun i => (x i == z i)

lemma xp_yz (x z : Cube n) : xp x (yz x z) = z := by
  funext i; simp only [xp, yz]; cases x i <;> cases z i <;> rfl

lemma fiber_eq (z : Cube n) : fiber z = univ.image (fun x : Cube n => (x, yz x z)) := by
  ext ⟨x, y⟩
  simp only [fiber, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
  constructor
  · rintro rfl
    refine ⟨x, rfl, ?_⟩
    funext i; simp only [xp, yz]; cases x i <;> cases y i <;> rfl
  · rintro ⟨x', rfl, rfl⟩
    exact xp_yz _ _

/-- `h(z) = E_x C(x, x ⊙ z)`. -/
theorem hfib_eq (C : Omega n → ℝ) (z : Cube n) :
    hfib C z = (∑ x : Cube n, C (x, yz x z)) / 2 ^ n := by
  rw [hfib, vavg, card_fiber_xp, fiber_eq, sum_image (fun a _ b _ h => (Prod.mk.inj h).1),
    smul_eq_mul]
  push_cast; ring

theorem abs_hfib_le {C : Omega n → ℝ} (hC : ∀ ω, |C ω| ≤ 1) (z : Cube n) : |hfib C z| ≤ 1 := by
  rw [hfib_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), div_le_one (by positivity)]
  calc |∑ x : Cube n, C (x, yz x z)| ≤ ∑ x : Cube n, |C (x, yz x z)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Cube n, (1 : ℝ) := sum_le_sum fun x _ => hC _
    _ = 2 ^ n := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one, card_cube]

end PartA

/-! ## Part B. The bridge `Fin (2·2^m) ≃ Var m` and the coefficient function -/

section PartB

open XorFG.CorHyp

/-- Number of input bits per player, `n = 2N`, `N = 2^m`. -/
abbrev nn (m : ℕ) : ℕ := 2 * 2 ^ m

/-- `Cube' m ≃ Fin (2^m)` by binary expansion `a ↦ Σ_k a_k 2^k`. -/
def cubeFin (m : ℕ) : Cube' m ≃ Fin (2 ^ m) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- **Bridge.** Input coordinate `k < N` is `u_a` with `a` the binary expansion of `k`;
coordinate `N + k` is `v_a`. -/
def bridge (m : ℕ) : Fin (nn m) ≃ Var m :=
  (finCongr (two_mul (2 ^ m))).trans (finSumFinEquiv.symm.trans
    (Equiv.sumCongr (cubeFin m).symm (cubeFin m).symm))

variable {m : ℕ}

/-- Walsh coefficients transported to `Finset (Var m)`. -/
def cof (m : ℕ) (g : Cube (nn m) → ℝ) (S : Finset (Var m)) : ℝ :=
  ghat g (S.map (bridge m).symm.toEmbedding)

/-- Coefficient function `c_S = ĥ(S)` of the XOR fiber of a randomized protocol. -/
def cfib {ι : Type} [Fintype ι] (R : RProto (nn m) ι) : Finset (Var m) → ℝ :=
  cof m (hfib R.eval)

/-- The sign point of `Var m` attached to `z ∈ Cube n`. -/
def zpt (m : ℕ) (z : Cube (nn m)) : Var m → ℝ := fun v => sgn (z ((bridge m).symm v))

lemma map_bridge_symm (T : Finset (Fin (nn m))) :
    (T.map (bridge m).toEmbedding).map (bridge m).symm.toEmbedding = T := by
  ext k; simp

theorem mlExt_cof (g : Cube (nn m) → ℝ) (w : Var m → ℝ) :
    mlExt (cof m g) w = ext g (fun k => w (bridge m k)) := by
  rw [mlExt, ← Equiv.sum_comp (bridge m).finsetCongr]
  refine sum_congr rfl fun T _ => ?_
  rw [Equiv.finsetCongr_apply, cof, map_bridge_symm, prod_map]
  rfl

/-- **Bridge, general point:** `f(w) = E[h(Z)]` for independent signs `Z` with means `w`. -/
theorem mlExt_cof_eq_sum (g : Cube (nn m) → ℝ) (w : Var m → ℝ) :
    mlExt (cof m g) w = ∑ z, wt (fun k => w (bridge m k)) z * g z := by
  rw [mlExt_cof, ext_eq_sum_wt]

/-- **Bridge, sign point:** `f = h` at sign points. -/
theorem mlExt_cof_zpt (g : Cube (nn m) → ℝ) (z : Cube (nn m)) :
    mlExt (cof m g) (zpt m z) = g z := by
  rw [mlExt_cof]
  simp only [zpt, Equiv.symm_apply_apply]
  exact ext_sign g z

/-- Every sign point is some `zpt m z`. -/
lemma isSign_eq_zpt {w : Var m → ℝ} (hw : IsSign w) :
    w = zpt m (fun k => decide (w (bridge m k) = 1)) := by
  funext v
  simp only [zpt, Equiv.apply_symm_apply]
  rcases hw v with h | h
  · simp [h, sgn]
  · rw [h]; norm_num [sgn]

/-- `Bounded`: `|f| ≤ 1` on `[-1,1]^{2N}`. -/
theorem bounded_cof {g : Cube (nn m) → ℝ} (hg : ∀ z, |g z| ≤ 1) : Bounded (cof m g) := by
  intro w hw
  rw [mlExt_cof]
  exact abs_ext_le hg (fun k => hw _)

theorem bounded_cfib {ι : Type} [Fintype ι] (R : RProto (nn m) ι) : Bounded (cfib R) :=
  bounded_cof (abs_hfib_le (RProto.abs_eval_le R))

/-- Mixed second partial on the `Fin n` side. -/
def d2n {n : ℕ} (g : Cube n → ℝ) (p q : Fin n) (W : Fin n → ℝ) : ℝ :=
  ∑ T : Finset (Fin n), if p ∈ T ∧ q ∈ T then ghat g T * ∏ k ∈ (T.erase p).erase q, W k else 0

theorem d2_cof (g : Cube (nn m) → ℝ) (i j : Var m) (w : Var m → ℝ) :
    d2 (cof m g) i j w = d2n g ((bridge m).symm i) ((bridge m).symm j) (fun k => w (bridge m k)) := by
  rw [d2, ← Equiv.sum_comp (bridge m).finsetCongr]
  refine sum_congr rfl fun T _ => ?_
  rw [Equiv.finsetCongr_apply, cof, map_bridge_symm]
  have hmem : ∀ a, a ∈ T.map (bridge m).toEmbedding ↔ (bridge m).symm a ∈ T := fun a => by
    rw [Finset.mem_map_equiv]
  have herase : ((T.map (bridge m).toEmbedding).erase i).erase j =
      ((T.erase ((bridge m).symm i)).erase ((bridge m).symm j)).map (bridge m).toEmbedding := by
    rw [map_erase, map_erase]
    simp
  simp only [hmem, herase, prod_map]
  rfl

end PartB

/-! ## Part C. Restriction closure -/

section PartC

variable {n : ℕ}

/-- Precompose Alice's input with `fa` and Bob's with `fb`. Same tree, same depth. -/
def pre (fa fb : Cube n → Cube n) : Proto n → Proto n
  | .leaf b => .leaf b
  | .alice f l r => .alice (fun x => f (fa x)) (pre fa fb l) (pre fa fb r)
  | .bob g l r => .bob (fun y => g (fb y)) (pre fa fb l) (pre fa fb r)

theorem depth_pre (fa fb : Cube n → Cube n) : ∀ p : Proto n, (pre fa fb p).depth = p.depth
  | .leaf _ => rfl
  | .alice f l r => by simp only [pre, Proto.depth, depth_pre fa fb l, depth_pre fa fb r]
  | .bob g l r => by simp only [pre, Proto.depth, depth_pre fa fb l, depth_pre fa fb r]

theorem out_pre (fa fb : Cube n → Cube n) :
    ∀ (p : Proto n) (x y : Cube n), (pre fa fb p).out x y = p.out (fa x) (fb y)
  | .leaf _, _, _ => rfl
  | .alice f l r, x, y => by simp only [pre, Proto.out, out_pre fa fb l, out_pre fa fb r]
  | .bob g l r, x, y => by simp only [pre, Proto.out, out_pre fa fb l, out_pre fa fb r]

theorem eval_pre (fa fb : Cube n → Cube n) (p : Proto n) (x y : Cube n) :
    (pre fa fb p).eval x y = p.eval (fa x) (fb y) := by
  simp only [Proto.eval, out_pre]

/-- Keep the coordinates with `K i = true` from `x`, take the others from `r`. -/
def merge (K : Fin n → Bool) (x r : Cube n) : Cube n := fun i => if K i then x i else r i

lemma merge_invol (K : Fin n → Bool) :
    Function.Involutive (fun p : Cube n × Cube n => (merge K p.1 p.2, merge K p.2 p.1)) := by
  rintro ⟨x, r⟩
  simp only [Prod.mk.injEq]
  constructor <;> funext i <;> simp only [merge] <;> cases K i <;> rfl

/-- Mixing: `(x, r) ↦ merge K x r` pushes the uniform law on pairs to `2^n` copies of the
uniform law. -/
lemma sum_merge (K : Fin n → Bool) (G : Cube n → ℝ) :
    ∑ x : Cube n, ∑ r : Cube n, G (merge K x r) = 2 ^ n * ∑ a, G a := by
  rw [← Fintype.sum_prod_type' (fun x r => G (merge K x r))]
  have h := Equiv.sum_comp (merge_invol K).toPerm (fun p : Cube n × Cube n => G p.1)
  simp only [Function.Involutive.coe_toPerm] at h
  rw [h, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, card_cube, mul_sum]

lemma yz_merge (K : Fin n → Bool) (x r z ρ : Cube n) :
    yz (merge K x r) (merge K z ρ) = merge K (yz x z) (fun i => r i == ρ i) := by
  funext i; simp only [yz, merge]; cases K i <;> rfl

lemma xp_merge (K : Fin n → Bool) (x r y ρ : Cube n) :
    xp (merge K x r) (merge K y (fun i => r i == ρ i)) = merge K (xp x y) ρ := by
  funext i; simp only [xp, merge]
  cases K i
  · simp only [Bool.false_eq_true, ite_false]; cases r i <;> cases ρ i <;> rfl
  · rfl

variable {ι : Type} [Fintype ι] {Θ : Type} [Fintype Θ]

/-- **Restricted protocol.** Shared coins `(θ, r, j)`: `θ ~ μ` picks the restriction
(keep set `K θ`, fixed XOR values `ρ θ`), `r` is uniform, `j ~ R.w` is the coin of `R`.
Alice plays `merge (K θ) x r`, Bob plays `merge (K θ) y (r ⊙ ρ θ)`, so the fixed XOR
coordinates equal `ρ θ` and Alice's input stays uniform. -/
def restrProto (R : RProto n ι) (μ : Θ → ℝ) (hμ0 : ∀ θ, 0 ≤ μ θ) (hμ1 : ∑ θ, μ θ = 1)
    (K : Θ → Fin n → Bool) (ρ : Θ → Cube n) : RProto n (Θ × Cube n × ι) where
  w := fun a => μ a.1 * ((2 ^ n : ℝ)⁻¹ * R.w a.2.2)
  w_nonneg := fun a => mul_nonneg (hμ0 _) (mul_nonneg (by positivity) (R.w_nonneg _))
  w_sum := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul, R.w_sum, mul_one, sum_const,
      card_univ, nsmul_eq_mul, card_cube]
    rw [inv_mul_cancel₀ (by positivity), mul_one, hμ1]
  comp := fun a => pre (fun x => merge (K a.1) x a.2.1)
    (fun y => merge (K a.1) y (fun i => a.2.1 i == ρ a.1 i)) (R.comp a.2.2)

variable (R : RProto n ι) (μ : Θ → ℝ) (hμ0 : ∀ θ, 0 ≤ μ θ) (hμ1 : ∑ θ, μ θ = 1)
  (K : Θ → Fin n → Bool) (ρ : Θ → Cube n)

theorem restr_cost {d : ℕ} (hR : R.Cost d) : (restrProto R μ hμ0 hμ1 K ρ).Cost d := by
  intro a
  simp only [restrProto, depth_pre]
  exact hR _

theorem eval_restr (ω : Omega n) :
    (restrProto R μ hμ0 hμ1 K ρ).eval ω = ∑ θ, μ θ * ((2 ^ n : ℝ)⁻¹ *
      ∑ r : Cube n, R.eval (merge (K θ) ω.1 r, merge (K θ) ω.2 (fun i => r i == ρ θ i))) := by
  simp only [RProto.eval, restrProto, eval_pre, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun r _ => sum_congr rfl fun j _ => by ring

/-- **Restriction closure.** The XOR fiber of the restricted protocol is the `μ`-average of
the restrictions `z ↦ h(merge (K θ) z (ρ θ))` of the XOR fiber `h` of `R`. -/
theorem hfib_restr (z : Cube n) :
    hfib (restrProto R μ hμ0 hμ1 K ρ).eval z =
      ∑ θ, μ θ * hfib R.eval (merge (K θ) z (ρ θ)) := by
  rw [hfib_eq]
  simp only [eval_restr, ← yz_merge]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun θ _ => ?_
  rw [← mul_sum, ← mul_sum,
    sum_merge (K θ) (fun a => R.eval (a, yz a (merge (K θ) z (ρ θ)))), hfib_eq]
  field_simp

/-- Every fibre point of the restricted protocol is a mixture of fibre points of `R` with
the fixed XOR coordinates set to `ρ θ` (worst-case form of the closure). -/
theorem restr_fiber (x y : Cube n) (θ : Θ) (r : Cube n) :
    xp (merge (K θ) x r) (merge (K θ) y (fun i => r i == ρ θ i)) = merge (K θ) (xp x y) (ρ θ) :=
  xp_merge _ _ _ _ _

include hμ0 hμ1 in
/-- **Theorem 1 on random restrictions:** for every distribution `μ` of restrictions, the
level-2 weight of the expected restriction of `h` is at most `A₀ = 2^103 d ℓ^9`. -/
theorem level_two_restr {d ell : ℕ} (hR : R.Cost d) (hell : 2 ≤ ell) (hn : 2 * n ≤ 2 ^ ell) :
    ∑ S ∈ powersetCard 2 (univ : Finset (Fin n)),
      |ghat (fun z => ∑ θ, μ θ * hfib R.eval (merge (K θ) z (ρ θ))) S| ≤
        2 ^ 103 * (d : ℝ) * (ell : ℝ) ^ 9 := by
  have h := XorFG.Refine.level_two_rand (restrProto R μ hμ0 hμ1 K ρ) d ell
    (restr_cost R μ hμ0 hμ1 K ρ hR) hell hn
  rw [L1k_eq_hhat] at h
  have hf : hfib (restrProto R μ hμ0 hμ1 K ρ).eval =
      fun z => ∑ θ, μ θ * hfib R.eval (merge (K θ) z (ρ θ)) :=
    funext (hfib_restr R μ hμ0 hμ1 K ρ)
  simp only [hhat_eq_ghat, hf] at h
  exact h

/-- **Theorem 1 on a fixed restriction.** -/
theorem level_two_restr_det {d ell : ℕ} (hR : R.Cost d) (hell : 2 ≤ ell) (hn : 2 * n ≤ 2 ^ ell)
    (K0 : Fin n → Bool) (ρ0 : Cube n) :
    ∑ S ∈ powersetCard 2 (univ : Finset (Fin n)),
      |ghat (fun z => hfib R.eval (merge K0 z ρ0)) S| ≤ 2 ^ 103 * (d : ℝ) * (ell : ℝ) ^ 9 := by
  have h := level_two_restr R (fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one) (by simp)
    (fun _ => K0) (fun _ => ρ0) hR hell hn
  simpa using h

end PartC

/-! ## Part D. eq (hessian) and the four-point bound -/

section PartD

variable {n : ℕ}

/-- One coordinate of the random restriction: free with probability `1/2`, otherwise a sign
`b` with probability `(1 + 2a sgn b)/4` (mean `2a` given fixed). -/
def qo (a : ℝ) : Option Bool → ℝ
  | none => 1 / 2
  | some b => (1 + 2 * a * sgn b) / 4

/-- Product law of the random restriction. -/
def hmu (W : Fin n → ℝ) (θ : Fin n → Option Bool) : ℝ := ∏ i, qo (W i) (θ i)

/-- Keep set and fixed values of a restriction `θ` (`none` = free). -/
def keepθ (θ : Fin n → Option Bool) : Fin n → Bool := fun i => (θ i).isNone
def valθ (θ : Fin n → Option Bool) : Cube n := fun i => (θ i).getD true

lemma merge_θ (θ : Fin n → Option Bool) (z : Cube n) :
    merge (keepθ θ) z (valθ θ) = fun i => (θ i).getD (z i) := by
  have aux : ∀ (o : Option Bool) (s : Bool),
      (if o.isNone = true then s else o.getD true) = o.getD s := by
    intro o s; cases o <;> rfl
  funext i; exact aux _ _

lemma qo_nonneg {a : ℝ} (ha : |a| ≤ 1 / 2) (o : Option Bool) : 0 ≤ qo a o := by
  have h := abs_le.1 ha
  cases o with
  | none => norm_num [qo]
  | some b => cases b <;> simp [qo, sgn] <;> linarith [h.1, h.2]

lemma hmu_nonneg {W : Fin n → ℝ} (hW : ∀ i, |W i| ≤ 1 / 2) (θ : Fin n → Option Bool) :
    0 ≤ hmu W θ := prod_nonneg fun i _ => qo_nonneg (hW i) _

lemma hmu_sum (W : Fin n → ℝ) : ∑ θ, hmu W θ = 1 := by
  simp only [hmu]
  rw [← Fintype.prod_sum (fun i o => qo (W i) o)]
  refine prod_eq_one fun i _ => ?_
  simp [Fintype.sum_option, qo, sgn]; ring

lemma sum_qo_ind (a : ℝ) (s s' : Bool) :
    ∑ o : Option Bool, qo a o * (if o.getD s = s' then 1 else 0) =
      (1 + (a + sgn s / 2) * sgn s') / 2 := by
  simp only [Fintype.sum_option, Fintype.sum_bool, qo, Option.getD_none, Option.getD_some]
  cases s <;> cases s' <;> norm_num [sgn] <;> ring

/-- The expected restriction is `z ↦ f(w + z/2)`. -/
theorem avg_restr (W : Fin n → ℝ) (g : Cube n → ℝ) (z : Cube n) :
    ∑ θ, hmu W θ * g (merge (keepθ θ) z (valθ θ)) = ext g (fun k => W k + sgn (z k) / 2) := by
  rw [ext_eq_sum_wt]
  have hg : ∀ θ : Fin n → Option Bool, g (merge (keepθ θ) z (valθ θ)) =
      ∑ z' : Cube n, (if (fun i => (θ i).getD (z i)) = z' then 1 else 0) * g z' := by
    intro θ
    rw [merge_θ]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp only [hg, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun z' _ => ?_
  rw [← sum_mul]
  congr 1
  have hprod : ∀ θ : Fin n → Option Bool,
      hmu W θ * (if (fun i => (θ i).getD (z i)) = z' then (1 : ℝ) else 0) =
        ∏ i, (qo (W i) (θ i) * if (θ i).getD (z i) = z' i then 1 else 0) := by
    intro θ
    rw [prod_mul_distrib, Fintype.prod_boole, hmu]
    congr 2
    simp only [funext_iff]
  simp only [hprod]
  rw [← Fintype.prod_sum (fun i o => qo (W i) o * if o.getD (z i) = z' i then (1 : ℝ) else 0)]
  simp only [wt, sum_qo_ind]

lemma prod_mem_univ (T : Finset (Fin n)) (f : Fin n → ℝ) :
    ∏ k ∈ T, f k = ∏ k, if k ∈ T then f k else 1 := by
  rw [prod_ite_mem, univ_inter]

lemma avg_prodfun (F : Fin n → Bool → ℝ) :
    avg (fun z : Cube n => ∏ k, F k (z k)) = ∏ k, (F k true + F k false) / 2 := by
  rw [avg_eq, sum_prod_cube, prod_div_distrib, two_pow_card]

lemma prod_H_aux {i j : Fin n} (hij : i ≠ j) (H W : Fin n → ℝ) (T : Finset (Fin n))
    (hU : ∀ k, k ≠ i → k ≠ j → H k = if k ∈ T then W k else 1)
    (hi : H i = if i ∈ T then 1 / 2 else 0) (hj : H j = if j ∈ T then 1 / 2 else 0) :
    ∏ k, H k = if i ∈ T ∧ j ∈ T then (1 / 4) * ∏ k ∈ (T.erase i).erase j, W k else 0 := by
  have hji : j ∈ (univ : Finset (Fin n)).erase i := mem_erase.2 ⟨hij.symm, mem_univ _⟩
  rw [← mul_prod_erase univ H (mem_univ i), ← mul_prod_erase _ H hji, hi, hj]
  have hrest : ∏ k ∈ ((univ : Finset (Fin n)).erase i).erase j, H k =
      ∏ k ∈ (T.erase i).erase j, W k := by
    rw [prod_congr rfl (fun k hk => hU k (ne_of_mem_erase (mem_of_mem_erase hk))
      (ne_of_mem_erase hk)), prod_ite_mem]
    congr 1
    ext k; simp only [mem_inter, mem_erase, mem_univ]; tauto
  rw [hrest]
  by_cases h1 : i ∈ T <;> by_cases h2 : j ∈ T <;> simp [h1, h2]; ring

/-- Coefficient of `χ_{ij}` in `z ↦ Π_{k∈T} (W_k + z_k/2)`. -/
lemma avg_shift_chi {i j : Fin n} (hij : i ≠ j) (W : Fin n → ℝ) (T : Finset (Fin n)) :
    avg (fun z : Cube n => (∏ k ∈ T, (W k + sgn (z k) / 2)) * chi {i, j} z) =
      if i ∈ T ∧ j ∈ T then (1 / 4) * ∏ k ∈ (T.erase i).erase j, W k else 0 := by
  have hfun : (fun z : Cube n => (∏ k ∈ T, (W k + sgn (z k) / 2)) * chi {i, j} z) =
      fun z => ∏ k, ((if k ∈ T then W k + sgn (z k) / 2 else 1) *
        (if k ∈ ({i, j} : Finset (Fin n)) then sgn (z k) else 1)) := by
    funext z
    rw [prod_mul_distrib, ← prod_mem_univ, chi, ← prod_mem_univ]
  rw [hfun, avg_prodfun (fun k s => (if k ∈ T then W k + sgn s / 2 else 1) *
        (if k ∈ ({i, j} : Finset (Fin n)) then sgn s else 1))]
  apply prod_H_aux hij _ W T
  · intro k hki hkj
    have : k ∉ ({i, j} : Finset (Fin n)) := by simp [hki, hkj]
    simp only [this, ite_false]
    split_ifs <;> norm_num [sgn]; ring
  · simp only [mem_insert, mem_singleton, true_or, ite_true]
    split_ifs <;> norm_num [sgn]; ring
  · simp only [mem_insert, mem_singleton, or_true, ite_true]
    split_ifs <;> norm_num [sgn]; ring

/-- **Quadratic coefficients of the expected restriction:** `ĥ_w({i,j}) = ∂_{ij} f(w) / 4`. -/
theorem ghat_shift {i j : Fin n} (hij : i ≠ j) (g : Cube n → ℝ) (W : Fin n → ℝ) :
    ghat (fun z => ext g (fun k => W k + sgn (z k) / 2)) {i, j} = d2n g i j W / 4 := by
  simp only [ghat, ext, sum_mul]
  rw [avg_eq, sum_comm, sum_div, d2n, sum_div]
  refine sum_congr rfl fun T _ => ?_
  have h := avg_shift_chi hij W T
  rw [avg_eq] at h
  simp only [mul_assoc, ← mul_sum, mul_div_assoc, h]
  split_ifs
  · simp only [ghat]; ring
  · ring

/-- Mixed partials as a four-point difference. -/
lemma prod_two {α : Type*} [DecidableEq α] {i j : α} (hij : i ≠ j) (S : Finset α) (v : α → ℝ) :
    ∏ k ∈ S, v k = (if i ∈ S then v i else 1) * (if j ∈ S then v j else 1) *
      ∏ k ∈ (S.erase i).erase j, v k := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · have hj' : j ∈ S.erase i := mem_erase.2 ⟨hij.symm, hj⟩
    simp only [hi, hj, ite_true]
    rw [mul_assoc, mul_prod_erase _ v hj', mul_prod_erase _ v hi]
  · have : j ∉ S.erase i := fun h => hj (mem_of_mem_erase h)
    simp only [hi, hj, ite_true, ite_false, mul_one]
    rw [erase_eq_of_notMem this, mul_prod_erase _ v hi]
  · have : j ∈ S.erase i := mem_erase.2 ⟨hij.symm, hj⟩
    simp only [hi, hj, ite_true, ite_false, one_mul]
    rw [erase_eq_of_notMem hi, mul_prod_erase _ v hj]
  · simp only [hi, hj, ite_false, one_mul]
    rw [erase_eq_of_notMem hi, erase_eq_of_notMem hj]

open XorFG.CorHyp in
theorem four_point {m : ℕ} (c : Finset (Var m) → ℝ) {i j : Var m} (hij : i ≠ j)
    (w : Var m → ℝ) :
    d2 c i j w = (mlExt c (Function.update (Function.update w i 1) j 1)
      - mlExt c (Function.update (Function.update w i 1) j (-1))
      - mlExt c (Function.update (Function.update w i (-1)) j 1)
      + mlExt c (Function.update (Function.update w i (-1)) j (-1))) / 4 := by
  have hu : ∀ a b : ℝ, ∀ S : Finset (Var m),
      ∏ k ∈ S, Function.update (Function.update w i a) j b k =
        (if i ∈ S then a else 1) * (if j ∈ S then b else 1) * ∏ k ∈ (S.erase i).erase j, w k := by
    intro a b S
    rw [prod_two hij]
    have h1 : Function.update (Function.update w i a) j b i = a := by
      rw [Function.update_of_ne hij, Function.update_self]
    have h2 : Function.update (Function.update w i a) j b j = b := Function.update_self _ _ _
    rw [h1, h2]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hk),
      Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hk))]
  simp only [mlExt, d2, hu, ← sum_sub_distrib, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]; ring

open XorFG.CorHyp in
/-- `|∂_{ij} f| ≤ 1` on `[-1,1]^{2N}` from `|f| ≤ 1`. -/
theorem abs_d2_le {m : ℕ} {c : Finset (Var m) → ℝ} (hc : Bounded c) {i j : Var m} (hij : i ≠ j)
    {w : Var m → ℝ} (hw : ∀ k, |w k| ≤ 1) : |d2 c i j w| ≤ 1 := by
  have hb : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      |mlExt c (Function.update (Function.update w i a) j b)| ≤ 1 := by
    intro a b ha hb'
    refine hc _ fun k => ?_
    simp only [Function.update_apply]
    split_ifs
    · exact hb'
    · exact ha
    · exact hw k
  have h1 := hb 1 1 (by norm_num) (by norm_num)
  have h2 := hb 1 (-1) (by norm_num) (by norm_num)
  have h3 := hb (-1) 1 (by norm_num) (by norm_num)
  have h4 := hb (-1) (-1) (by norm_num) (by norm_num)
  rw [four_point c hij, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (by norm_num)]
  calc _ ≤ |mlExt c (Function.update (Function.update w i 1) j 1)|
        + |mlExt c (Function.update (Function.update w i 1) j (-1))|
        + |mlExt c (Function.update (Function.update w i (-1)) j 1)|
        + |mlExt c (Function.update (Function.update w i (-1)) j (-1))| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ 4 := by linarith

end PartD

/-! ## Part D'. `CrossHess` for the coefficient function of a protocol -/

section PartD2

open XorFG.CorHyp

variable {m : ℕ} {ι : Type} [Fintype ι]

lemma bridge_inl_ne_inr (a b : Cube' m) :
    (bridge m).symm (Sum.inl a) ≠ (bridge m).symm (Sum.inr b) := by
  intro h
  exact Sum.inl_ne_inr ((bridge m).symm.injective h)

/-- Cross pairs `{u_a, v_b}` are distinct 2-sets. -/
lemma sum_pairs_le (F : Finset (Fin (nn m)) → ℝ) (hF : ∀ U, 0 ≤ F U) :
    ∑ a : Cube' m, ∑ b : Cube' m, F {(bridge m).symm (Sum.inl a), (bridge m).symm (Sum.inr b)} ≤
      ∑ U ∈ powersetCard 2 (univ : Finset (Fin (nn m))), F U := by
  set p : Cube' m → Fin (nn m) := fun a => (bridge m).symm (Sum.inl a) with hp
  set q : Cube' m → Fin (nn m) := fun b => (bridge m).symm (Sum.inr b) with hq
  have hpq : ∀ a b, p a ≠ q b := bridge_inl_ne_inr
  have hpi : ∀ a a', p a = p a' → a = a' := fun a a' h =>
    Sum.inl_injective ((bridge m).symm.injective h)
  have hqi : ∀ b b', q b = q b' → b = b' := fun b b' h =>
    Sum.inr_injective ((bridge m).symm.injective h)
  rw [← sum_product' (s := (univ : Finset (Cube' m))) (t := univ) (f := fun a b => F {p a, q b})]
  have hinj : ∀ x ∈ (univ : Finset (Cube' m)) ×ˢ (univ : Finset (Cube' m)),
      ∀ y ∈ (univ : Finset (Cube' m)) ×ˢ (univ : Finset (Cube' m)),
      ({p x.1, q x.2} : Finset (Fin (nn m))) = {p y.1, q y.2} → x = y := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : p a ∈ ({p a', q b'} : Finset (Fin (nn m))) := h ▸ mem_insert_self _ _
    have h2 : q b ∈ ({p a', q b'} : Finset (Fin (nn m))) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd h2.symm (hpq a' b)
      · rw [hpi a a' h1, hqi b b' h2]
    · exact absurd h1 (hpq a b')
  rw [← sum_image (f := F) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun U _ _ => hF U)
  intro U hU
  rw [mem_image] at hU
  obtain ⟨⟨a, b⟩, -, rfl⟩ := hU
  rw [mem_powersetCard]
  exact ⟨subset_univ _, card_pair (hpq a b)⟩

/-- **eq (hessian) and the four-point bound.** The coefficient function of the XOR fiber of a
randomized protocol of cost `≤ d` satisfies `CrossHess` with `A₀ = 2^103 d ℓ^9`. -/
theorem crossHess_cfib (R : RProto (nn m) ι) {d ell : ℕ} (hR : R.Cost d) (hell : 2 ≤ ell)
    (hn : 2 * nn m ≤ 2 ^ ell) : CrossHess (cfib R) (2 ^ 103 * (d : ℝ) * (ell : ℝ) ^ 9) := by
  refine ⟨fun w hw => ?_, fun w hw a b => abs_d2_le (bounded_cfib R) Sum.inl_ne_inr hw⟩
  set W : Fin (nn m) → ℝ := fun k => w (bridge m k) with hWdef
  have hW : ∀ k, |W k| ≤ 1 / 2 := fun k => hw _
  set G : Cube (nn m) → ℝ := fun z => ∑ θ, hmu W θ * hfib R.eval (merge (keepθ θ) z (valθ θ))
    with hG
  have hGext : G = fun z => ext (hfib R.eval) (fun k => W k + sgn (z k) / 2) :=
    funext (avg_restr W (hfib R.eval))
  have hkey : ∀ a b, |d2 (cfib R) (Sum.inl a) (Sum.inr b) w| =
      4 * |ghat G {(bridge m).symm (Sum.inl a), (bridge m).symm (Sum.inr b)}| := by
    intro a b
    rw [cfib, d2_cof, hGext, ghat_shift (bridge_inl_ne_inr a b), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  have hL := level_two_restr R (hmu W) (hmu_nonneg hW) (hmu_sum W) keepθ valθ hR hell hn
  calc ∑ a : Cube' m, ∑ b : Cube' m, |d2 (cfib R) (Sum.inl a) (Sum.inr b) w|
      = 4 * ∑ a : Cube' m, ∑ b : Cube' m,
          |ghat G {(bridge m).symm (Sum.inl a), (bridge m).symm (Sum.inr b)}| := by
        simp only [hkey, mul_sum]
    _ ≤ 4 * ∑ U ∈ powersetCard 2 (univ : Finset (Fin (nn m))), |ghat G U| := by
        gcongr
        exact sum_pairs_le (fun U => |ghat G U|) (fun _ => abs_nonneg _)
    _ ≤ 4 * (2 ^ 103 * (d : ℝ) * (ell : ℝ) ^ 9) := by gcongr

/-- Unordered pairs `i < j` are distinct 2-sets. -/
lemma sum_lt_pairs_le {n : ℕ} (F : Finset (Fin n) → ℝ) (hF : ∀ U, 0 ≤ F U) :
    ∑ i : Fin n, ∑ j ∈ Ioi i, F {i, j} ≤ ∑ U ∈ powersetCard 2 (univ : Finset (Fin n)), F U := by
  rw [sum_sigma' (s := univ) (t := fun i => Ioi i) (f := fun i j => F {i, j})]
  have hinj : ∀ x ∈ (univ : Finset (Fin n)).sigma (fun i => Ioi i),
      ∀ y ∈ (univ : Finset (Fin n)).sigma (fun i => Ioi i),
      ({x.1, x.2} : Finset (Fin n)) = {y.1, y.2} → x = y := by
    rintro ⟨i, j⟩ hx ⟨i', j'⟩ hy h
    simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx hy
    have h1 : i ∈ ({i', j'} : Finset (Fin n)) := h ▸ mem_insert_self _ _
    have h2 : j ∈ ({i', j'} : Finset (Fin n)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl
    · rcases h2 with rfl | rfl
      · exact absurd hx (lt_irrefl _)
      · rfl
    · rcases h2 with rfl | rfl
      · exact absurd (hx.trans hy) (lt_irrefl _)
      · exact absurd hx (lt_irrefl _)
  rw [← sum_image (f := F) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun U _ _ => hF U)
  intro U hU
  rw [mem_image] at hU
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := hU
  simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hij
  rw [mem_powersetCard]
  exact ⟨subset_univ _, card_pair (ne_of_lt hij)⟩

/-- **eq (hessian), all pairs:** `Σ_{i<j} |∂_{ij} f(w)| ≤ 4A₀` for `‖w‖_∞ ≤ 1/2`, on the
`Fin n` side, for any `n` with `2n ≤ 2^ℓ`. -/
theorem hessian_full {n : ℕ} {ι : Type} [Fintype ι] (R : RProto n ι) {d ell : ℕ}
    (hR : R.Cost d) (hell : 2 ≤ ell) (hn : 2 * n ≤ 2 ^ ell) {W : Fin n → ℝ}
    (hW : ∀ i, |W i| ≤ 1 / 2) :
    ∑ i : Fin n, ∑ j ∈ Ioi i, |d2n (hfib R.eval) i j W| ≤
      4 * (2 ^ 103 * (d : ℝ) * (ell : ℝ) ^ 9) := by
  set G : Cube n → ℝ := fun z => ∑ θ, hmu W θ * hfib R.eval (merge (keepθ θ) z (valθ θ))
    with hG
  have hGext : G = fun z => ext (hfib R.eval) (fun k => W k + sgn (z k) / 2) :=
    funext (avg_restr W (hfib R.eval))
  have hkey : ∀ i, ∀ j ∈ Ioi i, |d2n (hfib R.eval) i j W| = 4 * |ghat G {i, j}| := by
    intro i j hj
    rw [hGext, ghat_shift (ne_of_lt (mem_Ioi.1 hj)), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  have hL := level_two_restr R (hmu W) (hmu_nonneg hW) (hmu_sum W) keepθ valθ hR hell hn
  calc ∑ i : Fin n, ∑ j ∈ Ioi i, |d2n (hfib R.eval) i j W|
      = 4 * ∑ i : Fin n, ∑ j ∈ Ioi i, |ghat G {i, j}| := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j hj => hkey i j hj
    _ ≤ 4 * ∑ U ∈ powersetCard 2 (univ : Finset (Fin n)), |ghat G U| := by
        gcongr
        exact sum_lt_pairs_le (fun U => |ghat G U|) (fun _ => abs_nonneg _)
    _ ≤ 4 * (2 ^ 103 * (d : ℝ) * (ell : ℝ) ^ 9) := by gcongr

end PartD2

/-! ## Part E. The `Forr ∘ XOR` promise problem -/

section PartE

open XorFG.CorHyp

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- Probability (over the coins) that `R` outputs `sgn b` on `(x, y)`. -/
def PrOut (R : RProto n ι) (b : Bool) (x y : Cube n) : ℝ :=
  ∑ j, R.w j * if (R.comp j).out x y = b then 1 else 0

lemma eval_eq_PrOut (R : RProto n ι) (x y : Cube n) :
    R.eval (x, y) = PrOut R true x y - PrOut R false x y := by
  simp only [RProto.eval, PrOut, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Proto.eval]
  cases (R.comp j).out x y <;> simp [sgn]

lemma PrOut_add (R : RProto n ι) (x y : Cube n) : PrOut R true x y + PrOut R false x y = 1 := by
  simp only [PrOut, ← sum_add_distrib]
  calc ∑ j, (R.w j * (if (R.comp j).out x y = true then 1 else 0) +
        R.w j * (if (R.comp j).out x y = false then 1 else 0)) = ∑ j, R.w j := by
        refine sum_congr rfl fun j _ => ?_
        cases (R.comp j).out x y <;> simp
    _ = 1 := R.w_sum

/-- **The `Forr ∘ XOR` promise problem with gap `t`, worst-case error `≤ 1/3`.** On every input
`(x, y)` whose XOR `z = x ⊙ y` (read as `(u, v)` through `bridge`) has `Forr(u,v) ≥ t/2`, the
protocol outputs `+1` with probability `≥ 2/3`; when `Forr(u,v) ≤ t/4` it outputs `-1` with
probability `≥ 2/3`. -/
def SolvesForr {m : ℕ} (R : RProto (nn m) ι) (t : ℝ) : Prop :=
  ∀ x y : Cube (nn m),
    (t / 2 ≤ forr m (zpt m (xp x y)) → 2 / 3 ≤ PrOut R true x y) ∧
    (forr m (zpt m (xp x y)) ≤ t / 4 → 2 / 3 ≤ PrOut R false x y)

/-- **Promise.** -/
theorem promise_cfib {m : ℕ} (R : RProto (nn m) ι) {t : ℝ} (hS : SolvesForr R t) :
    Promise (cfib R) t := by
  intro w hw
  obtain ⟨z, rfl⟩ : ∃ z, w = zpt m z := ⟨_, isSign_eq_zpt hw⟩
  rw [cfib, mlExt_cof_zpt, hfib_eq]
  have hpos : (0 : ℝ) < 2 ^ nn m := by positivity
  have hcard : ∑ _x : Cube (nn m), (1 / 3 : ℝ) = 2 ^ nn m / 3 := by
    rw [sum_const, card_univ, nsmul_eq_mul, card_cube]; ring
  constructor
  · intro hf
    have hx : ∀ x : Cube (nn m), 1 / 3 ≤ R.eval (x, yz x z) := by
      intro x
      have h := (hS x (yz x z)).1 (by rw [xp_yz]; exact hf)
      rw [eval_eq_PrOut]
      linarith [PrOut_add R x (yz x z)]
    rw [le_div_iff₀ hpos]
    calc 1 / 3 * 2 ^ nn m = ∑ _x : Cube (nn m), (1 / 3 : ℝ) := by rw [hcard]; ring
      _ ≤ _ := sum_le_sum fun x _ => hx x
  · intro hf
    have hx : ∀ x : Cube (nn m), R.eval (x, yz x z) ≤ -(1 / 3) := by
      intro x
      have h := (hS x (yz x z)).2 (by rw [xp_yz]; exact hf)
      rw [eval_eq_PrOut]
      linarith [PrOut_add R x (yz x z)]
    rw [div_le_iff₀ hpos]
    calc ∑ x : Cube (nn m), R.eval (x, yz x z) ≤ ∑ _x : Cube (nn m), -(1 / 3 : ℝ) :=
          sum_le_sum fun x _ => hx x
      _ = -1 / 3 * 2 ^ nn m := by rw [sum_neg_distrib, hcard]; ring

end PartE

/-! ## Part F. Corollary 2 -/

section PartF

open XorFG.CorHyp

variable {ι : Type} [Fintype ι]

/-- `A₀ = 2^103 d ℓ^9` (irreducible, so that no tactic unfolds `2^103`). -/
@[irreducible] def A0 (d ell : ℕ) : ℝ := 2 ^ 103 * (d : ℝ) * (ell : ℝ) ^ 9

theorem A0_eq (d ell : ℕ) : A0 d ell = 2 ^ 103 * (d : ℝ) * (ell : ℝ) ^ 9 := by
  unfold A0; rfl

theorem crossHess_cfib_A0 {m : ℕ} (R : RProto (nn m) ι) {d ell : ℕ} (hR : R.Cost d)
    (hell : 2 ≤ ell) (hn : 2 * nn m ≤ 2 ^ ell) : CrossHess (cfib R) (A0 d ell) := by
  have h := crossHess_cfib R hR hell hn
  rw [← A0_eq] at h
  exact h

/-- **Corollary 2, strict form:** `√N ln N < A₀ = 2^103 d ℓ^9`. -/
theorem forr_lower_bound_strict (hG : GaussStep) {m : ℕ} (hm : 40 ≤ m) (R : RProto (nn m) ι)
    {d ell : ℕ} (hR : R.Cost d) (hell : 2 ≤ ell) (hn : 2 * nn m ≤ 2 ^ ell)
    (hS : SolvesForr R (1 / (100 * Real.log (2 ^ m)))) :
    Real.sqrt (2 ^ m) * Real.log (2 ^ m) < A0 d ell := by
  have h := hG m (cfib R) (A0 d ell) hm (bounded_cfib R) (crossHess_cfib_A0 R hR hell hn)
    (promise_cfib R hS)
  have hsq : 1 ≤ Real.sqrt (2 ^ m) := by
    rw [Real.one_le_sqrt]; exact one_le_pow₀ (by norm_num)
  have hlog : 1 ≤ Real.log (2 ^ m) := by
    rw [Real.log_pow]
    have h2 := Real.log_two_gt_d9
    have hm' : (40 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hX : 1 ≤ Real.sqrt (2 ^ m) * Real.log (2 ^ m) := by nlinarith
  nlinarith

/-- **Corollary 2, general `ℓ`.** Assuming the Gaussian interpolation step `GaussStep`
(Section 8, proved elsewhere), for `m ≥ 40`, `N = 2^m`, `n = 2N`, every randomized protocol of
cost `≤ d` solving the `Forr ∘ XOR` promise problem with gap `t = 1/(100 ln N)` and worst-case
error `≤ 1/3` has `d > 2^{-103} √N ln N / ℓ^9` for every `ℓ ≥ 2` with `2n ≤ 2^ℓ`. -/
theorem forr_lower_bound (hG : GaussStep) {m : ℕ} (hm : 40 ≤ m) (R : RProto (nn m) ι)
    {d ell : ℕ} (hR : R.Cost d) (hell : 2 ≤ ell) (hn : 2 * nn m ≤ 2 ^ ell)
    (hS : SolvesForr R (1 / (100 * Real.log (2 ^ m)))) :
    Real.sqrt (2 ^ m) * Real.log (2 ^ m) / (2 ^ 103 * (ell : ℝ) ^ 9) ≤ d := by
  have hXA := forr_lower_bound_strict hG hm R hR hell hn hS
  have hl : (0 : ℝ) ≤ 2 ^ 103 * (ell : ℝ) ^ 9 := by positivity
  refine div_le_of_le_mul₀ hl (Nat.cast_nonneg d) ?_
  calc Real.sqrt (2 ^ m) * Real.log (2 ^ m) ≤ A0 d ell := hXA.le
    _ = d * (2 ^ 103 * (ell : ℝ) ^ 9) := by rw [A0_eq]; ring

/-- **Corollary 2 with `ℓ = m + 2 = ⌈log₂(2n)⌉`.** -/
theorem forr_lower_bound_m (hG : GaussStep) {m : ℕ} (hm : 40 ≤ m) (R : RProto (nn m) ι)
    {d : ℕ} (hR : R.Cost d) (hS : SolvesForr R (1 / (100 * Real.log (2 ^ m)))) :
    Real.sqrt (2 ^ m) * Real.log (2 ^ m) / (2 ^ 103 * ((m : ℝ) + 2) ^ 9) ≤ d := by
  have h := forr_lower_bound hG hm R hR (ell := m + 2) (by omega)
    (by rw [pow_add]; ring_nf; omega) hS
  push_cast at h
  exact h

end PartF

end XorFG.Restrict

#print axioms XorFG.Restrict.ext_eq_sum_wt
#print axioms XorFG.Restrict.ext_sign
#print axioms XorFG.Restrict.hfib_eq
#print axioms XorFG.Restrict.mlExt_cof
#print axioms XorFG.Restrict.mlExt_cof_eq_sum
#print axioms XorFG.Restrict.mlExt_cof_zpt
#print axioms XorFG.Restrict.bounded_cfib
#print axioms XorFG.Restrict.d2_cof
#print axioms XorFG.Restrict.restr_cost
#print axioms XorFG.Restrict.hfib_restr
#print axioms XorFG.Restrict.level_two_restr
#print axioms XorFG.Restrict.level_two_restr_det
#print axioms XorFG.Restrict.avg_restr
#print axioms XorFG.Restrict.ghat_shift
#print axioms XorFG.Restrict.four_point
#print axioms XorFG.Restrict.abs_d2_le
#print axioms XorFG.Restrict.crossHess_cfib
#print axioms XorFG.Restrict.hessian_full
#print axioms XorFG.Restrict.promise_cfib
#print axioms XorFG.Restrict.forr_lower_bound_strict
#print axioms XorFG.Restrict.forr_lower_bound
#print axioms XorFG.Restrict.forr_lower_bound_m
