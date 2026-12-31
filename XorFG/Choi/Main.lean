import XorFG.Choi.Main6
import XorFG.Choi.Lemma4

/-!
# Choi, Theorem 1 (GSTW Conjecture 1.8): the final statements

Blueprint sections 1.2 and 4.7. Source: K. Choi, Zenodo 10.5281/zenodo.25145088, Theorem 1.

`Main1`–`Main6` prove everything under the hypothesis `hL4 : Lemma4Stmt` (Lemma 4, eq. (15),
in the general-slot form of blueprint section 4.4). Here `lemma4Stmt_holds` discharges it from
`lemma4_frobT` and `lemma4_flatT` of `XorFG/Choi/Lemma4.lean`, and the blueprint statements
`thm1_frac`, `thm1_proto`, `thm1_rand`, `thm1_rand_ell` are stated verbatim, without hypotheses.
-/

noncomputable section

namespace XorFG.Choi

open XorFG.Prob XorFG.Hypercube XorFG.Protocol

/-- Lemma 4 (eq. (15)), general-slot form, as proved in `Lemma4.lean`. -/
theorem lemma4Stmt_holds : Lemma4Stmt :=
  ⟨fun hS hQ hc _ _ _ hs hsh => lemma4_frobT hS hQ hc hs hsh,
   fun hS hQ hc _ _ _ hs hsh U hU hU' => lemma4_flatT hS hQ hc hs hsh U hU hU'⟩

/-- **Theorem 1** for fractional rectangle partitions (eq. (3) with `c = 1 + ln W`). -/
theorem thm1_frac {n : ℕ} {ι : Type} [Fintype ι] (P : FracPart n ι) (k : ℕ) :
    L1k P.fn k ≤ ((Cchoi * k * Lam n) ^ 42 * Real.sqrt P.c) ^ k :=
  thm1_frac_of lemma4Stmt_holds P k

/-- **Theorem 1** for deterministic protocols of cost at most `b`. -/
theorem thm1_proto {n : ℕ} (p : Proto n) (b k : ℕ) (hb : 1 ≤ b) (hp : p.depth ≤ b) :
    L1k (fun ω => p.eval ω.1 ω.2) k ≤ ((Cchoi * k * Lam n) ^ 42 * Real.sqrt b) ^ k :=
  thm1_proto_of lemma4Stmt_holds p b k hb hp

/-- **Theorem 1** for randomized protocols of worst-case cost at most `b`. -/
theorem thm1_rand {n : ℕ} {ι : Type} [Fintype ι] (R : RProto n ι) (b k : ℕ)
    (hb : 1 ≤ b) (hR : R.Cost b) :
    L1k R.eval k ≤ ((Cchoi * k * Lam n) ^ 42 * Real.sqrt b) ^ k :=
  thm1_rand_of lemma4Stmt_holds R b k hb hR

/-- **Theorem 1**, in the form directly comparable with `XorFG.Refine.level_two_rand`. -/
theorem thm1_rand_ell {n : ℕ} {ι : Type} [Fintype ι] (R : RProto n ι) (b k ell : ℕ)
    (hb : 1 ≤ b) (hR : R.Cost b) (hn : 2 * n ≤ 2 ^ ell) :
    L1k R.eval k ≤ ((Cchoi * k * ell) ^ 42 * Real.sqrt b) ^ k :=
  thm1_rand_ell_of lemma4Stmt_holds R b k ell hb hR hn

end XorFG.Choi

#print axioms XorFG.Choi.lemma4Stmt_holds
#print axioms XorFG.Choi.thm1_frac
#print axioms XorFG.Choi.thm1_proto
#print axioms XorFG.Choi.thm1_rand
#print axioms XorFG.Choi.thm1_rand_ell
