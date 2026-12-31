import XorFG.Restrict
import XorFG.Gauss

/-!
# Corollary 2, unconditional

`Restrict.forr_lower_bound` with `CorHyp.GaussStep` discharged by `Gauss.gauss_step`.
-/

namespace XorFG.Corollary
open XorFG.Restrict XorFG.CorHyp XorFG.Protocol

/-- **Corollary 2 (eq. (forr))**: for `N = 2^m ≥ 2^40`, every randomized protocol of cost `≤ d`
solving the `Forr ∘ XOR` promise problem with gap `t = 1/(100 ln N)` and worst-case error
`≤ 1/3` satisfies `d ≥ √N ln N / (2^103 ℓ^9)` for every `ℓ ≥ 2` with `2n ≤ 2^ℓ`. -/
theorem forr_lower_bound {ι : Type} [Fintype ι] {m : ℕ} (hm : 40 ≤ m) (R : RProto (nn m) ι)
    {d ell : ℕ} (hR : R.Cost d) (hell : 2 ≤ ell) (hn : 2 * nn m ≤ 2 ^ ell)
    (hS : SolvesForr R (1 / (100 * Real.log (2 ^ m)))) :
    Real.sqrt (2 ^ m) * Real.log (2 ^ m) / (2 ^ 103 * (ell : ℝ) ^ 9) ≤ d :=
  Restrict.forr_lower_bound Gauss.gauss_step hm R hR hell hn hS

end XorFG.Corollary

#print axioms XorFG.Corollary.forr_lower_bound
