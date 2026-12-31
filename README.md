# XorFG: the Fourier growth conjecture for XOR fibers of protocols, formally verified in Lean 4

This repository contains a complete Lean 4 / Mathlib formalization of

- **Choi's Theorem 1** (K. Choi, Zenodo [10.5281/zenodo.25145088](https://doi.org/10.5281/zenodo.25145088), 13 Dec 2026): the conjecture of Girish, Sinha, Tal and Wu (FOCS 2023, Conjecture 1.8) at every level. For every randomized protocol of cost at most b on n-bit inputs and every k, the level-k Fourier mass of the XOR fiber satisfies L_{1,k}(h) <= ((2^10 k l)^42 sqrt(b))^k with 2n <= 2^l.
- **Correia's Theorem 1 at level two and Corollary 2** (T. Correia, Zenodo [10.5281/zenodo.25292332](https://doi.org/10.5281/zenodo.25292332), 16 Dec 2026): L_{1,2}(h) <= 2^103 b l^9, and the randomized lower bound Omega(sqrt(n)/log^8 n) for Forrelation composed with XOR.

The proofs start from the definition of a protocol tree and of a Walsh coefficient. The final theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and they are accepted by three kernel checkers (see below). Other results claimed in the two preprints (Choi's Theorem 3, Proposition 2 and Corollary 8, and Correia's bounds above level two) are not formalized here.

The accompanying paper is [`paper/xorfg-paper.pdf`](paper/xorfg-paper.pdf).

**Author:** Chon-Fai Kam (Università degli Studi di Palermo; Université Paris Cité and Université de La Réunion), ORCID [0000-0002-0012-691X](https://orcid.org/0000-0002-0012-691X). The formalization was developed with AI assistance (Claude, Anthropic) under the author's direction, and is checked by the Lean kernel and by the independent checker con-leche.

## Build

Requirements: `elan` (the toolchain in `lean-toolchain`, Lean `v4.38.0-rc2`, is installed automatically) and `git`.

```
lake exe cache get   # downloads prebuilt Mathlib
lake build
```

Mathlib is pinned to commit `eb0f7db5d710fd452ffde101612ead91e2964bd7` in `lakefile.toml`.
The development contains no `sorry`, no `axiom` declaration, and no `native_decide`, `implemented_by` or `extern`.

## Main statements

| Paper | Lean name | File |
|---|---|---|
| Theorem 1 (Choi, every level k) | `XorFG.Choi.thm1_rand_ell` (also `thm1_rand`, `thm1_frac`) | `XorFG/Choi/Main.lean` |
| Theorem 2 (Correia, level two) | `XorFG.Refine.level_two`, `XorFG.Refine.level_two_rand` | `XorFG/Refine.lean` |
| Corollary 3 (Forrelation composed with XOR) | `XorFG.Corollary.forr_lower_bound` | `XorFG/Corollary.lean` |

To check the axioms, compile a file containing

```
import XorFG
#print axioms XorFG.Choi.thm1_rand_ell
#print axioms XorFG.Refine.level_two
#print axioms XorFG.Corollary.forr_lower_bound
```

Each reports only `propext`, `Classical.choice` and `Quot.sound`.

## Definitions a reader must check

The final statements depend on the following definitions beyond Mathlib.

| Object | Lean name | File |
|---|---|---|
| deterministic protocol tree | `XorFG.Protocol.Proto` | `XorFG/Protocol.lean` |
| cost (depth) and output | `XorFG.Protocol.Proto.depth`, `XorFG.Protocol.Proto.eval` | `XorFG/Protocol.lean` |
| randomized protocol and its cost | `XorFG.Protocol.RProto`, `.Cost`, `.eval` | `XorFG/Protocol.lean` |
| diagonal Walsh coefficient of the XOR fiber | `XorFG.Protocol.hhat`, tied to the Walsh coefficient of the fiber by `XorFG.Protocol.hhat_eq_coef` | `XorFG/Protocol.lean` |
| level-k weight | `XorFG.Protocol.L1k` | `XorFG/Protocol.lean` |
| constant of Theorem 1 | `XorFG.Choi.Cchoi` (= 2^10) | `XorFG/Choi/Defs.lean` |
| Forrelation function | `XorFG.CorHyp.forr` | `XorFG/CorHyp.lean` |
| promise problem | `XorFG.Restrict.SolvesForr` | `XorFG/Restrict.lean` |
| helpers unfolded by the statements | `sgn`, `chi` (`XorFG/Hypercube.lean`); `E` (`XorFG/Prob.lean`); `Omega`, `unif2`, `out`, `xp` (`XorFG/Protocol.lean`); `Lam` (`XorFG/Choi/Defs.lean`); `had` (`XorFG/CorHyp.lean`); `nn`, `bridge`, `zpt`, `PrOut` (`XorFG/Restrict.lean`) | |

`bridge` fixes which input bits form the two Forrelation arguments, and `zpt` reads the XOR of the inputs through it.

## Layout

- Shared: `Prob` (finite probability spaces, conditional expectation on label maps), `Hypercube` (Walsh analysis, Bonami), `Protocol`.
- Correia's level-two theorem: `Dyadic`, `Potential`, `Contraction`, `Hyp`, `BDG`, `Interval`, `Discharged`, `Cleanup`, `Assembly`, `OneSided`, `Refine`.
- Forrelation corollary: `CorHyp`, `Restrict`, `Gauss`, `Corollary`.
- Choi's theorem: `Choi/Defs`, `Choi/Entropy`, `Choi/Cumulant`, `Choi/Lemma5`, `Choi/Split`, `Choi/Moment`, `Choi/Lemma4*`, `Choi/Main1`–`Choi/Main6`, `Choi/Main`.

Some files state intermediate results as hypotheses (named `Prop`s) of an earlier stage. Every such hypothesis is discharged before the final theorems above, which carry none.

## Independent kernel checks

The final theorems and all their dependencies can be replayed by the standalone kernel checker shipped with the toolchain:

```
lake env leanexport XorFG -- XorFG.Choi.thm1_rand_ell XorFG.Choi.thm1_rand XorFG.Choi.thm1_frac \
  XorFG.Refine.level_two XorFG.Refine.level_two_rand XorFG.Corollary.forr_lower_bound > export.ndjson
leanchecker --from-export export.ndjson
```

On our machine the export has about 8.8 million lines (470 MB), contains exactly the axioms `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker` (and `leanchecker-paranoid`) report "Lean default kernel accepts the solution" in under a minute.

The same export is accepted by the external checkers bundled with the toolchain, in their verified mode:

```
con-leche --verified export.ndjson   # accepted 58962 declarations (--verified)
con-ron   --verified export.ndjson   # accepted 58962 declarations (--verified)
```

All three checkers reject an export in which the proof term of `XorFG.Corollary.forr_lower_bound` is replaced by another one.

The GitHub Actions workflow in `.github/workflows/ci.yml` rebuilds the project and reruns all three checkers on every push.

## License

Apache License 2.0, the same as Mathlib. See `LICENSE`.
