# Erdős Problems Suite (8 Theorems) in Lean 4

## Overview & Exact Formalized Statements
This repository provides a unified, modular Lean 4 / Mathlib formalization of **eight solved Erdős problems**, with target statements and definitions adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b/FormalConjectures/ErdosProblems) (commit `da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b`).

| # | Lean Declaration | Exact Formalized Scope & Quantifiers | Explicit Constant / Witness in Lean | Mathematical Proof Source |
|---|---|---|---|---|
| 1 | `Erdos265.erdos_265.variants.super_exponential` | $\exists a : \mathbb{N} \to \mathbb{N}$ strictly increasing with $a_0 \ge 1$, rational $\sum 1/a_n$ and $\sum_{a_n \neq 1} 1/(a_n - 1)$, and $a_n^{1/n} \to \infty$ | Constructive sequence `aSeq` (`ErdosSuite/Erdos265.lean:605`) | Kovač–Tao (2024, arXiv:2406.17593); problem in Erdős–Graham (1980) |
| 2 | `Erdos542.erdos_542.variants.log_power` | $\exists c > 0,\ \exists^\infty n$ (`∃ᶠ n in atTop`, **infinitely many $n$**), $\exists A \subseteq \{1,\dots,n\}$ LCM-free with $1 \notin A$ and $|\mathrm{uncovered}(n, A)| \le n / (\log n)^c$ | $c = 1/20$ (`ErdosSuite/Erdos542.lean:1397`); internal proof establishes `∀ᶠ n` and specializes to `∃ᶠ n` via `Filter.Eventually.frequently` (line 1398) | Schinzel–Szekeres (1959, *Acta Sci. Math. (Szeged)* 20, 221–229) |
| 3 | `Erdos552.erdos_552.variants.parsons_prime_power_sq_succ` | $\forall q \in \mathbb{N}$ with **$q = 1$ or `IsPrimePow q`**, exact Ramsey number $R(C_4, K_{1, q^2+1}) = q^2 + q + 2$ | Exact formula (`ErdosSuite/Erdos552.lean:2723`), including complete $q = 5$ upper bound (`upper_bound_q5_false`, line 2715) | T. D. Parsons (1975, *Trans. AMS* 209, 33–44, DOI:10.1090/S0002-9947-1975-0396317-X, Theorem 1) |
| 4 | `Erdos596.erdos_596.variants.K4_K3_finite_ramsey` | `HasFiniteRamseyProperty K₄ K₃`: $\forall n \ge 1$, there exists a $K_4$-free graph $H$ such that every $n$-edge-coloring of $H$ contains a monochromatic $K_3$ | Partite amalgamation (`ErdosSuite/Erdos596.lean:535`) | Nešetřil–Rödl (1976, *JCTB* 20(3), 243–249, DOI:10.1016/0095-8956(76)90015-0); 2-color case by Folkman (1970, DOI:10.1137/0118004) |
| 5 | `Erdos827.erdos_827.variants.n_four_le` | $n_4 \le 9$: every 9-point set in $\mathbb{R}^2$ in general position (no 3 collinear, no 4 concyclic) contains a 4-point subset whose 4 triangles have distinct circumradii | Upper bound $9$ (`ErdosSuite/Erdos827.lean:496`) | Martínez–Roldán-Pensado (2015, *Acta Math. Hungar.* 145, 136–141, arXiv:1402.6276, Theorem 1.2) |
| 6 | `Erdos832.erdos_832` | Disproof ($\neg \forall r \ge 3,\ \forall^\infty k, \dots$) of the Turán-type edge-count lower bound for $r$-uniform $k$-chromatic hypergraphs | Counterexample at $r = 4$ for all $k \ge 4$ (`giraudH`, `ErdosSuite/Erdos832.lean:539–571`); $r = 3$ remains open | Original disproof by Alon (1985, *Graphs Combin.* 1(1), 387–389, DOI:10.1007/BF02582966); formalized here via an elementary 4-uniform bipartition-and-matrix construction |
| 7 | `Erdos1014.erdos_1014.variants.upper_bound` | $\exists c > 0,\ \forall k \ge 3,\ \exists C \in \mathbb{R},\ \forall^\infty l$ (`∀ᶠ l in atTop`), $R(k, l+1) \le (1 + C \cdot l^{-c/k^2}) R(k, l)$ | $c = 1/4$ (`ErdosSuite/Erdos1014.lean:1279`) | OpenAI (2025/2026, *On the ratio of $R(k, l)$ and $R(k, l+1)$*); problem in Erdős (1971) |
| 8 | `Erdos1192.erdos_1192.variants.renyi` | $\forall r \ge 2,\ \exists A \subseteq \mathbb{N}$ with $\sum_{n \le x} f_r(A, n)^2 = O(x)$ and $x^{1/r} = O(|A \cap [0, x)|)$ as $x \to \infty$ | Deterministic block-energy construction (`ErdosSuite/Erdos1192.lean:1313`) | Original probabilistic proof by Erdős–Rényi (1960, *Acta Arith.* 6(1), 83–110, DOI:10.4064/AA-6-1-83-110); formalized deterministically here |

## Scope, Axioms & Comparator Convention
- **Zero-`sorry` scope**: `Solution.lean` and all proof modules under `ErdosSuite/` contain **0 `sorry`** and depend only on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). `Challenge.lean` intentionally retains `sorry` placeholders for Palomar comparator statement verification.
- **Unconditional**: All eight proofs are unconditional.

## Modular Architecture & Consolidated Provenance
`Solution.lean` re-exports `ErdosSuite.Common` (shared `SimpleGraph.graphRamsey`) and eight proof modules (`ErdosSuite/Erdos{265,542,552,596,827,832,1014,1192}.lean`). This suite consolidates eight standalone repositories authored and maintained by Hong Haomiao (`@dumbjack`, all Apache-2.0). Proof code was reused directly from the standalone repositories and refactored only to share `ErdosSuite/Common.lean` and module namespaces; no separate new proof logic was added.

| Module | Original Standalone Repository (Pinned Commit SHA) | Known Third-Party / Related Formalizations |
|---|---|---|
| `ErdosSuite/Erdos265.lean` | [`dumbjack/erdos-265-super-exponential-lean`](https://github.com/dumbjack/erdos-265-super-exponential-lean/tree/d4c9ccfe7b08a60b82f3bf6da4318523d48c90ac) | `PALOMAR-2026-12-21-000012` proves the stronger `kovac_tao` variant |
| `ErdosSuite/Erdos542.lean` | [`dumbjack/erdos-542-log-power-lean`](https://github.com/dumbjack/erdos-542-log-power-lean/tree/9726b30f458d4e5d03602f471a97825e26e16dec) | — |
| `ErdosSuite/Erdos552.lean` | [`dumbjack/erdos-552-parsons-prime-power-sq-succ-lean`](https://github.com/dumbjack/erdos-552-parsons-prime-power-sq-succ-lean/tree/528c6304db9c6a0d369ebfd058b77da700635f75) | `PALOMAR-2026-12-21-000119` (independent third-party formalization) |
| `ErdosSuite/Erdos596.lean` | [`dumbjack/erdos-596-k4-k3-finite-ramsey-lean`](https://github.com/dumbjack/erdos-596-k4-k3-finite-ramsey-lean/tree/bdee5941f3fb242dda4f9920d34d4fa529d14678) | — |
| `ErdosSuite/Erdos827.lean` | [`dumbjack/erdos-827-n-four-le-lean`](https://github.com/dumbjack/erdos-827-n-four-le-lean/tree/4b4278b3d2a5d2eed63a372fff2ae4643ad87b1c) | — |
| `ErdosSuite/Erdos832.lean` | [`dumbjack/erdos-832-lean`](https://github.com/dumbjack/erdos-832-lean/tree/4cd4a1bb12ace291bca7ccfa78a495cc48651730) | — |
| `ErdosSuite/Erdos1014.lean` | [`dumbjack/erdos-1014-upper-bound-lean`](https://github.com/dumbjack/erdos-1014-upper-bound-lean/tree/41c1f8b6614e8d5647a4fec492cbd62913f153ff) | [`plby/lean-proofs/.../Erdos1014.lean`](https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos1014.lean) proves the main limit, not `upper_bound` |
| `ErdosSuite/Erdos1192.lean` | [`dumbjack/erdos-1192-renyi-lean`](https://github.com/dumbjack/erdos-1192-renyi-lean/tree/80982c610f8dd0a1cd2ccfa2095866478fa492ae) | — |

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.

## License
Apache-2.0 (see `LICENSE`). Copyright and Apache-2.0 licensing from `google-deepmind/formal-conjectures` and the eight original `dumbjack` repositories are preserved.
