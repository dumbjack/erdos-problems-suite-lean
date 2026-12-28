# Erdős Problems Suite (8 Theorems) in Lean 4

## Overview & Original Problems
This repository provides a unified, modular Lean 4 / Mathlib formalization of **eight research-level solved theorems** from [`FormalConjectures/ErdosProblems/`](https://github.com/google-deepmind/formal-conjectures/tree/da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b/FormalConjectures/ErdosProblems):

1. **Erdős #265 (`Erdos265.erdos_265.variants.super_exponential`)**: Existence of a super-exponentially growing strictly increasing sequence with rational reciprocal sums $\sum 1/a_n$ and $\sum 1/(a_n - 1)$ (Kovač–Tao 2024).
2. **Erdős #542 (`Erdos542.erdos_542.variants.log_power`)**: Schinzel–Szekeres (1959) upper bound $n / (\log n)^c$ (explicit $c = 1/20$) on integers uncovered by an LCM-free subset $A \subseteq \{2, \dots, n\}$.
3. **Erdős #552 (`Erdos552.erdos_552.variants.parsons_prime_power_sq_succ`)**: Parsons (1975) exact Ramsey number $R(C_4, K_{1, q^2+1}) = q^2 + q + 2$ for $q = 1$ or prime power $q$.
4. **Erdős #596 (`Erdos596.erdos_596.variants.K4_K3_finite_ramsey`)**: Folkman (1970) / Nešetřil–Rödl finite Ramsey property for $(K_4, K_3)$.
5. **Erdős #827 (`Erdos827.erdos_827.variants.n_four_le`)**: Martínez–Roldán-Pensado (2015) Theorem 1.2 upper bound $n_4 \le 9$ on distinct circumradii.
6. **Erdős #832 (`Erdos832.erdos_832`)**: Alon (1985) disproof of the Turán-type edge-count lower bound for $r$-uniform hypergraphs of chromatic number $k$.
7. **Erdős #1014 (`Erdos1014.erdos_1014.variants.upper_bound`)**: Classical Ramsey ratio bound $R(k, l+1) \le (1 + O(l^{-c/k^2})) R(k, l)$ (explicit $c = 1/4$).
8. **Erdős #1192 (`Erdos1192.erdos_1192.variants.renyi`)**: Erdős–Rényi sets with $\sum_{n \le x} f_r(n)^2 \ll x$ and $|A \cap [1, x]| \gg x^{1/r}$ for all $r \ge 2$.

## Formalized Statements & Scope
All eight target theorems and their definitions are adapted verbatim from `google-deepmind/formal-conjectures`.

- **Scope**: Complete proofs of all eight theorems (**0 `sorry` in `Solution.lean` and all `ErdosSuite/*.lean` proof modules**; `Challenge.lean` intentionally retains the `sorry` placeholders for comparator statement verification).
- **Conditionality**: Unconditional, using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Modular Architecture
`Solution.lean` re-exports `ErdosSuite.Common` (shared `SimpleGraph.graphRamsey`) and eight independent proof modules (`ErdosSuite/Erdos{265,542,552,596,827,832,1014,1192}.lean`), each between 499 and 2,743 lines. This repository consolidates eight individual `dumbjack` formalizations for unified verification and Palomar registration.

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.

## License
Apache-2.0 (see `LICENSE`).
