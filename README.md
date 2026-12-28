# Ben Green's Open Problems Suite (8 Theorems) in Lean 4

## Overview & Original Problems
This repository provides a unified, modular Lean 4 / Mathlib formalization of **eight research-level solved theorems** from Ben Green's *100 Open Problems* (`FormalConjectures/GreensOpenProblems/`):

1. **Green #15 (`Green15.green_15_ap4`)**: Existence of a Lipschitz integer-valued function $f : \mathbb{N} \to \mathbb{Z}$ whose graph is 4-AP-free (explicit 13-Lipschitz construction).
2. **Green #35 (`Green35.variants.c_2_lower`)**: Green (2001) autoconvolution lower bound $c(2) \ge \sqrt{4/7}$ via a 14-term orthogonal half-integer cosine dual certificate.
3. **Green #40 (`Green40.green_40.upper_bound_f_two`)**: Upper bound $f(2) \le 1.4238$ (proved via $f(2) \le 1$ using Kohlmeyer–Kruer 2026 binary quadratic doubling & parity-check covering codes).
4. **Green #40 (`Green40.green_40.variants.arbitrary_subsets_sanity_f_tilde_two`)**: Exact covering density $\tilde{f}(2) = 1$ for arbitrary subsets of $\mathbb{F}_2^n$ (Struik 1994).
5. **Green #51 (`Green51.green_51.upper_ap`)**: Ruzsa (1991) Theorem 1 upper bound $\exp(c (\log N)^{2/3 + \varepsilon})$ on arithmetic progressions in $A + A$.
6. **Green #76 (`Green76.green_76.variants.subset_log_log`)**: Aronov–Ezra–Sharir (2010) Theorem 2.2 $O(\log\log n)$ axis-parallel rectangle $\varepsilon$-nets.
7. **Green #82 (`Green82.green_82_upper_bound`)**: Juškevičius–Sahasrabudhe (2020/2021) $O((n \log n)^{2/3})$ upper bound on zeros of cosine polynomials.
8. **Green #89 (`Green89.green_89.variants.majority_lower_bound`)**: Iyer–Whitmeyer (2023) Lemma 4.11 codimension-1 stability lower bound $c / \varepsilon$ for the majority function on $\mathbb{F}_2^n$.

## Formalized Statements & Scope
All eight target theorems and their definitions are adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b/FormalConjectures/GreensOpenProblems).

- **Scope**: Complete proofs of all eight theorems (**0 `sorry` in `Solution.lean` and all `GreenSuite/*.lean` proof modules**; `Challenge.lean` intentionally retains the `sorry` placeholders for comparator statement verification).
- **Conditionality**: Unconditional, using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Modular Architecture
`Solution.lean` re-exports `GreenSuite.Common` and seven independent proof modules (`GreenSuite/Green{15,35,40,51,76,82,89}.lean`), each well under Palomar's 10,000-line per-file cap. This repository consolidates eight individual `dumbjack` formalizations (`green-15-ap4-lean`, `green-35-c2-lower-lean`, `green-40-upper-bound-f-two-lean`, `green-40-arbitrary-subsets-f-tilde-two-lean`, `green-51-upper-ap-lean`, `green-76-subset-log-log-lean`, `green-82-upper-bound-lean`, `green-89-majority-lower-bound-lean`) for unified verification and Palomar registration.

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
