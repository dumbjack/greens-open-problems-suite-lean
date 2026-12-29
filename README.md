# Ben Green's Open Problems Suite (8 Theorems) in Lean 4

## Overview & Exact Formalized Statements
This repository provides a unified, modular Lean 4 / Mathlib formalization of **eight solved theorems** from Ben Green's *100 Open Problems*, with target statements and definitions adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b/FormalConjectures/GreensOpenProblems) (commit `da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b`).

| # | Lean Declaration | Exact Formalized Scope & Quantifiers | Explicit Constant / Witness in Lean | Mathematical Proof Source |
|---|---|---|---|---|
| 1 | `Green15.green_15_ap4` | $\exists K \in \mathbb{R}_{\ge 0},\ \exists f : \mathbb{N} \to \mathbb{Z}$, `LipschitzWith K f` and the graph $\{(n, f(n)) : n \in \mathbb{N}\} \subset \mathbb{Z}^2$ is 4-AP-free | $K = 13$ (`GreenSuite/Green15.lean:296`, `F_lipschitz`) | Cassaigne–Currie–Schaeffer–Shallit (2014, arXiv:1106.5204); original existence by Brown–Jungić–Poelstra (2014, arXiv:1304.1829) |
| 2 | `Green35.variants.c_2_lower` | $\sqrt{4/7} \le c(2)$ for the $L^2$ autoconvolution constant $c(2)$ over unit-interval probability densities | Exact $\sqrt{4/7}$ (`GreenSuite/Green35.lean:654`) | Ben Green (2001, *Acta Arith.* 100(4), 365–390, DOI:10.4064/aa100-4-6) |
| 3 | `Green40.green_40.upper_bound_f_two` | Upper bound $f(2) \le 1.4238$ for linear radius-2 covering density in $\mathbb{F}_2^n$ (liminf as $n \to \infty$) | Proved via stronger $f(2) \le 1$ (`UpperBoundFTwo.f_two_le_one`, `GreenSuite/Green40.lean:1057`) | Kohlmeyer–Kruer (2026); classical target constant from Cohen–Honkala–Litsyn–Lobstein (1997) |
| 4 | `Green40.green_40.variants.arbitrary_subsets_sanity_f_tilde_two` | Exact equality $\tilde{f}(2) = 1$ for arbitrary-subset radius-2 covering density in $\mathbb{F}_2^n$ | Exact $1$ (`GreenSuite/Green40.lean:1149`) via $1 \le \tilde{f}(2) \le f(2) \le 1$ | Original proof by Struik (1994); deduced here via Kohlmeyer–Kruer (2026) |
| 5 | `Green51.green_51.upper_ap` | $\forall \alpha \in (0, 1/2),\ \forall \varepsilon > 0,\ \exists c > 0,\ \forall^\infty N$ (`∀ᶠ N in atTop`), $\mathrm{guaranteedMaxAPLength}(N, \alpha) \le \exp(c (\log N)^{2/3 + \varepsilon})$ | $c = 1$ (`GreenSuite/Green51.lean:3592`) | Imre Z. Ruzsa (1991, *Acta Arith.* 60(2), 191–202, DOI:10.4064/aa-60-2-191-202) |
| 6 | `Green76.green_76.variants.subset_log_log` | $\exists C \in \mathbb{R},\ \forall A \subset \mathbb{R}^2$ finite with $|A| \ge 3,\ \exists A' \subseteq A$ with $|A'| \le \lfloor |A|/2 \rfloor$ hitting every axis-parallel rectangle containing $\ge \lceil C \log\log |A| \rceil$ points of $A$ | $C = 1000$ (`GreenSuite/Green76.lean:993`) | Aronov–Ezra–Sharir (2010, *SIAM J. Comput.* 39(7), 3248–3282, DOI:10.1137/090762968, Theorem 2.2) |
| 7 | `Green82.green_82_upper_bound` | $\exists C > 0,\ \forall n \ge 1,\ \exists A \subset \mathbb{Z}$ with $|A| = n$ whose cosine polynomial has at most $\lfloor C (n \log n)^{2/3} \rfloor$ zeros in $[0, 1)$ | Existential $C > 0$ (`GreenSuite/Green82.lean:2872`) | Juškevičius–Sahasrabudhe (2021, *Bull. Lond. Math. Soc.* 53(3), 877–892, arXiv:2005.01695) |
| 8 | `Green89.green_89.variants.majority_lower_bound` | $\exists c > 0,\ \forall \delta > 0,\ \exists \varepsilon \in (0, \delta),\ \exists n$ odd, every $\varepsilon$-codimension-1-stable linear subspace $V \le \mathbb{F}_2^n$ of strict majority has $\mathrm{codim}(V) \ge c / \varepsilon$ | $c = 1/192$ (`GreenSuite/Green89.lean:762`) | Iyer–Whitmeyer (2023, ICALP 2023, LIPIcs 261, 83:1–83:20, DOI:10.4230/LIPIcs.ICALP.2023.83, Lemma 4.11) |

## Scope, Axioms & Comparator Convention
- **Zero-`sorry` scope**: `Solution.lean` and all proof modules under `GreenSuite/` contain **0 `sorry`** and depend only on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). `Challenge.lean` intentionally retains `sorry` placeholders for Palomar comparator statement verification.
- **Unconditional**: All eight proofs are unconditional (no unproven mathematical hypotheses beyond those stated in each theorem signature).

## Modular Architecture & Consolidated Provenance
`Solution.lean` re-exports `GreenSuite.Common` and seven proof modules (`GreenSuite/Green{15,35,40,51,76,82,89}.lean`). This suite consolidates eight standalone repositories authored and maintained by Hong Haomiao (`@dumbjack`, all Apache-2.0). Proof code was reused directly from the standalone repositories and refactored only to share common definitions (`GreenSuite/Common.lean`) and module namespaces; no separate new proof logic was added beyond merging the two Green #40 targets into `GreenSuite/Green40.lean`.

| Module | Original Standalone Repository (Pinned Commit SHA) | Reuse & Refactoring Notes |
|---|---|---|
| `GreenSuite/Green15.lean` | [`dumbjack/green-15-ap4-lean`](https://github.com/dumbjack/green-15-ap4-lean/tree/02878919ad13d47b62a468a1aeec2a74fea5302f) | Direct reuse; shared AP definitions factored into `GreenSuite/Common.lean` |
| `GreenSuite/Green35.lean` | [`dumbjack/green-35-c2-lower-lean`](https://github.com/dumbjack/green-35-c2-lower-lean/tree/1bf500eb4c762f1ac4525974c37455a1931cec53) | Direct reuse |
| `GreenSuite/Green40.lean` | [`dumbjack/green-40-upper-bound-f-two-lean`](https://github.com/dumbjack/green-40-upper-bound-f-two-lean/tree/29c296e5dd4f6e48dda2b131ae76e303aee2cef9) & [`dumbjack/green-40-arbitrary-subsets-f-tilde-two-lean`](https://github.com/dumbjack/green-40-arbitrary-subsets-f-tilde-two-lean/tree/d28c3dc6f6d317dfb5521b80dbde9f6947396e49) | Direct reuse; merged into one module sharing `UpperBoundFTwo.f_two_le_one` |
| `GreenSuite/Green51.lean` | [`dumbjack/green-51-upper-ap-lean`](https://github.com/dumbjack/green-51-upper-ap-lean/tree/15d3ab16ef3c7348f955f0ec783aacd73c82beb4) | Direct reuse; shared AP definitions factored into `GreenSuite/Common.lean` |
| `GreenSuite/Green76.lean` | [`dumbjack/green-76-subset-log-log-lean`](https://github.com/dumbjack/green-76-subset-log-log-lean/tree/0d771a2c9b5700ec5568be1c58fc532da5401633) (related: [`green-76-combined-lean`](https://github.com/dumbjack/green-76-combined-lean/tree/7eab2e2396f3e0384491da71a32e6692a1bd231a)) | Direct reuse |
| `GreenSuite/Green82.lean` | [`dumbjack/green-82-upper-bound-lean`](https://github.com/dumbjack/green-82-upper-bound-lean/tree/22dbc7e2a321d1e69e416ff76e899b24c8a371a1) | Direct reuse |
| `GreenSuite/Green89.lean` | [`dumbjack/green-89-majority-lower-bound-lean`](https://github.com/dumbjack/green-89-majority-lower-bound-lean/tree/613d80302372fc75248c4816d38d48acc962ff56) | Direct reuse; shared `𝔽₂` definition factored into `GreenSuite/Common.lean` |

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
