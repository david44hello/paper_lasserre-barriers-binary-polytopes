<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-03-000086](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000086&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 3, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_lasserre-barriers-binary-polytopes/
<!-- LIVE-LINKS-END -->

# Exact Lasserre Barriers and Seven-Hierarchy Separations for Binary Polytopes: formalization in Lean 4

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_lasserre-barriers-binary-polytopes).

All 25 formalized declarations in `Hierarchies.Paper` are proved unconditionally in Lean 4 from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms and zero external hypotheses:

- **Section 2.1 (`thm_las_zero`, `thm_las_subset_lsplus_and_sa`, `thm_hierarchy_inclusions`, `thm_rank_monotonicity`, `thm_cone_lift_int_hull`):** Laurent's level-0 identities and inclusions across all seven cutting-plane and lift-and-project hierarchies (CG, Split, BCC, LS, LS_+, SA, Lasserre), global rank monotonicity inequalities, and exact integer-hull characterization `Q(P)_I = {(0, 0)}` for non-empty cone lifts of integer-empty relaxations.
- **Lemma 2.1 (`lem_kraw_compress_a_roots`, `lem_kraw_compress_a_opnorm`, `lem_kraw_compress_a_sandwich`, `lem_kraw_compress_a_small_r`, `lem_kraw_compress_b`):** symmetric Krawtchouk generating-function identity on integers, real-argument three-term recurrence, distinct simple roots of `K_{r+1}^{(n)}` in `(0, n)`, eigenvalue characterization of the compressed tridiagonal matrix `K_{n,r}`, exact operator norm `‖A_1(Q_n^{≤ r})‖_op = λ_max(K_{n,r}) = κ_{n,r+1}`, universal closed-form sandwich, exact closed-form values for `r = 1, 2, 3`, and unified `W₀(c)` six-hierarchy protection (`≥ c + 1`) for both `P` and `Q(P)`.
- **Section 2.2 and Theorem 2.2(a)–(c) (`lem_bch_indep`, `lem_sylvester_hadamard`, `lem_psym_cropped_cube`, `thm_kraw_barrier_a`, `thm_kraw_barrier_b`, `thm_kraw_barrier_c`):** exact universal `W₀(c)` Lasserre barrier across all 0–1 polytopes with explicit attainment by `P_sym(n, r)` (and equivalence with the cropped hypercube), constructive polynomial-facet attainment via extended dual-BCH distributions `P_Kraw(n, r)` and `Q_Kraw(n, r)` (`n = 2^m - 1`, `m ≥ 3`), and level-1 attainment for every `n ≥ 2` via Sylvester–Hadamard `P_H(n)` (at most `4n - 4` distinct irredundant `±2`-coefficient non-box facets) and its cone lift `Q_H(n)` (fewer than `5n` non-box inequalities).
- **Section 3.1 and Theorem 3.1(a)–(b) (`lem_par_opp_facets`, `lem_matroid_parity_rank_and_lp`, `thm_seven_cliffs_a`, `thm_seven_cliffs_b`):** opposite-parity delta-matroid bisubmodular polyhedron characterization and `k ≥ 2` facet irredundancy, simultaneous linear rank across all seven hierarchies on the two-way bisubmodular intersection `R_k` (`k ≥ 1`), linear matroid parity rank over `ℚ` and `𝔽_p` (`p > 2d + 1`) with LP/SA/Lasserre equivalence to `S_{2d+1, d}`, and simultaneous linear rank across all seven hierarchies on Lovász's linear matroid parity relaxation `P_MP(M_d, P_d)` (`d ≥ 1`).
- **Section 3.2 and Theorem 3.2(a)–(c) (`lem_product_rank`, `step_lsplus_face_projection`, `thm_multi_tier_a`, `thm_multi_tier_b`, `thm_multi_tier_c`):** exact product rank identity `rank_H(P₁ × P₂) = max(rank_H(P₁), rank_H(P₂))` across all seven hierarchies, `N_+` face-projection lemma, exact three-tier separation on `P_{n, q}` (including `LS_+-rank = q - 1`, uniform-in-`q` CG upper bound, exact `q = 2` CG rank `⌈log₂(n - 1)⌉`, and `BCC/LS/SA-rank ≥ n - q`), two-inequality cardinality-disjunction switch `Q^{card}_{n, 1}`, and simultaneous strict three-regime separation on `K_n = Q_H(⌈√n⌉) × FRAC(K_n)` (`n ≥ 16`).

The [reading guide](WHAT_TO_READ.md) lists each declaration, its proof file, any proof-method differences, and how the library was checked.

## How to verify

Install Git, Python 3, ripgrep (`rg`), and [elan](https://github.com/leanprover/elan) (~8 GB RAM is recommended for a full build from empty). From the `lean/` directory, fetch prebuilt Mathlib artifacts once with `lake exe cache get` (if not already present) and run:

```sh
./scripts/check.sh
```

The command builds the project, runs the source-policy scan, and regenerates the axiom audit directly from Lean. Its last line is:

```text
PASS: project builds; source policy passes; all declarations proved from standard axioms alone.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
