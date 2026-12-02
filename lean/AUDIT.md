# Hierarchies claim audit
Generated from Lean output.

PROVED: 25.

Every declaration in `Hierarchies.Paper.Statements` is audited via Lean's `#print axioms` and elaborated-signature inspection after Lake (`--no-build`) confirms that all compiled artifacts of `Hierarchies` are up to date. `PROVED` means the declaration depends strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero open proof holes. `OPEN` and `VIOLATION` fail the check.

| # | Lean name | Paper claim | Status | Cited axioms used |
|---|---|---|---|---|
| 1 | `thm_las_zero` | Under Laurent's indexing, level `0` of both Lasserre and Sherali--Adams equals `P`. | PROVED | — |
| 2 | `thm_las_subset_lsplus_and_sa` | Laurent's inclusion: `Las_t(P) ⊆ N_+^{(t)}(P) ∩ SA_t(P)` for every `t ≥ 0`. | PROVED | — |
| 3 | `thm_hierarchy_inclusions` | Elementary hierarchy inclusions and integer-hull containment for all seven hierarchies. | PROVED | — |
| 4 | `thm_rank_monotonicity` | Global rank monotonicity inequalities among the seven hierarchies. | PROVED | — |
| 5 | `thm_cone_lift_int_hull` | Whenever `P_I = ∅`, the non-empty cone lift `Q(P)` has integer hull `{(0, 0)}`. | PROVED | — |
| 6 | `lem_kraw_compress_a_roots` | Lemma 2.1(a), spectrum: for `n ≥ 2` and `1 ≤ r ≤ n - 1`, `K_s^{(n)}(w)` agrees with the generating function `[z^s]((1 - z)^w (1 + z)^{n - w})` on integers `0 ≤ w ≤ n`, satisfies the three-term recurrence for every real `w`, `K_{r+1}^{(n)}(w)` has `r + 1` distinct simple real roots `0 < w₀ < ⋯ < w_r < n`, `λ = n - 2w` is an eigenvalue of `K_{n, r}` if and only if `K_{r+1}^{(n)}(w) = 0`, and `κ_{n, r+1} ∈ (0, n)`. | PROVED | — |
| 7 | `lem_kraw_compress_a_opnorm` | Lemma 2.1(a), operator norm: `‖A_1(Q_n^{≤ r})‖_op = λ_max(K_{n, r}) = κ_{n, r+1}`. | PROVED | — |
| 8 | `lem_kraw_compress_a_sandwich` | Lemma 2.1(a), universal closed-form sandwich for `κ_{n, r+1}`. | PROVED | — |
| 9 | `lem_kraw_compress_a_small_r` | Lemma 2.1(a), exact closed-form values for `r = 1, 2, 3` (`κ_{n,2}, κ_{n,3}, κ_{n,4}`). | PROVED | — |
| 10 | `lem_kraw_compress_b` | Lemma 2.1(b): unified `W₀(c)` six-hierarchy protection for both `P` and its cone lift `Q(P)`. | PROVED | — |
| 11 | `lem_bch_indep` | Section 2.2: Extended binary dual-BCH distribution `D_BCH^+(n, r)` has antipodally symmetric support of size `≤ 2(n + 1)^r` and is exact `(2r + 1)`-wise independent. | PROVED | — |
| 12 | `lem_sylvester_hadamard` | Section 2.2: Sylvester--Hadamard row matrix bounds, pairwise distinctness and geometric facet irredundancy of all `2N` non-box inequalities of `P_H(n)`, and orthogonality `∑ a_k a_kᵀ = N I_n`. | PROVED | — |
| 13 | `lem_psym_cropped_cube` | Section 2.2: `P_sym(n, r)` coincides with the cropped hypercube `Q_{n, (n - c_opt(n, r)) / 2}`. | PROVED | — |
| 14 | `thm_kraw_barrier_a` | Theorem 2.2(a): Exact universal `W₀(c)` Lasserre barrier across all 0--1 polytopes, including explicit attainment by `P_sym(n, r)` for every `n ≥ 2`, `1 ≤ r ≤ n - 1`. | PROVED | — |
| 15 | `thm_kraw_barrier_b` | Theorem 2.2(b): Constructive polynomial-facet attainment via dual-BCH `P_Kraw(n, r)` and `Q_Kraw(n, r)` for `n = 2^m - 1`, `m ≥ 3`, `1 ≤ r ≤ (n - 1) / 2`. | PROVED | — |
| 16 | `thm_kraw_barrier_c` | Theorem 2.2(c): Level-1 attainment on `< 4n` facets (`± 2` integer coefficients) via Sylvester--Hadamard `P_H(n)` and `Q_H(n)` for every `n ≥ 2`, including explicit containment of the optimal protected layer `W₀(c^*(n, 1))`. | PROVED | — |
| 17 | `lem_par_opp_facets` | Section 3.1: Opposite-parity delta-matroid polytope `PAR_{2k}^{(opp)}`: H-description equals the convex hull of opposite-parity binary vertices, is the integral bisubmodular polyhedron of `parOppBisubmod k`, and for `k ≥ 2` every listed inequality is irredundant (facet-defining). | PROVED | — |
| 18 | `lem_matroid_parity_rank_and_lp` | Section 3.1: Exact matroid rank `r_{M_d}(X) = \|J₁\| + \|J₂\| + min(\|J₂\|, d)` over both `ℚ^{3d+1}` and `𝔽_p^{3d+1}` (for any prime `p > 2d + 1`), equality of `P_MP(M_d, P_d)` and `S_{2d+1, d}` (including all Sherali--Adams and Lasserre levels), integer hull `{z ∈ [0, 1]^{2d+1} : ∑ z_j ≤ d}`, and equivalence of reaching the integer hull with deriving `∑ z_j ≤ d`. | PROVED | — |
| 19 | `thm_seven_cliffs_a` | Theorem 3.1(a): Simultaneous seven-hierarchy linear rank on two-way bisubmodular intersection `R_k` for every `k ≥ 1`, including explicit verification that `R_k` is the intersection of two integral bisubmodular polyhedra. | PROVED | — |
| 20 | `thm_seven_cliffs_b` | Theorem 3.1(b): Simultaneous seven-hierarchy linear rank on Lovász's linear matroid parity relaxation `P_MP(M_d, P_d)` for every `d ≥ 1`. | PROVED | — |
| 21 | `lem_product_rank` | Section 3.2: Product rank identity `rank_H(P₁ × P₂) = max(rank_H(P₁), rank_H(P₂))` across all seven hierarchies whenever both integer hulls are non-empty. | PROVED | — |
| 22 | `step_lsplus_face_projection` | Section 3.2 proof step: Face-projection property for Lovász--Schrijver `N_+`: `N_+^{(t)}(P) ∩ {x_k = 1} ⊆ N_+^{(t)}(P ∩ {x_k = 1})`. | PROVED | — |
| 23 | `thm_multi_tier_a` | Theorem 3.2(a): Exact three-tier separation on the `q`-uniform independence polytope `P_{n, q}` (`q ≥ 2`, `n ≥ 2q - 1`), including `LS_+-rank = q - 1`, `Split/CG = Θ_q(log n)` (with uniform-in-`q` upper bound `(q - 1) ⌈log₂((n - 1)/(q - 1))⌉` and exact `⌈log₂(n - 1)⌉` at `q = 2`), and `BCC/LS/SA-rank ≥ n - q`. | PROVED | — |
| 24 | `thm_multi_tier_b` | Theorem 3.2(b): Two-inequality cardinality-disjunction switch `Q^{card}_{n, 1}` (`n ≥ 2`), separating `CG-rank = Θ(log n)` from rank `1` in all other six hierarchies. | PROVED | — |
| 25 | `thm_multi_tier_c` | Theorem 3.2(c): Simultaneous strict three-regime separation on `K_n = Q_H(⌈√n⌉) × FRAC(K_n)` for every `n ≥ 16`. | PROVED | — |

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
