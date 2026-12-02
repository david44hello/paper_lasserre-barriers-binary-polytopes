# Reading Guide

This guide maps the 25 formalized declarations of *Exact Lasserre Barriers and Seven-Hierarchy Separations for Binary Polytopes* in [Statements.lean](Hierarchies/Paper/Statements.lean) to their proof modules under `Hierarchies/Proofs/`. All 25 declarations are proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms, zero external hypotheses, and zero computer-checked gaps.

## Main results and supporting declarations

| Paper claim | Declaration in `Hierarchies.Paper` | Proof file | Assumptions |
|---|---|---|---|
| Section 2.1: level-0 Lasserre and Sherali–Adams identities | `thm_las_zero` | [HierarchyProps.lean](Hierarchies/Proofs/HierarchyProps.lean) | Standard axioms alone. |
| Section 2.1: Laurent inclusion `Las_t(P) ⊆ N_+^{(t)}(P) ∩ SA_t(P)` | `thm_las_subset_lsplus_and_sa` | [HierarchyProps.lean](Hierarchies/Proofs/HierarchyProps.lean) | Standard axioms alone. |
| Section 2.1: elementary inclusions and integer-hull containment for all seven hierarchies | `thm_hierarchy_inclusions` | [HierarchyProps.lean](Hierarchies/Proofs/HierarchyProps.lean) | Standard axioms alone. |
| Section 2.1: global rank monotonicity among all seven hierarchies | `thm_rank_monotonicity` | [HierarchyProps.lean](Hierarchies/Proofs/HierarchyProps.lean) | Standard axioms alone. |
| Section 2.1: cone-lift integer hull `Q(P)_I = {(0, 0)}` when `P_I = ∅` | `thm_cone_lift_int_hull` | [HierarchyProps.lean](Hierarchies/Proofs/HierarchyProps.lean) | Standard axioms alone. |
| Lemma 2.1(a): Krawtchouk generating function, real recurrence, simple roots, `K_{n,r}` eigenvalues, and `κ_{n,r+1} ∈ (0, n)` | `lem_kraw_compress_a_roots` | [Krawtchouk.lean](Hierarchies/Proofs/Krawtchouk.lean) | Standard axioms alone. |
| Lemma 2.1(a): operator norm `‖A_1(Q_n^{≤ r})‖_op = λ_max(K_{n,r}) = κ_{n,r+1}` | `lem_kraw_compress_a_opnorm` | [Krawtchouk.lean](Hierarchies/Proofs/Krawtchouk.lean) | Standard axioms alone. |
| Lemma 2.1(a): universal closed-form sandwich for `κ_{n,r+1}` | `lem_kraw_compress_a_sandwich` | [Krawtchouk.lean](Hierarchies/Proofs/Krawtchouk.lean) | Standard axioms alone. |
| Lemma 2.1(a): exact closed-form values `κ_{n,2}, κ_{n,3}, κ_{n,4}` | `lem_kraw_compress_a_small_r` | [Krawtchouk.lean](Hierarchies/Proofs/Krawtchouk.lean) | Standard axioms alone. |
| Lemma 2.1(b): unified `W₀(c)` six-hierarchy protection for `P` and `Q(P)` | `lem_kraw_compress_b` | [HierarchyProps.lean](Hierarchies/Proofs/HierarchyProps.lean) | Standard axioms alone. |
| Section 2.2: extended dual-BCH support bound, antipodal symmetry, and `(2r+1)`-wise independence | `lem_bch_indep` | [LasserreBarrier.lean](Hierarchies/Proofs/LasserreBarrier.lean) | Standard axioms alone. |
| Section 2.2: Sylvester–Hadamard row bounds, `2N` distinct irredundant facets of `P_H(n)`, and orthogonality | `lem_sylvester_hadamard` | [HadamardAndBarrier.lean](Hierarchies/Proofs/HadamardAndBarrier.lean) | Standard axioms alone. |
| Section 2.2: `P_sym(n, r)` equality with cropped hypercube `Q_{n, (n - c_opt)/2}` | `lem_psym_cropped_cube` | [LasserreBarrier.lean](Hierarchies/Proofs/LasserreBarrier.lean) | Standard axioms alone. |
| Theorem 2.2(a): exact universal `W₀(c)` Lasserre barrier and `P_sym(n, r)` attainment | `thm_kraw_barrier_a` | [HadamardAndBarrier.lean](Hierarchies/Proofs/HadamardAndBarrier.lean) | Standard axioms alone. |
| Theorem 2.2(b): constructive polynomial-facet attainment via dual-BCH `P_Kraw` and `Q_Kraw` | `thm_kraw_barrier_b` | [HadamardAndBarrier.lean](Hierarchies/Proofs/HadamardAndBarrier.lean) | Standard axioms alone. |
| Theorem 2.2(c): level-1 attainment via Sylvester–Hadamard `P_H(n)` (`≤ 4n - 4` non-box facets) and `Q_H(n)` (`< 5n` non-box inequalities) | `thm_kraw_barrier_c` | [HadamardAndBarrier.lean](Hierarchies/Proofs/HadamardAndBarrier.lean) | Standard axioms alone. |
| Section 3.1: opposite-parity delta-matroid polytope `PAR_{2k}^{(opp)}`, bisubmodular polyhedron identity, and `k ≥ 2` facet irredundancy | `lem_par_opp_facets` | [Bisubmodular.lean](Hierarchies/Proofs/Bisubmodular.lean) | Standard axioms alone. |
| Section 3.1: linear matroid `M_d` rank over `ℚ` and `𝔽_p` (`p > 2d+1`), LP/SA/Lasserre equality with `S_{2d+1, d}`, and integer-hull equivalence | `lem_matroid_parity_rank_and_lp` | [MatroidParity.lean](Hierarchies/Proofs/MatroidParity.lean) | Standard axioms alone. |
| Theorem 3.1(a): simultaneous seven-hierarchy linear rank on two-way bisubmodular intersection `R_k` | `thm_seven_cliffs_a` | [Bisubmodular.lean](Hierarchies/Proofs/Bisubmodular.lean) | Standard axioms alone. |
| Theorem 3.1(b): simultaneous seven-hierarchy linear rank on Lovász's linear matroid parity relaxation `P_MP(M_d, P_d)` | `thm_seven_cliffs_b` | [MatroidParity.lean](Hierarchies/Proofs/MatroidParity.lean) | Standard axioms alone. |
| Section 3.2: product rank identity `rank_H(P₁ × P₂) = max(rank_H(P₁), rank_H(P₂))` across all seven hierarchies | `lem_product_rank` | [ProductRank.lean](Hierarchies/Proofs/ProductRank.lean) | Standard axioms alone. |
| Section 3.2: `N_+` face-projection lemma `N_+^{(t)}(P) ∩ {x_k = 1} ⊆ N_+^{(t)}(P ∩ {x_k = 1})` | `step_lsplus_face_projection` | [MultiTier.lean](Hierarchies/Proofs/MultiTier.lean) | Standard axioms alone. |
| Theorem 3.2(a): exact three-tier separation on `P_{n, q}` (including exact `q = 2` CG rank `⌈log₂(n - 1)⌉`) | `thm_multi_tier_a` | [MultiTier.lean](Hierarchies/Proofs/MultiTier.lean) | Standard axioms alone. |
| Theorem 3.2(b): two-inequality cardinality-disjunction switch `Q^{card}_{n, 1}` | `thm_multi_tier_b` | [MultiTier.lean](Hierarchies/Proofs/MultiTier.lean) | Standard axioms alone. |
| Theorem 3.2(c): simultaneous strict three-regime separation on `K_n = Q_H(⌈√n⌉) × FRAC(K_n)` (`n ≥ 16`) | `thm_multi_tier_c` | [MultiTier.lean](Hierarchies/Proofs/MultiTier.lean) | Standard axioms alone. |

## Definitions (trust surface)

All mathematical definitions referenced by [Statements.lean](Hierarchies/Paper/Statements.lean) live in four files under `Hierarchies/Defs/`:

- [Polytope.lean](Hierarchies/Defs/Polytope.lean): `unitCube`, `binaryCube`, `AffineIneq`, `Relaxation01`, `polytope`, `intPoints`, `intHull`, `halfVec`, `W0`, `coneLift`, `prod`.
- [Operators.lean](Hierarchies/Defs/Operators.lean): `cgClosure`, `splitClosure`, `bccClosure`, `lsClosure`, `lsPlusClosure`, `iterClosure`, `saSet`, `lasSet`, and all seven `ℕ∞`-valued ranks (`cgRank`, `splitRank`, `bccRank`, `lsRank`, `lsPlusRank`, `saRank`, `lasRank`).
- [Krawtchouk.lean](Hierarchies/Defs/Krawtchouk.lean): `choosePoly`, `krawtchoukPoly`, `krawTridiag`, `weightedCubeAdj`, `matOpNorm`, `matMaxEig`, `kappa`, `cStar`, `cOpt`.
- [PolytopeFamilies.lean](Hierarchies/Defs/PolytopeFamilies.lean): `croppedCube`, `pSym`, `BCHParam`, `bchSignVec`, `pKraw`, `qKraw`, `sylvesterSize`, `hadamardRow`, `pHadamard`, `qHadamard`, `parOppVerts`, `parOpp`, `bisubmodularRk`, `IsBisubmodular`, `bisubmodularPolyhedron`, `parOppBisubmod`, `unifBaseBisubmod`, `matroidParityRankOver`, `matroidParityRank`, `pMatroidParity`, `sSymPolytope`, `pUnifIndep`, `qCardSwitch`, `fracClique`, `threeRegimeProd`.

## Proof-method differences from the printed proofs

Detailed proof-method and scope notes are recorded in [AUDIT_NOTES.md](AUDIT_NOTES.md) and [PROOF_STEPS.tsv](PROOF_STEPS.tsv). Summary:

- **Lemma 2.1(a), real-argument recurrence ([Krawtchouk.lean](Hierarchies/Proofs/Krawtchouk.lean)):** proved for all `w ∈ ℝ` by degree-`≤ n` polynomial interpolation on the `n + 1` integer grid points `w ∈ {0, ..., n}` (`krawtchouk_recurrence`), rather than formal power-series logarithmic differentiation at noninteger `w`. The lower sandwich bound (`lem_kraw_compress_a_sandwich`) tests the last two coordinates directly in the Rayleigh quotient of `K_{n,r}`, and the small-`r` formulas (`lem_kraw_compress_a_small_r`) derive the monic polynomials in `n - 2w` directly from the Krawtchouk recurrence.
- **Theorem 2.2(a), weighted adjacency bound ([LasserreBarrier.lean](Hierarchies/Proofs/LasserreBarrier.lean)):** proved directly by entrywise comparison `|s_j| ≤ 1` and taking entrywise absolute values `|v|` against the all-ones adjacency operator norm (`weightedCubeAdj_sign_quad_le`), rather than diagonal sign conjugation and block decomposition.
- **Theorem 3.2(a), `N_+` face projection and exact `q = 2` CG rank ([MultiTier.lean](Hierarchies/Proofs/MultiTier.lean)):** normalizes positive-mass columns of the PSD lift matrix `Z` (falling back to the face point when a column has zero mass) and proves the matching `q = 2` CG lower bound `⌈log₂(n - 1)⌉` directly via the nested convex hulls `D(s) = conv({0, e_1, ..., e_n} ∪ [0, 1/s]^n)` satisfying `D(2s - 1) ⊆ CG(D(s))`.

## How the release was checked

1. **Build, source policy, and axiom audit (`./scripts/check.sh` plus independent axiom probe):** compiled from empty across all 15 modules of `Hierarchies` (9,062 Lake jobs) with Lean 4 `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and imported dependency Mathlib pinned to `v4.35.0`. The source scan in `./scripts/check.sh` scans local Lean source files under `lean/` (excluding `.lake/` and outside the 25 intentional open proofs in `comparator/Hierarchies/Paper/Challenge.lean`; it makes no scan claim about Mathlib's upstream sources) and verifies zero `sorry`, `admit`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `csimp`, `debug.skipKernelTC`, and zero `axiom` declarations under `lean/`. Both `scripts/audit.py` (generating `AUDIT.md` and `CLAIMS.json`) and a separate independent `#print axioms` probe confirmed that all 25 declarations in `Hierarchies.Paper` depend strictly on `[propext, Classical.choice, Quot.sound]`.
2. **Independent kernel replay (`./scripts/kernel_replay.sh`):** re-checked all 15 compiled `.olean` modules with `leanchecker` and re-checked the complete 48,326-record declaration export (SHA-256 `a755029cdc2c6554f0416a1654027b0f565e89e3d722917a6f19b00e79f0ac0b`) across six independent Lean 4 kernels: `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (48,323 declarations), `nanoda` (50,288 declarations), `con-leche --verified` (48,326 declarations), and `con-ron --verified` (48,326 declarations).
3. **Statement and proof comparison (`lake comparator`):** compared [Challenge.lean](../comparator/Hierarchies/Paper/Challenge.lean) (which imports strictly `Hierarchies.Defs.PolytopeFamilies` and leaves all 25 proofs open) against the full solution under `lean/` in three modes, all returning `Your solution is okay!`:
   - standard mode (`comparator.json`);
   - `--paranoid` mode (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and `Lean default`);
   - external `nanoda 0.4.32` (SHA-256 `9b5b5be43b3f7d205ffaf4205a7cf1d537ab7cfd3c8414bf4114638bb0a5cb31`, configured via `external_kernels` as documented in [comparator/README.md](../comparator/README.md)).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
