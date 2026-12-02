-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Hierarchies.Defs.PolytopeFamilies
public import Hierarchies.Proofs.HierarchyProps
public import Hierarchies.Proofs.Krawtchouk
public import Hierarchies.Proofs.LasserreBarrier
public import Hierarchies.Proofs.HadamardAndBarrier
public import Hierarchies.Proofs.Bisubmodular
public import Hierarchies.Proofs.MatroidParity
public import Hierarchies.Proofs.ProductRank
public import Hierarchies.Proofs.MultiTier

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Paper Statements

Formal statements of every theorem, lemma, and in-text claim in
*Exact Lasserre Barriers and Seven-Hierarchy Separations for Binary Polytopes*.
-/

open scoped BigOperators

namespace Hierarchies.Paper

/-! ## Section 2.1: Hierarchy Conventions and Basic Inclusions -/

/-- Under Laurent's indexing, level `0` of both Lasserre and Sherali--Adams equals `P`. -/
theorem thm_las_zero {n : ℕ} (P : Relaxation01 n) :
    lasSet P 0 = P.polytope ∧ saSet P 0 = P.polytope :=
  Hierarchies.Proofs.thm_las_zero_proved P

/-- Laurent's inclusion: `Las_t(P) ⊆ N_+^{(t)}(P) ∩ SA_t(P)` for every `t ≥ 0`. -/
theorem thm_las_subset_lsplus_and_sa {n : ℕ} (P : Relaxation01 n) (t : ℕ) :
    lasSet P t ⊆ iterClosure lsPlusClosure t P.polytope ∩ saSet P t :=
  Hierarchies.Proofs.thm_las_subset_lsplus_and_sa_proved P t

/-- Elementary hierarchy inclusions and integer-hull containment for all seven hierarchies. -/
theorem thm_hierarchy_inclusions {n : ℕ} (P : Relaxation01 n) (t : ℕ) :
    splitClosure P.polytope ⊆ cgClosure P.polytope ∧
    lsPlusClosure P.polytope ⊆ lsClosure P.polytope ∧
    lsClosure P.polytope ⊆ bccClosure P.polytope ∧
    saSet P t ⊆ iterClosure lsClosure t P.polytope ∧
    P.intHull ⊆ iterClosure cgClosure t P.polytope ∧
    P.intHull ⊆ iterClosure splitClosure t P.polytope ∧
    P.intHull ⊆ iterClosure bccClosure t P.polytope ∧
    P.intHull ⊆ iterClosure lsClosure t P.polytope ∧
    P.intHull ⊆ iterClosure lsPlusClosure t P.polytope ∧
    P.intHull ⊆ saSet P t ∧
    P.intHull ⊆ lasSet P t :=
  Hierarchies.Proofs.thm_hierarchy_inclusions_proved P t

/-- Global rank monotonicity inequalities among the seven hierarchies. -/
theorem thm_rank_monotonicity {n : ℕ} (P : Relaxation01 n) :
    splitRank P ≤ cgRank P ∧
    lsRank P ≤ bccRank P ∧
    saRank P ≤ lsRank P ∧
    lasRank P ≤ saRank P ∧
    lsPlusRank P ≤ lsRank P ∧
    lasRank P ≤ lsPlusRank P :=
  Hierarchies.Proofs.thm_rank_monotonicity_proved P

/-- Whenever `P_I = ∅`, the non-empty cone lift `Q(P)` has integer hull `{(0, 0)}`. -/
theorem thm_cone_lift_int_hull {n : ℕ} (P : Relaxation01 n) (hP : P.intHull = ∅) :
    P.coneLift.intHull = {(0 : Fin (n + 1) → ℝ)} :=
  Hierarchies.Proofs.thm_cone_lift_int_hull_proved P hP

/-! ## Section 2.1: Lemma 2.1 (Symmetric Krawtchouk Spectrum and `W₀(c)` Protection) -/

/-- Lemma 2.1(a), spectrum: for `n ≥ 2` and `1 ≤ r ≤ n - 1`, `K_s^{(n)}(w)` agrees with the
generating function `[z^s]((1 - z)^w (1 + z)^{n - w})` on integers `0 ≤ w ≤ n`, satisfies the
three-term recurrence for every real `w`, `K_{r+1}^{(n)}(w)` has `r + 1` distinct simple real
roots `0 < w₀ < ⋯ < w_r < n`, `λ = n - 2w` is an eigenvalue of `K_{n, r}` if and only if
`K_{r+1}^{(n)}(w) = 0`, and `κ_{n, r+1} ∈ (0, n)`. -/
theorem lem_kraw_compress_a_roots (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    (∀ s ≤ n, ∀ w ≤ n,
      (krawtchoukPoly n s).eval (w : ℝ) =
        (((1 - Polynomial.X : Polynomial ℝ) ^ w) * ((1 + Polynomial.X) ^ (n - w))).coeff s) ∧
    (∀ s < n, ∀ w : ℝ,
      ((s + 1 : ℕ) : ℝ) * (krawtchoukPoly n (s + 1)).eval w +
        (if s = 0 then 0 else ((n - s + 1 : ℕ) : ℝ) * (krawtchoukPoly n (s - 1)).eval w) =
      ((n : ℝ) - 2 * w) * (krawtchoukPoly n s).eval w) ∧
    (∃ w : Fin (r + 1) → ℝ,
      StrictMono w ∧
      (∀ i, 0 < w i ∧ w i < (n : ℝ)) ∧
      (∀ x : ℝ, (krawtchoukPoly n (r + 1)).eval x = 0 ↔ ∃ i, x = w i) ∧
      (∀ i, (krawtchoukPoly n (r + 1)).derivative.eval (w i) ≠ 0)) ∧
    (∀ w : ℝ, (∃ v : Fin (r + 1) → ℝ, v ≠ 0 ∧
        (krawTridiag n r).mulVec v = ((n : ℝ) - 2 * w) • v) ↔
      (krawtchoukPoly n (r + 1)).eval w = 0) ∧
    (0 < kappa n (r + 1) ∧ kappa n (r + 1) < (n : ℝ)) :=
  Hierarchies.Proofs.lem_kraw_compress_a_roots_proved n r hn hr1 hrn

/-- Lemma 2.1(a), operator norm: `‖A_1(Q_n^{≤ r})‖_op = λ_max(K_{n, r}) = κ_{n, r+1}`. -/
theorem lem_kraw_compress_a_opnorm (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    matOpNorm (weightedCubeAdj n r (fun _ => 1)) = matMaxEig (krawTridiag n r) ∧
    matMaxEig (krawTridiag n r) = kappa n (r + 1) :=
  Hierarchies.Proofs.lem_kraw_compress_a_opnorm_proved n r hn hr1 hrn

/-- Lemma 2.1(a), universal closed-form sandwich for `κ_{n, r+1}`. -/
theorem lem_kraw_compress_a_sandwich (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ) ≤ kappa n (r + 1) ∧
    kappa n (r + 1) < (n : ℝ) ∧
    (2 * r ≤ n + 1 → kappa n (r + 1) < 2 * Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ)) :=
  Hierarchies.Proofs.lem_kraw_compress_a_sandwich_proved n r hn hr1 hrn

/-- Lemma 2.1(a), exact closed-form values for `r = 1, 2, 3` (`κ_{n,2}, κ_{n,3}, κ_{n,4}`). -/
theorem lem_kraw_compress_a_small_r (n : ℕ) :
    (2 ≤ n → kappa n 2 = Real.sqrt (n : ℝ)) ∧
    (3 ≤ n → kappa n 3 = Real.sqrt (3 * (n : ℝ) - 2)) ∧
    (4 ≤ n → kappa n 4 =
      Real.sqrt (3 * (n : ℝ) - 4 + Real.sqrt (6 * (n : ℝ) ^ 2 - 18 * (n : ℝ) + 16))) :=
  Hierarchies.Proofs.lem_kraw_compress_a_small_r_proved n

/-- Lemma 2.1(b): unified `W₀(c)` six-hierarchy protection for both `P` and its cone lift `Q(P)`. -/
theorem lem_kraw_compress_b {n c : ℕ} (P : Relaxation01 n)
    (hn : 2 ≤ n) (hc1 : 1 ≤ c) (hcn : c ≤ n - 1)
    (hI : P.intHull = ∅) (hW : W0 n c ⊆ P.polytope) :
    ((c + 1 : ℕ) : ℕ∞) ≤ lsPlusRank P ∧
    ((c + 1 : ℕ) : ℕ∞) ≤ saRank P ∧
    ((c + 1 : ℕ) : ℕ∞) ≤ lsRank P ∧
    ((c + 1 : ℕ) : ℕ∞) ≤ bccRank P ∧
    ((c + 1 : ℕ) : ℕ∞) ≤ splitRank P ∧
    ((c + 1 : ℕ) : ℕ∞) ≤ cgRank P ∧
    ((c + 1 : ℕ) : ℕ∞) ≤ lsPlusRank P.coneLift ∧
    ((c + 1 : ℕ) : ℕ∞) ≤ saRank P.coneLift ∧
    ((c + 1 : ℕ) : ℕ∞) ≤ lsRank P.coneLift ∧
    ((c + 1 : ℕ) : ℕ∞) ≤ bccRank P.coneLift ∧
    ((c + 1 : ℕ) : ℕ∞) ≤ splitRank P.coneLift ∧
    ((c + 1 : ℕ) : ℕ∞) ≤ cgRank P.coneLift :=
  Hierarchies.Proofs.lem_kraw_compress_b_proved P hn hc1 hcn hI hW

/-! ## Section 2.2: Dual-BCH, Sylvester--Hadamard, and Theorem 2.2 -/

/-- Section 2.2: Extended binary dual-BCH distribution `D_BCH^+(n, r)` has antipodally symmetric
support of size `≤ 2(n + 1)^r` and is exact `(2r + 1)`-wise independent. -/
theorem lem_bch_indep (m r : ℕ) (hm : 3 ≤ m) (hr1 : 1 ≤ r) (hr : 2 * r ≤ (2 ^ m - 1) - 1) :
    have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm)
    (pKraw m r hm0).nonBoxFacetCount ≤ 2 * ((2 ^ m - 1) + 1) ^ r ∧
    (∀ v : BCHParam m r, ∃ v' : BCHParam m r,
      bchSignVec m r hm0 v' = fun i => -bchSignVec m r hm0 v i) ∧
    (∀ S : Finset (Fin (2 ^ m - 1)), S.Nonempty → S.card ≤ 2 * r + 1 →
      letI : Fintype (BCHParam m r) := Fintype.ofFinite _
      ∑ v : BCHParam m r, ∏ i ∈ S, bchSignVec m r hm0 v i = 0) :=
  Hierarchies.Proofs.lem_bch_indep_proved m r hm hr1 hr

/-- Section 2.2: Sylvester--Hadamard row matrix bounds, pairwise distinctness and geometric
facet irredundancy of all `2N` non-box inequalities of `P_H(n)`, and orthogonality
`∑ a_k a_kᵀ = N I_n`. -/
theorem lem_sylvester_hadamard (n : ℕ) (hn : 2 ≤ n) :
    n ≤ sylvesterSize n ∧
    sylvesterSize n ≤ 2 * n - 2 ∧
    (pHadamard n).nonBoxFacetCount = 2 * sylvesterSize n ∧
    (pHadamard n).nonBoxFacetCount ≤ 4 * n - 4 ∧
    (pHadamard n).ineqs.Nodup ∧
    (∀ g ∈ (pHadamard n).ineqs,
      (∃ x ∈ (pHadamard n).polytope,
        (∀ i : Fin n, 0 < x i ∧ x i < 1) ∧
        g.eval x = 0 ∧
        (∀ g' ∈ (pHadamard n).ineqs, g' ≠ g → 0 < g'.eval x)) ∧
      (∃ x' : Fin n → ℝ,
        (∀ i : Fin n, 0 < x' i ∧ x' i < 1) ∧
        g.eval x' < 0 ∧
        (∀ g' ∈ (pHadamard n).ineqs, g' ≠ g → 0 < g'.eval x'))) ∧
    (∀ i j : Fin n,
      ∑ k : Fin (sylvesterSize n), hadamardRow n k i * hadamardRow n k j =
        if i = j then (sylvesterSize n : ℝ) else 0) :=
  Hierarchies.Proofs.lem_sylvester_hadamard_proved n hn

/-- Section 2.2: `P_sym(n, r)` coincides with the cropped hypercube `Q_{n, (n - c_opt(n, r)) / 2}`. -/
theorem lem_psym_cropped_cube (n r : ℕ) :
    (pSym n r).polytope =
      (croppedCube n (((n : ℝ) - (cOpt n r : ℝ)) / 2)).polytope :=
  Hierarchies.Proofs.lem_psym_cropped_cube_proved n r

/-- Theorem 2.2(a): Exact universal `W₀(c)` Lasserre barrier across all 0--1 polytopes,
including explicit attainment by `P_sym(n, r)` for every `n ≥ 2`, `1 ≤ r ≤ n - 1`. -/
theorem thm_kraw_barrier_a (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    (∀ (P : Relaxation01 n) (c : ℕ),
      kappa n (r + 1) ≤ (c : ℝ) → W0 n c ⊆ P.polytope →
      halfVec n ∈ lasSet P r ∧
      (P.intHull = ∅ → ((r + 1 : ℕ) : ℕ∞) ≤ lasRank P)) ∧
    ((pSym n r).intHull = ∅ ∧
      W0 n (cOpt n r) ⊆ (pSym n r).polytope ∧
      lasSet (pSym n r) r = ∅ ∧
      lasRank (pSym n r) ≤ (r : ℕ∞)) ∧
    1 ≤ cOpt n r ∧
    cStar n r = Nat.ceil (kappa n (r + 1)) - 1 ∧
    Nat.ceil (Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ)) - 1 ≤ cStar n r ∧
    cStar n r ≤ n - 1 ∧
    (2 * r ≤ n + 1 →
      cStar n r ≤ Nat.ceil (2 * Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ)) - 1) :=
  Hierarchies.Proofs.thm_kraw_barrier_a_proved n r hn hr1 hrn

/-- Theorem 2.2(b): Constructive polynomial-facet attainment via dual-BCH `P_Kraw(n, r)` and
`Q_Kraw(n, r)` for `n = 2^m - 1`, `m ≥ 3`, `1 ≤ r ≤ (n - 1) / 2`. -/
theorem thm_kraw_barrier_b (m r : ℕ) (hm : 3 ≤ m) (hr1 : 1 ≤ r) (hr : 2 * r ≤ (2 ^ m - 1) - 1) :
    have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm)
    let n := 2 ^ m - 1
    let P := pKraw m r hm0
    let Q := qKraw m r hm0
    P.nonBoxFacetCount ≤ 2 * (n + 1) ^ r ∧
    P.intHull = ∅ ∧
    Q.intHull = {(0 : Fin (n + 1) → ℝ)} ∧
    W0 n (cStar n r) ⊆ P.polytope ∧
    lasRank P ≤ (r : ℕ∞) ∧
    lasRank Q ≤ (r : ℕ∞) ∧
    ((cStar n r + 1 : ℕ) : ℕ∞) ≤ lsPlusRank P ∧
    ((cStar n r + 1 : ℕ) : ℕ∞) ≤ splitRank P ∧
    ((cStar n r + 1 : ℕ) : ℕ∞) ≤ cgRank P ∧
    ((cStar n r + 1 : ℕ) : ℕ∞) ≤ saRank P ∧
    ((cStar n r + 1 : ℕ) : ℕ∞) ≤ lsRank P ∧
    ((cStar n r + 1 : ℕ) : ℕ∞) ≤ bccRank P ∧
    ((cStar n r + 1 : ℕ) : ℕ∞) ≤ lsPlusRank Q ∧
    ((cStar n r + 1 : ℕ) : ℕ∞) ≤ splitRank Q ∧
    ((cStar n r + 1 : ℕ) : ℕ∞) ≤ cgRank Q ∧
    ((cStar n r + 1 : ℕ) : ℕ∞) ≤ saRank Q ∧
    ((cStar n r + 1 : ℕ) : ℕ∞) ≤ lsRank Q ∧
    ((cStar n r + 1 : ℕ) : ℕ∞) ≤ bccRank Q ∧
    cStar n r + 1 = Nat.ceil (kappa n (r + 1)) ∧
    Nat.ceil (Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ)) ≤ cStar n r + 1 :=
  Hierarchies.Proofs.thm_kraw_barrier_b_proved m r hm hr1 hr

/-- Theorem 2.2(c): Level-1 attainment on `< 4n` facets (`± 2` integer coefficients) via
Sylvester--Hadamard `P_H(n)` and `Q_H(n)` for every `n ≥ 2`, including explicit containment of
the optimal protected layer `W₀(c^*(n, 1))`. -/
theorem thm_kraw_barrier_c (n : ℕ) (hn : 2 ≤ n) :
    let P := pHadamard n
    let Q := qHadamard n
    let lb : ℕ∞ := (Nat.ceil (Real.sqrt (n : ℝ)) : ℕ∞)
    P.nonBoxFacetCount ≤ 4 * n - 4 ∧
    Q.nonBoxFacetCount < 5 * n ∧
    (∀ g ∈ P.ineqs, ∀ i : Fin n, g.a i = 2 ∨ g.a i = -2) ∧
    cStar n 1 = Nat.ceil (Real.sqrt (n : ℝ)) - 1 ∧
    W0 n (cStar n 1) ⊆ P.polytope ∧
    P.intHull = ∅ ∧
    Q.intHull = {(0 : Fin (n + 1) → ℝ)} ∧
    lasRank P = 1 ∧
    lasRank Q = 1 ∧
    lb ≤ lsPlusRank P ∧ lb ≤ saRank P ∧ lb ≤ lsRank P ∧
    lb ≤ bccRank P ∧ lb ≤ splitRank P ∧ lb ≤ cgRank P ∧
    lb ≤ lsPlusRank Q ∧ lb ≤ saRank Q ∧ lb ≤ lsRank Q ∧
    lb ≤ bccRank Q ∧ lb ≤ splitRank Q ∧ lb ≤ cgRank Q :=
  Hierarchies.Proofs.thm_kraw_barrier_c_proved n hn

/-! ## Section 3.1: Bisubmodular Intersection and Linear Matroid Parity (Theorem 3.1) -/

/-- Section 3.1: Opposite-parity delta-matroid polytope `PAR_{2k}^{(opp)}`: H-description equals
the convex hull of opposite-parity binary vertices, is the integral bisubmodular polyhedron of
`parOppBisubmod k`, and for `k ≥ 2` every listed inequality is irredundant (facet-defining). -/
theorem lem_par_opp_facets (k : ℕ) (hk : 1 ≤ k) :
    (parOpp k).polytope = convexHull ℝ (parOppVerts k) ∧
    IsBisubmodular (parOppBisubmod k) ∧
    (parOpp k).polytope = bisubmodularPolyhedron (parOppBisubmod k) ∧
    (2 ≤ k →
      (parOpp k).ineqs.Nodup ∧
      ∀ g ∈ (parOpp k).ineqs,
        ∃ x' : Fin (2 * k) → ℝ,
          (∀ i : Fin (2 * k), 0 < x' i ∧ x' i < 1) ∧
          g.eval x' < 0 ∧
          (∀ g' ∈ (parOpp k).ineqs, g' ≠ g → 0 < g'.eval x')) :=
  Hierarchies.Proofs.Bisubmodular.lem_par_opp_facets k hk

/-- Section 3.1: Exact matroid rank `r_{M_d}(X) = |J₁| + |J₂| + min(|J₂|, d)` over both
`ℚ^{3d+1}` and `𝔽_p^{3d+1}` (for any prime `p > 2d + 1`), equality of `P_MP(M_d, P_d)` and
`S_{2d+1, d}` (including all Sherali--Adams and Lasserre levels), integer hull
`{z ∈ [0, 1]^{2d+1} : ∑ z_j ≤ d}`, and equivalence of reaching the integer hull with deriving
`∑ z_j ≤ d`. -/
theorem lem_matroid_parity_rank_and_lp (d : ℕ) (hd : 1 ≤ d) :
    (∀ X : Finset (Fin (2 * d + 1) × Bool),
      let J1 := Finset.univ.filter fun j : Fin (2 * d + 1) =>
        ((j, false) ∈ X ∧ (j, true) ∉ X) ∨ ((j, false) ∉ X ∧ (j, true) ∈ X)
      let J2 := Finset.univ.filter fun j : Fin (2 * d + 1) =>
        (j, false) ∈ X ∧ (j, true) ∈ X
      matroidParityRank d X = J1.card + J2.card + min J2.card d ∧
      (∀ (p : ℕ) [Fact p.Prime], 2 * d + 1 < p →
        matroidParityRankOver (ZMod p) d X = J1.card + J2.card + min J2.card d)) ∧
    (pMatroidParity d).polytope = (sSymPolytope d).polytope ∧
    (∀ t : ℕ, saSet (pMatroidParity d) t = saSet (sSymPolytope d) t) ∧
    (∀ t : ℕ, lasSet (pMatroidParity d) t = lasSet (sSymPolytope d) t) ∧
    (pMatroidParity d).intHull =
      {z : Fin (2 * d + 1) → ℝ | z ∈ unitCube (2 * d + 1) ∧ ∑ j, z j ≤ (d : ℝ)} ∧
    (∀ S : Set (Fin (2 * d + 1) → ℝ),
      (pMatroidParity d).intHull ⊆ S → S ⊆ (pMatroidParity d).polytope →
      (S = (pMatroidParity d).intHull ↔ ∀ z ∈ S, ∑ j, z j ≤ (d : ℝ))) :=
  Hierarchies.Proofs.MatroidParity.lem_matroid_parity_rank_and_lp d hd

/-- Theorem 3.1(a): Simultaneous seven-hierarchy linear rank on two-way bisubmodular
intersection `R_k` for every `k ≥ 1`, including explicit verification that `R_k` is the
intersection of two integral bisubmodular polyhedra. -/
theorem thm_seven_cliffs_a (k : ℕ) (hk : 1 ≤ k) :
    let R := bisubmodularRk k
    IsBisubmodular (unifBaseBisubmod k) ∧
    bisubmodularPolyhedron (unifBaseBisubmod k) =
      {x : Fin (2 * k) → ℝ | x ∈ unitCube (2 * k) ∧ ∑ i, x i = (k : ℝ)} ∧
    bisubmodularPolyhedron (unifBaseBisubmod k) =
      convexHull ℝ {x : Fin (2 * k) → ℝ | x ∈ binaryCube (2 * k) ∧ ∑ i, x i = (k : ℝ)} ∧
    R.polytope =
      bisubmodularPolyhedron (parOppBisubmod k) ∩ bisubmodularPolyhedron (unifBaseBisubmod k) ∧
    R.intHull = ∅ ∧
    cgRank R = (k : ℕ∞) ∧
    splitRank R = (k : ℕ∞) ∧
    (k : ℕ∞) ≤ bccRank R ∧
    (k : ℕ∞) ≤ lsRank R ∧
    (k : ℕ∞) ≤ lsPlusRank R ∧
    (k : ℕ∞) ≤ saRank R ∧
    ((max 1 ((4 * k) / 5) : ℕ) : ℕ∞) ≤ lasRank R ∧
    lasRank R ≤ (k : ℕ∞) :=
  Hierarchies.Proofs.Bisubmodular.thm_seven_cliffs_a k hk

/-- Theorem 3.1(b): Simultaneous seven-hierarchy linear rank on Lovász's linear matroid
parity relaxation `P_MP(M_d, P_d)` for every `d ≥ 1`. -/
theorem thm_seven_cliffs_b (d : ℕ) (hd : 1 ≤ d) :
    let P := pMatroidParity d
    cgRank P = ((d + 1 : ℕ) : ℕ∞) ∧
    splitRank P = ((d + 1 : ℕ) : ℕ∞) ∧
    ((d + 1 : ℕ) : ℕ∞) ≤ bccRank P ∧
    ((d + 1 : ℕ) : ℕ∞) ≤ lsRank P ∧
    ((d + 1 : ℕ) : ℕ∞) ≤ lsPlusRank P ∧
    ((d + 1 : ℕ) : ℕ∞) ≤ saRank P ∧
    (((d * d) / (4 * (2 * d + 1)) + 1 : ℕ) : ℕ∞) ≤ lasRank P ∧
    lasRank P ≤ ((2 * d : ℕ) : ℕ∞) :=
  Hierarchies.Proofs.MatroidParity.thm_seven_cliffs_b d hd

/-! ## Section 3.2: Multi-Tier Separations Across Five Rank Tiers (Theorem 3.2) -/

/-- Section 3.2: Product rank identity `rank_H(P₁ × P₂) = max(rank_H(P₁), rank_H(P₂))`
across all seven hierarchies whenever both integer hulls are non-empty. -/
theorem lem_product_rank {n₁ n₂ : ℕ} (P₁ : Relaxation01 n₁) (P₂ : Relaxation01 n₂)
    (h₁ : P₁.intHull.Nonempty) (h₂ : P₂.intHull.Nonempty) :
    cgRank (P₁.prod P₂) = max (cgRank P₁) (cgRank P₂) ∧
    splitRank (P₁.prod P₂) = max (splitRank P₁) (splitRank P₂) ∧
    bccRank (P₁.prod P₂) = max (bccRank P₁) (bccRank P₂) ∧
    lsRank (P₁.prod P₂) = max (lsRank P₁) (lsRank P₂) ∧
    lsPlusRank (P₁.prod P₂) = max (lsPlusRank P₁) (lsPlusRank P₂) ∧
    saRank (P₁.prod P₂) = max (saRank P₁) (saRank P₂) ∧
    lasRank (P₁.prod P₂) = max (lasRank P₁) (lasRank P₂) :=
  Hierarchies.Proofs.ProductRank.lem_product_rank P₁ P₂ h₁ h₂

/-- Section 3.2 proof step: Face-projection property for Lovász--Schrijver `N_+`:
`N_+^{(t)}(P) ∩ {x_k = 1} ⊆ N_+^{(t)}(P ∩ {x_k = 1})`. -/
theorem step_lsplus_face_projection {n : ℕ} (P : Set (Fin n → ℝ)) (k : Fin n) (t : ℕ) :
    iterClosure lsPlusClosure t P ∩ {x | x k = 1} ⊆
      iterClosure lsPlusClosure t (P ∩ {x | x k = 1}) :=
  Hierarchies.Proofs.MultiTier.step_lsplus_face_projection P k t

/-- Theorem 3.2(a): Exact three-tier separation on the `q`-uniform independence polytope
`P_{n, q}` (`q ≥ 2`, `n ≥ 2q - 1`), including `LS_+-rank = q - 1`, `Split/CG = Θ_q(log n)`
(with uniform-in-`q` upper bound `(q - 1) ⌈log₂((n - 1)/(q - 1))⌉` and exact `⌈log₂(n - 1)⌉` at
`q = 2`), and `BCC/LS/SA-rank ≥ n - q`. -/
theorem thm_multi_tier_a (n q : ℕ) (hq : 2 ≤ q) (hn : 2 * q - 1 ≤ n) :
    let P := pUnifIndep n q
    P.intHull = {x : Fin n → ℝ | x ∈ unitCube n ∧ ∑ i, x i ≤ ((q - 1 : ℕ) : ℝ)} ∧
    lasRank P ≤ lsPlusRank P ∧
    lsPlusRank P = ((q - 1 : ℕ) : ℕ∞) ∧
    (Nat.ceil (Real.logb 2 ((n : ℝ) / (q : ℝ))) : ℕ∞) ≤ splitRank P ∧
    splitRank P ≤ cgRank P ∧
    cgRank P ≤ (((q - 1) * Nat.ceil (Real.logb 2 (((n - 1 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ))) : ℕ) : ℕ∞) ∧
    (q = 2 → cgRank P = (Nat.ceil (Real.logb 2 ((n - 1 : ℕ) : ℝ)) : ℕ∞)) ∧
    ((n - q : ℕ) : ℕ∞) ≤ saRank P ∧
    ((n - q : ℕ) : ℕ∞) ≤ lsRank P ∧
    ((n - q : ℕ) : ℕ∞) ≤ bccRank P :=
  Hierarchies.Proofs.MultiTier.thm_multi_tier_a n q hq hn

/-- Theorem 3.2(b): Two-inequality cardinality-disjunction switch `Q^{card}_{n, 1}` (`n ≥ 2`),
separating `CG-rank = Θ(log n)` from rank `1` in all other six hierarchies. -/
theorem thm_multi_tier_b (n : ℕ) (hn : 2 ≤ n) :
    let Q := qCardSwitch n
    Q.nonBoxFacetCount = 2 ∧
    Q.intHull = {x : Fin (n + 1) → ℝ |
      x ∈ unitCube (n + 1) ∧ ∑ i : Fin n, x i.succ ≤ 1} ∧
    splitRank Q = 1 ∧
    bccRank Q = 1 ∧
    lsRank Q = 1 ∧
    lsPlusRank Q = 1 ∧
    saRank Q = 1 ∧
    lasRank Q = 1 ∧
    (Nat.ceil (Real.logb 2 (n : ℝ)) : ℕ∞) ≤ cgRank Q ∧
    cgRank Q ≤ ((Nat.ceil (Real.logb 2 ((n - 1 : ℕ) : ℝ)) + 2 : ℕ) : ℕ∞) :=
  Hierarchies.Proofs.MultiTier.thm_multi_tier_b n hn

/-- Theorem 3.2(c): Simultaneous strict three-regime separation on
`K_n = Q_H(⌈√n⌉) × FRAC(K_n)` for every `n ≥ 16`. -/
theorem thm_multi_tier_c (n : ℕ) (hn : 16 ≤ n) :
    let K := threeRegimeProd n
    let m := Nat.ceil (Real.sqrt (n : ℝ))
    let qrt : ℕ∞ := (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 4)) : ℕ∞)
    let up : ℕ∞ := ((m + 1 : ℕ) : ℕ∞)
    K.intHull.Nonempty ∧
    K.nonBoxFacetCount ≤ 5 * m + n.choose 2 ∧
    lasRank K = 1 ∧
    qrt ≤ lsPlusRank K ∧ lsPlusRank K ≤ up ∧
    qrt ≤ splitRank K ∧ splitRank K ≤ up ∧
    qrt ≤ cgRank K ∧
    ((n - 2 : ℕ) : ℕ∞) ≤ bccRank K ∧
    ((n - 2 : ℕ) : ℕ∞) ≤ lsRank K ∧
    ((n - 2 : ℕ) : ℕ∞) ≤ saRank K := by
  have hm4 : 4 ≤ Nat.ceil (Real.sqrt (n : ℝ)) := by
    have h4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (4 : ℝ) = Real.sqrt 16 := by norm_num
      rw [this]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have h4m : (4 : ℝ) ≤ (Nat.ceil (Real.sqrt (n : ℝ)) : ℝ) := h4.trans (Nat.le_ceil _)
    exact_mod_cast h4m
  obtain ⟨_, hQ_fac, _, _, _, _, hQ_int, _, hQ_las, _, _, _, _, _, _, hQ_lsp, _, _, _, hQ_sc, hQ_cg⟩ :=
    thm_kraw_barrier_c (Nat.ceil (Real.sqrt (n : ℝ))) (by omega)
  exact Hierarchies.Proofs.MultiTier.thm_multi_tier_c_of_qHadamard n hn
    ⟨hQ_fac, hQ_int, hQ_las, hQ_lsp, hQ_sc, hQ_cg⟩

end Hierarchies.Paper
