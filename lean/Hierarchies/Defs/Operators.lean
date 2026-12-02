-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Hierarchies.Defs.Polytope

set_option backward.proofsInPublic true
@[expose] public section

/-!
# The Seven Classical 0--1 Relaxation Hierarchies

Defines the seven classical hierarchies in Laurent's indexing:
- Chvátal--Gomory (`cgClosure`, `cgRank`)
- Split cuts (`splitClosure`, `splitRank`)
- Balas--Ceria--Cornuéjols (`bccClosure`, `bccRank`)
- Lovász--Schrijver (`lsClosure`, `lsRank` and `lsPlusClosure`, `lsPlusRank`)
- Sherali--Adams (`saSet`, `saRank`)
- Lasserre / Sum-of-Squares (`lasSet`, `lasRank`)
-/

open scoped BigOperators

noncomputable section

namespace Hierarchies

/-- One round of the Chvátal--Gomory closure `CG(P)`: intersects `P` with every rounded
integer halfspace `cᵀ x ≤ ⌊b⌋` for `c ∈ ℤ^n` and `b ∈ ℝ` with `cᵀ y ≤ b` for all `y ∈ P`. -/
def cgClosure {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  P ∩ {x | ∀ (c : Fin n → ℤ) (b : ℝ),
    (∀ y ∈ P, (∑ i : Fin n, (c i : ℝ) * y i) ≤ b) →
    (∑ i : Fin n, (c i : ℝ) * x i) ≤ (⌊b⌋ : ℝ)}

/-- The integer split disjunction `D(π, π₀) := {x : πᵀ x ≤ π₀ ∨ πᵀ x ≥ π₀ + 1}`. -/
def splitDisj {n : ℕ} (π : Fin n → ℤ) (π₀ : ℤ) : Set (Fin n → ℝ) :=
  {x | (∑ i : Fin n, (π i : ℝ) * x i) ≤ (π₀ : ℝ) ∨
       ((π₀ : ℝ) + 1) ≤ (∑ i : Fin n, (π i : ℝ) * x i)}

/-- One round of the split closure `SC(P)`: intersects `conv(P ∩ D(π, π₀))` over all
nonzero `π ∈ ℤ^n` and `π₀ ∈ ℤ` (intersected with `P` for degenerate `n = 0`). -/
def splitClosure {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  P ∩ ⋂ (π : Fin n → ℤ) (_ : π ≠ 0) (π₀ : ℤ), convexHull ℝ (P ∩ splitDisj π π₀)

/-- One round of the Balas--Ceria--Cornuéjols closure `BCC(P)`:
intersects `conv((P ∩ {x_i = 0}) ∪ (P ∩ {x_i = 1}))` over all `i ∈ Fin n`. -/
def bccClosure {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  P ∩ ⋂ (i : Fin n), convexHull ℝ ((P ∩ {x | x i = 0}) ∪ (P ∩ {x | x i = 1}))

/-- Predicate that a symmetric matrix `Y` indexed by `Option (Fin n)` (with `none` as index `0`
and `some i` as index `i`) is a Lovász--Schrijver lift matrix for `x` over `P`. -/
def IsLSMatrix {n : ℕ} (P : Set (Fin n → ℝ)) (x : Fin n → ℝ)
    (Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) : Prop :=
  x ∈ unitCube n ∧
  Y.IsSymm ∧
  Y none none = 1 ∧
  (∀ i : Fin n, Y none (some i) = x i ∧ Y (some i) (some i) = x i) ∧
  (∀ i : Fin n, ∃ y ∈ P, ∀ j : Fin n, Y (some j) (some i) = x i * y j) ∧
  (∀ i : Fin n, ∃ z ∈ P, ∀ j : Fin n,
    Y (some j) none - Y (some j) (some i) = (1 - x i) * z j)

/-- One round of the Lovász--Schrijver linear lift-and-project operator `N(P)` (`LS`). -/
def lsClosure {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | x ∈ P ∧ ∃ Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ, IsLSMatrix P x Y}

/-- One round of the Lovász--Schrijver semidefinite operator `N_+(P)` (`LS_+`). -/
def lsPlusClosure {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | x ∈ P ∧ ∃ Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ,
    IsLSMatrix P x Y ∧ Y.PosSemidef}

/-- `t`-fold iteration `H^(t)(P)` of a set operator `H`, with `H^(0)(P) = P`. -/
def iterClosure {n : ℕ} (H : Set (Fin n → ℝ) → Set (Fin n → ℝ)) :
    ℕ → Set (Fin n → ℝ) → Set (Fin n → ℝ)
  | 0, P => P
  | t + 1, P => H (iterClosure H t P)

/-- The Sherali--Adams linearized product expression for inequality `g(x) = d - aᵀ x`
conditioned on `x_i = 1` (`i ∈ I`) and `x_j = 0` (`j ∈ J`). -/
def saExpr {n : ℕ} (g : AffineIneq n) (y : Finset (Fin n) → ℝ)
    (I J : Finset (Fin n)) : ℝ :=
  ∑ K ∈ J.powerset, ((-1 : ℝ) ^ K.card) *
    (g.d * y (I ∪ K) - ∑ s : Fin n, g.a s * y (I ∪ K ∪ {s}))

/-- Level `t` of the Sherali--Adams hierarchy `SA_t(P)` (Laurent indexing, `SA_0(P) = P`). -/
def saSet {n : ℕ} (P : Relaxation01 n) (t : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ y : Finset (Fin n) → ℝ,
    y ∅ = 1 ∧
    (∀ i : Fin n, y {i} = x i) ∧
    (∀ g ∈ P.allIneqs, ∀ I J : Finset (Fin n),
      Disjoint I J → I.card + J.card ≤ t → 0 ≤ saExpr g y I J) ∧
    (∀ h ∈ P.eqs, ∀ I J : Finset (Fin n),
      Disjoint I J → I.card + J.card ≤ t → saExpr h y I J = 0)}

/-- Subsets of `Fin n` of cardinality at most `k`, indexing truncated moment and localizing
matrices on the hypercube. -/
abbrev SubsetsLe (n k : ℕ) := {I : Finset (Fin n) // I.card ≤ k}

/-- The `(r + 1)`-th moment matrix `M_{r+1}(y)` with entries `(M_{r+1}(y))_{I, J} = y_{I ∪ J}`
for `|I|, |J| ≤ r + 1`. -/
def momentMatrix (n r : ℕ) (y : Finset (Fin n) → ℝ) :
    Matrix (SubsetsLe n (r + 1)) (SubsetsLe n (r + 1)) ℝ :=
  fun I J => y (I.val ∪ J.val)

/-- The `r`-th localizing matrix `M_r(g · y)` with entries
`d y_{I ∪ J} - ∑ s, a_s y_{I ∪ J ∪ {s}}` for `|I|, |J| ≤ r`. -/
def localizingMatrix {n : ℕ} (r : ℕ) (g : AffineIneq n) (y : Finset (Fin n) → ℝ) :
    Matrix (SubsetsLe n r) (SubsetsLe n r) ℝ :=
  fun I J => g.d * y (I.val ∪ J.val) - ∑ s : Fin n, g.a s * y (I.val ∪ J.val ∪ {s})

/-- Level `r` of Lasserre's sum-of-squares hierarchy `Las_r(P)` (Laurent indexing, `Las_0(P) = P`). -/
def lasSet {n : ℕ} (P : Relaxation01 n) (r : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ y : Finset (Fin n) → ℝ,
    y ∅ = 1 ∧
    (∀ i : Fin n, y {i} = x i) ∧
    (momentMatrix n r y).PosSemidef ∧
    (∀ g ∈ P.allIneqs, (localizingMatrix r g y).PosSemidef) ∧
    (∀ h ∈ P.eqs, localizingMatrix r h y = 0)}

/-- Rank of a hierarchy sequence `H : ℕ → Set (Fin n → ℝ)` relative to target set `target`:
`min {t ≥ 0 : H t = target}` in `ℕ∞` (`⊤` if never reached). -/
noncomputable def hierarchyRank {n : ℕ} (H : ℕ → Set (Fin n → ℝ))
    (target : Set (Fin n → ℝ)) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : H t = target), (t : ℕ∞)

/-- Chvátal--Gomory rank `CG-rank(P)`. -/
noncomputable def cgRank {n : ℕ} (P : Relaxation01 n) : ℕ∞ :=
  hierarchyRank (fun t => iterClosure cgClosure t P.polytope) P.intHull

/-- Split rank `split-rank(P)`. -/
noncomputable def splitRank {n : ℕ} (P : Relaxation01 n) : ℕ∞ :=
  hierarchyRank (fun t => iterClosure splitClosure t P.polytope) P.intHull

/-- Balas--Ceria--Cornuéjols rank `BCC-rank(P)`. -/
noncomputable def bccRank {n : ℕ} (P : Relaxation01 n) : ℕ∞ :=
  hierarchyRank (fun t => iterClosure bccClosure t P.polytope) P.intHull

/-- Lovász--Schrijver `LS` rank `LS-rank(P)`. -/
noncomputable def lsRank {n : ℕ} (P : Relaxation01 n) : ℕ∞ :=
  hierarchyRank (fun t => iterClosure lsClosure t P.polytope) P.intHull

/-- Lovász--Schrijver semidefinite `LS_+` rank `LS_+-rank(P)`. -/
noncomputable def lsPlusRank {n : ℕ} (P : Relaxation01 n) : ℕ∞ :=
  hierarchyRank (fun t => iterClosure lsPlusClosure t P.polytope) P.intHull

/-- Sherali--Adams rank `SA-rank(P)`. -/
noncomputable def saRank {n : ℕ} (P : Relaxation01 n) : ℕ∞ :=
  hierarchyRank (saSet P) P.intHull

/-- Lasserre rank `Las-rank(P)`. -/
noncomputable def lasRank {n : ℕ} (P : Relaxation01 n) : ℕ∞ :=
  hierarchyRank (lasSet P) P.intHull

end Hierarchies
