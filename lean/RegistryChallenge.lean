-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

set_option backward.proofsInPublic true
@[expose] public section

open scoped BigOperators

noncomputable section

namespace Hierarchies

instance (priority := high) instAtLeastTwoTwo : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩

/-- An affine linear functional `g(x) = d - ∑ i, a_i x_i`. -/
structure AffineIneq (n : ℕ) where
  d : ℝ
  a : Fin n → ℝ

namespace AffineIneq

/-- Evaluation `g(x) = d - ∑ i, a_i x_i`. -/
def eval {n : ℕ} (g : AffineIneq n) (x : Fin n → ℝ) : ℝ :=
  g.d - ∑ i : Fin n, g.a i * x i

/-- Negation `-g(x) = -d - ∑ i, (-a_i) x_i`. -/
def neg {n : ℕ} (g : AffineIneq n) : AffineIneq n where
  d := -g.d
  a := fun i => -g.a i

/-- The lower box inequality `x_i ≥ 0`, written `0 - (-e_i)ᵀ x ≥ 0`. -/
def boxLower {n : ℕ} (i : Fin n) : AffineIneq n where
  d := 0
  a := fun j => if j = i then -1 else 0

/-- The upper box inequality `1 - x_i ≥ 0`, written `1 - e_iᵀ x ≥ 0`. -/
def boxUpper {n : ℕ} (i : Fin n) : AffineIneq n where
  d := 1
  a := fun j => if j = i then 1 else 0

/-- The `2n` box inequalities `x_i ≥ 0` and `1 - x_i ≥ 0` for `i ∈ Fin n`. -/
def boxIneqs (n : ℕ) : List (AffineIneq n) :=
  (List.finRange n).flatMap fun i => [boxLower i, boxUpper i]

/-- Lift an inequality `d - aᵀ x ≥ 0` to the cone inequality `d x₀ - aᵀ x ≥ 0` in `ℝ^{n+1}`. -/
def coneHomog {n : ℕ} (g : AffineIneq n) : AffineIneq (n + 1) where
  d := 0
  a := Fin.cons (-g.d) g.a

/-- The cone dominance inequality `x₀ - x_i ≥ 0` in `ℝ^{n+1}`. -/
def coneDom {n : ℕ} (i : Fin n) : AffineIneq (n + 1) where
  d := 0
  a := Fin.cons (-1) (fun j => if j = i then 1 else 0)

/-- Lift an inequality from the left factor of `Fin (n₁ + n₂)`. -/
def liftLeft {n₁ n₂ : ℕ} (g : AffineIneq n₁) : AffineIneq (n₁ + n₂) where
  d := g.d
  a := Fin.addCases g.a (fun _ => 0)

/-- Lift an inequality from the right factor of `Fin (n₁ + n₂)`. -/
def liftRight {n₁ n₂ : ℕ} (g : AffineIneq n₂) : AffineIneq (n₁ + n₂) where
  d := g.d
  a := Fin.addCases (fun _ => 0) g.a

end AffineIneq

/-- A 0--1 linear relaxation in `[0, 1]^n` specified by its non-box defining inequalities
`ineqs` and optional defining equations `eqs`. Box inequalities `0 ≤ x_i ≤ 1` are always
included via `allIneqs`. -/
structure Relaxation01 (n : ℕ) where
  ineqs : List (AffineIneq n)
  eqs : List (AffineIneq n) := []

/-- The unit hypercube `[0, 1]^n`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1}

/-- The binary hypercube `{0, 1}^n`. -/
def binaryCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, x i = 0 ∨ x i = 1}

/-- The center point `1/2 = (1/2, ..., 1/2) ∈ [0, 1]^n`. -/
def halfVec (n : ℕ) : Fin n → ℝ :=
  fun _ => (1 : ℝ) / 2

namespace Relaxation01

/-- All defining inequalities of `P`, including the `2n` box inequalities `x_i ≥ 0` and `1 - x_i ≥ 0`. -/
def allIneqs {n : ℕ} (P : Relaxation01 n) : List (AffineIneq n) :=
  AffineIneq.boxIneqs n ++ P.ineqs

/-- Number of non-box defining inequalities (excluding `0 ≤ x_i ≤ 1`). -/
def nonBoxFacetCount {n : ℕ} (P : Relaxation01 n) : ℕ :=
  P.ineqs.length

/-- The feasible polytope `P ⊆ [0, 1]^n`. -/
def polytope {n : ℕ} (P : Relaxation01 n) : Set (Fin n → ℝ) :=
  {x | x ∈ unitCube n ∧ (∀ g ∈ P.ineqs, 0 ≤ g.eval x) ∧ (∀ h ∈ P.eqs, h.eval x = 0)}

/-- The set of integer points `P ∩ {0, 1}^n`. -/
def intPoints {n : ℕ} (P : Relaxation01 n) : Set (Fin n → ℝ) :=
  P.polytope ∩ binaryCube n

/-- The integer hull `P_I := conv(P ∩ {0, 1}^n)`. -/
def intHull {n : ℕ} (P : Relaxation01 n) : Set (Fin n → ℝ) :=
  convexHull ℝ P.intPoints

/-- The non-empty cone lift `Q(P) ⊆ [0, 1]^{n+1}` with variable `x₀` at index `0` and
`x_i` at index `i.succ`: `x_i ≤ x₀` for all `i`, `d_ℓ x₀ - a_ℓᵀ x ≥ 0` for `g_ℓ ∈ P.ineqs`,
and `d_ℓ x₀ - a_ℓᵀ x = 0` for `h_ℓ ∈ P.eqs`. -/
def coneLift {n : ℕ} (P : Relaxation01 n) : Relaxation01 (n + 1) where
  ineqs := ((List.finRange n).map AffineIneq.coneDom) ++ P.ineqs.map AffineIneq.coneHomog
  eqs := P.eqs.map AffineIneq.coneHomog

/-- Cartesian product relaxation `P₁ × P₂` in `[0, 1]^{n₁ + n₂}`. -/
def prod {n₁ n₂ : ℕ} (P₁ : Relaxation01 n₁) (P₂ : Relaxation01 n₂) : Relaxation01 (n₁ + n₂) where
  ineqs := (P₁.ineqs.map AffineIneq.liftLeft) ++ (P₂.ineqs.map AffineIneq.liftRight)
  eqs := (P₁.eqs.map AffineIneq.liftLeft) ++ (P₂.eqs.map AffineIneq.liftRight)

end Relaxation01

/-- The symmetric `c`-fixed half-integral layer
`W₀(c) := {w ∈ {0, 1/2, 1}^n : |{i : w_i ∈ {0, 1}}| ≤ c}`. -/
def W0 (n c : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ i : Fin n, w i = 0 ∨ w i = (1 : ℝ) / 2 ∨ w i = 1) ∧
       (Finset.univ.filter (fun i : Fin n => w i = 0 ∨ w i = 1)).card ≤ c}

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

/-- Falling factorial polynomial `x (x - 1) ⋯ (x - j + 1)` in `ℝ[X]`. -/
noncomputable def fallingPoly (j : ℕ) : Polynomial ℝ :=
  ∏ t ∈ Finset.range j, (Polynomial.X - Polynomial.C (t : ℝ))

/-- Generalized binomial polynomial `C(x, j) = fallingPoly j / j!` in `ℝ[X]`. -/
noncomputable def choosePoly (j : ℕ) : Polynomial ℝ :=
  ((j.factorial : ℝ)⁻¹) • fallingPoly j

/-- The `s`-th binary Krawtchouk polynomial
`K_s^{(n)}(w) = ∑_{j=0}^s (-1)^j C(w, j) C(n - w, s - j)`, equal to
`[z^s]((1 - z)^w (1 + z)^{n - w})`. -/
noncomputable def krawtchoukPoly (n s : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (s + 1),
    ((-1 : ℝ) ^ j) • (choosePoly j * (choosePoly (s - j)).comp (Polynomial.C (n : ℝ) - Polynomial.X))

/-- The `(r + 1) × (r + 1)` symmetric tridiagonal matrix `K_{n, r}` with zero diagonal and
off-diagonal entries `(K_{n, r})_{s, s+1} = (K_{n, r})_{s+1, s} = √((s + 1)(n - s))`. -/
noncomputable def krawTridiag (n r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun a b =>
    if a.val + 1 = b.val then Real.sqrt (((a.val + 1) * (n - a.val) : ℕ) : ℝ)
    else if b.val + 1 = a.val then Real.sqrt (((b.val + 1) * (n - b.val) : ℕ) : ℝ)
    else 0

/-- Smallest real root `w_min(K_d^{(n)})` of the `d`-th binary Krawtchouk polynomial. -/
noncomputable def wMinKraw (n d : ℕ) : ℝ :=
  sInf {w : ℝ | (krawtchoukPoly n d).eval w = 0}

/-- Spectral threshold `κ_{n, d} := n - 2 w_min(K_d^{(n)})`. -/
noncomputable def kappa (n d : ℕ) : ℝ :=
  (n : ℝ) - 2 * wMinKraw n d

/-- Optimal integer threshold `c_opt(n, r) := ⌈κ_{n, r+1}⌉ - 1`. -/
noncomputable def cOpt (n r : ℕ) : ℕ :=
  Nat.ceil (kappa n (r + 1)) - 1

/-- Universal integer ceiling across all `W₀(c)`-protected 0--1 relaxations:
`c*(n, r) := max {c ∈ ℤ_{≥ 0} : ∃ P ⊂ [0, 1]^n, P_I = ∅ ∧ W₀(c) ⊆ P ∧ Las-rank(P) ≤ r}`. -/
noncomputable def cStar (n r : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ P : Relaxation01 n,
    P.intHull = ∅ ∧ W0 n c ⊆ P.polytope ∧ lasRank P ≤ (r : ℕ∞)}

/-- Weighted adjacency matrix `A_a(Q_n^{≤ r})` on the truncated hypercube `Q_n^{≤ r}`:
entry `(A, B)` equals `a_i` when `A △ B = {i}` and `0` otherwise. -/
noncomputable def weightedCubeAdj (n r : ℕ) (a : Fin n → ℝ) :
    Matrix (SubsetsLe n r) (SubsetsLe n r) ℝ :=
  fun A B => ∑ i : Fin n, if symmDiff A.val B.val = {i} then a i else 0

/-- Euclidean (ℓ²) operator norm `‖M‖_op` of a real square matrix `M`. -/
noncomputable def matOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖

/-- Largest real eigenvalue `λ_max(M)` of a real square matrix `M`. -/
noncomputable def matMaxEig {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  sSup {lam : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ M.mulVec v = lam • v}

/-! ### Dual-BCH and symmetric cropped-cube families -/

/-- Index type for the extended binary dual-BCH parameter space `v = (v₀, v₁, ..., v_r)`
where `v₀ ∈ 𝔽₂` and each `v_j` is an `𝔽₂`-linear functional on `𝔽_{2^m}` (total cardinality
`2^{rm + 1} = 2(n + 1)^r` for `n = 2^m - 1`). -/
abbrev BCHParam (m r : ℕ) :=
  ZMod 2 × (Fin r → (GaloisField 2 m →ₗ[ZMod 2] ZMod 2))

instance instFiniteBCHParam (m r : ℕ) : Finite (BCHParam m r) := by
  have : Finite (GaloisField 2 m →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f => (f : GaloisField 2 m → ZMod 2)) DFunLike.coe_injective
  infer_instance

/-- Canonical enumeration of the nonzero elements `α₁, ..., α_n ∈ 𝔽_{2^m}^×` (`n = 2^m - 1`, `m ≠ 0`). -/
noncomputable def bchAlpha (m : ℕ) (hm : m ≠ 0) : Fin (2 ^ m - 1) ≃ (GaloisField 2 m)ˣ := by
  classical
  letI : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  have hcard : Fintype.card (GaloisField 2 m)ˣ = 2 ^ m - 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hfin := GaloisField.finrank 2 hm
    have hc : Fintype.card (GaloisField 2 m) = 2 ^ m := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 m)
      rw [ZMod.card, hfin] at h1
      exact h1
    rw [Fintype.card_units, hc]
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- Spin sign `(-1)^b ∈ {-1, +1}` for `b ∈ 𝔽₂`. -/
def zmod2Sign (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

/-- The dual-BCH sign vector `a(v) ∈ {-1, +1}^n` with
`a_i(v) = (-1)^{v₀ + ∑_{j=1}^r v_j(α_i^{2j - 1})}`. -/
noncomputable def bchSignVec (m r : ℕ) (hm : m ≠ 0) (v : BCHParam m r) :
    Fin (2 ^ m - 1) → ℝ :=
  fun i =>
    let α : GaloisField 2 m := ((bchAlpha m hm i : (GaloisField 2 m)ˣ) : GaloisField 2 m)
    zmod2Sign (v.1 + ∑ j : Fin r, v.2 j (α ^ (2 * j.val + 1)))

/-- Affine inequality `aᵀ (2x - 1) ≤ c`, written as `(c + ∑ a_i) - ∑ (2 a_i) x_i ≥ 0`. -/
def spinHalfspace {n : ℕ} (a : Fin n → ℝ) (c : ℝ) : AffineIneq n where
  d := c + ∑ i : Fin n, a i
  a := fun i => 2 * a i

/-- The Optimal Krawtchouk Dual-BCH Polytope `P_Kraw(n, r)` for `n = 2^m - 1` (`m ≠ 0`). -/
noncomputable def pKraw (m r : ℕ) (hm : m ≠ 0) : Relaxation01 (2 ^ m - 1) := by
  classical
  letI : Fintype (BCHParam m r) := Fintype.ofFinite _
  let supp : Finset (Fin (2 ^ m - 1) → ℝ) := Finset.univ.image (bchSignVec m r hm)
  exact { ineqs := supp.toList.map fun a => spinHalfspace a (cOpt (2 ^ m - 1) r : ℝ) }

/-- Non-empty cone lift `Q_Kraw(n, r) := Q(P_Kraw(n, r))`. -/
noncomputable def qKraw (m r : ℕ) (hm : m ≠ 0) : Relaxation01 ((2 ^ m - 1) + 1) :=
  (pKraw m r hm).coneLift

/-- The symmetric `2^n`-facet cropped hypercube
`Q_{n, ρ} := {x ∈ [0, 1]^n : ∑_{i ∈ I} (1 - x_i) + ∑_{i ∉ I} x_i ≥ ρ  ∀ I ⊆ [n]}`. -/
noncomputable def croppedCube (n : ℕ) (ρ : ℝ) : Relaxation01 n := by
  classical
  exact {
    ineqs := (Finset.univ : Finset (Finset (Fin n))).toList.map fun I =>
      { d := (I.card : ℝ) - ρ
        a := fun i => if i ∈ I then 1 else -1 }
  }

/-- Symmetric polytope `P_sym(n, r)` using all `2^n` sign vectors `a ∈ {-1, +1}^n`. -/
noncomputable def pSym (n r : ℕ) : Relaxation01 n := by
  classical
  exact {
    ineqs := (Finset.univ : Finset (Fin n → Bool)).toList.map fun s =>
      spinHalfspace (fun i => if s i then 1 else -1) (cOpt n r : ℝ)
  }

/-! ### Sylvester--Hadamard family -/

/-- Smallest power of two `N = 2^{⌈log₂ n⌉} ≥ n`. -/
def sylvesterSize (n : ℕ) : ℕ :=
  2 ^ (Nat.clog 2 n)

/-- Entry `(k, j)` of the Sylvester Hadamard matrix: `(-1)^{popcount(k & j)}`. -/
def sylvesterEntry (k j : ℕ) : ℝ :=
  if (Nat.digits 2 (k &&& j)).sum % 2 = 0 then 1 else -1

/-- The `k`-th truncated Sylvester--Hadamard row `a_k ∈ {-1, +1}^n`. -/
def hadamardRow (n : ℕ) (k : Fin (sylvesterSize n)) : Fin n → ℝ :=
  fun i => sylvesterEntry k.val i.val

/-- The Sylvester--Hadamard polytope `P_H(n)` with `2N ≤ 4n - 4` non-box facets
`|a_kᵀ (2x - 1)| ≤ R` where `R = ⌈√n⌉ - 1` and coefficients in `{-2, +2}`. -/
noncomputable def pHadamard (n : ℕ) : Relaxation01 n :=
  let R : ℝ := ((Nat.ceil (Real.sqrt (n : ℝ)) - 1 : ℕ) : ℝ)
  { ineqs := (List.finRange (sylvesterSize n)).flatMap fun k =>
      [spinHalfspace (hadamardRow n k) R, spinHalfspace (fun i => -hadamardRow n k i) R] }

/-- Non-empty cone lift `Q_H(n) := Q(P_H(n))`. -/
noncomputable def qHadamard (n : ℕ) : Relaxation01 (n + 1) :=
  (pHadamard n).coneLift

/-! ### Two-way bisubmodular (delta-matroid) intersection `R_k` -/

/-- Binary vertices of opposite parity to `k`: `{x ∈ {0, 1}^{2k} : |x| ≢ k (mod 2)}`. -/
def parOppVerts (k : ℕ) : Set (Fin (2 * k) → ℝ) :=
  {x | x ∈ binaryCube (2 * k) ∧
       (Finset.univ.filter (fun i : Fin (2 * k) => x i = 1)).card % 2 ≠ k % 2}

/-- Opposite-parity delta-matroid relaxation `PAR_{2k}^{(opp)}` given by Jeroslow's defining
inequalities `x(T) - x(T̄) ≤ |T| - 1` for every `T ⊆ [2k]` with `|T| ≡ k (mod 2)`. -/
noncomputable def parOpp (k : ℕ) : Relaxation01 (2 * k) := by
  classical
  let Ts : Finset (Finset (Fin (2 * k))) :=
    Finset.univ.filter fun T => T.card % 2 = k % 2
  exact {
    ineqs := Ts.toList.map fun T =>
      { d := (T.card : ℝ) - 1
        a := fun i => if i ∈ T then 1 else -1 }
  }

/-- Two-way bisubmodular intersection `R_k := PAR_{2k}^{(opp)} ∩ {x : ∑ x_i = k}`. -/
noncomputable def bisubmodularRk (k : ℕ) : Relaxation01 (2 * k) where
  ineqs := (parOpp k).ineqs
  eqs := [{ d := (k : ℝ), a := fun _ => 1 }]

/-- A function `f` on disjoint pairs `(A, B)` of subsets of `Fin n` is bisubmodular if
`f(∅, ∅) = 0` and for all disjoint pairs `(A₁, B₁)` and `(A₂, B₂)`,
`f(A₁ ∩ A₂, B₁ ∩ B₂) + f((A₁ ∪ A₂) \ (B₁ ∪ B₂), (B₁ ∪ B₂) \ (A₁ ∪ A₂)) ≤ f(A₁, B₁) + f(A₂, B₂)`. -/
def IsBisubmodular {n : ℕ} (f : Finset (Fin n) → Finset (Fin n) → ℤ) : Prop :=
  f ∅ ∅ = 0 ∧
  ∀ A₁ B₁ A₂ B₂ : Finset (Fin n), Disjoint A₁ B₁ → Disjoint A₂ B₂ →
    f (A₁ ∩ A₂) (B₁ ∩ B₂) +
      f ((A₁ ∪ A₂) \ (B₁ ∪ B₂)) ((B₁ ∪ B₂) \ (A₁ ∪ A₂)) ≤
    f A₁ B₁ + f A₂ B₂

/-- The bisubmodular polyhedron `P_*(f) := {x ∈ ℝ^n : x(A) - x(B) ≤ f(A, B) ∀ disjoint A, B}`. -/
def bisubmodularPolyhedron {n : ℕ} (f : Finset (Fin n) → Finset (Fin n) → ℤ) :
    Set (Fin n → ℝ) :=
  {x | ∀ A B : Finset (Fin n), Disjoint A B →
    ∑ i ∈ A, x i - ∑ i ∈ B, x i ≤ (f A B : ℝ)}

/-- Rank function of the uniform opposite-parity delta-matroid `PAR_{2k}^{(opp)}`. -/
def parOppBisubmod (k : ℕ) (A B : Finset (Fin (2 * k))) : ℤ :=
  if A ∪ B = Finset.univ ∧ A.card % 2 = k % 2 then (A.card : ℤ) - 1 else (A.card : ℤ)

/-- Bisubmodular rank function of the uniform matroid basis polytope `{x ∈ [0, 1]^{2k} : ∑ x_i = k}`. -/
def unifBaseBisubmod (k : ℕ) (A B : Finset (Fin (2 * k))) : ℤ :=
  (min A.card k : ℤ) + (min (2 * k - B.card) k : ℤ) - (k : ℤ)

/-! ### Linear matroid parity `P_MP(M_d, P_d)` and `S_{2d+1, d}` -/

/-- The `2(2d + 1)` vectors in `K^{3d + 1}` (over any field `K`, e.g., `ℚ` or `𝔽_p`)
defining Lovász's linear matroid parity instance `(M_d, P_d)`: for each pair `j ∈ Fin (2d + 1)`,
`(j, false) ↦ (0, u_j)` and `(j, true) ↦ (c_j, u_j)` where `c_j = (1, j+1, ..., (j+1)^{d-1})`
is a Vandermonde vector and `u_j` is the `j`-th standard basis vector. -/
def matroidParityVecOver (K : Type*) [Field K] (d : ℕ) :
    (Fin (2 * d + 1) × Bool) → (Fin (d + (2 * d + 1)) → K) :=
  fun ⟨j, b⟩ =>
    Fin.addCases
      (fun s : Fin d => if b then (((j.val + 1 : ℕ) : K) ^ s.val) else 0)
      (fun t : Fin (2 * d + 1) => if t = j then 1 else 0)

/-- Rank function `r_{M_d}(X)` of the linear matroid `M_d` over `K^{3d + 1}`. -/
noncomputable def matroidParityRankOver (K : Type*) [Field K] (d : ℕ)
    (X : Finset (Fin (2 * d + 1) × Bool)) : ℕ :=
  Module.finrank K (Submodule.span K (matroidParityVecOver K d '' (X : Set _)))

/-- The `2(2d + 1)` vectors in `ℚ^{3d + 1}` defining Lovász's linear matroid parity instance. -/
def matroidParityVec (d : ℕ) :
    (Fin (2 * d + 1) × Bool) → (Fin (d + (2 * d + 1)) → ℚ) :=
  matroidParityVecOver ℚ d

/-- Rank function `r_{M_d}(X)` of the linear matroid `M_d` over `ℚ^{3d + 1}`. -/
noncomputable def matroidParityRank (d : ℕ) (X : Finset (Fin (2 * d + 1) × Bool)) : ℕ :=
  matroidParityRankOver ℚ d X

/-- Complete matroid-rank LP relaxation `P_MP(M_d, P_d)` with `x_{a_j} = x_{b_j} = z_j`:
for every subset `X` of the ground set, `∑_{e ∈ X} z_{e.1} ≤ r_{M_d}(X)`. -/
noncomputable def pMatroidParity (d : ℕ) : Relaxation01 (2 * d + 1) := by
  classical
  exact {
    ineqs := (Finset.univ : Finset (Finset (Fin (2 * d + 1) × Bool))).toList.map fun X =>
      { d := (matroidParityRank d X : ℝ)
        a := fun j =>
          (if (j, false) ∈ X then (1 : ℝ) else 0) + (if (j, true) ∈ X then (1 : ℝ) else 0) }
  }

/-- Symmetric form `S_{2d+1, d} := {z ∈ [0, 1]^{2d+1} : 2 ∑_{j ∈ J} z_j ≤ d + |J| ∀ J}`. -/
noncomputable def sSymPolytope (d : ℕ) : Relaxation01 (2 * d + 1) := by
  classical
  exact {
    ineqs := (Finset.univ : Finset (Finset (Fin (2 * d + 1)))).toList.map fun J =>
      { d := (d : ℝ) + (J.card : ℝ)
        a := fun j => if j ∈ J then 2 else 0 }
  }

/-! ### Multi-tier separation families `P_{n, q}`, `Q^{card}_{n, 1}`, and `K_n` -/

/-- The `q`-uniform independence polytope
`P_{n, q} := {x ∈ [0, 1]^n : ∑_{i ∈ T} x_i ≤ q - 1  ∀ T ∈ C([n], q)}`. -/
noncomputable def pUnifIndep (n q : ℕ) : Relaxation01 n := by
  classical
  let Ts : Finset (Finset (Fin n)) := Finset.powersetCard q Finset.univ
  exact {
    ineqs := Ts.toList.map fun T =>
      { d := ((q - 1 : ℕ) : ℝ)
        a := fun i => if i ∈ T then 1 else 0 }
  }

/-- Lovász--Schrijver's clique relaxation `FRAC(K_n) := P_{n, 2}`. -/
noncomputable def fracClique (n : ℕ) : Relaxation01 n :=
  pUnifIndep n 2

/-- Two-inequality cardinality-disjunction switch `Q^{card}_{n, 1} ⊆ [0, 1]^{n+1}`
with `x₀` at index `0` and `x_i` at index `i.succ`:
`∑_{i=1}^n x_i ≤ 1 + 2n x₀` and `∑_{i=1}^n x_i ≤ 1 + 2n(1 - x₀)`. -/
def qCardSwitch (n : ℕ) : Relaxation01 (n + 1) where
  ineqs :=
    [ { d := 1, a := Fin.cons (-2 * (n : ℝ)) (fun _ => 1) },
      { d := 1 + 2 * (n : ℝ), a := Fin.cons (2 * (n : ℝ)) (fun _ => 1) } ]

/-- Three-regime product polytope `K_n := Q_H(⌈√n⌉) × FRAC(K_n)`. -/
noncomputable def threeRegimeProd (n : ℕ) :
    Relaxation01 ((Nat.ceil (Real.sqrt (n : ℝ)) + 1) + n) :=
  (qHadamard (Nat.ceil (Real.sqrt (n : ℝ)))).prod (fracClique n)

namespace Paper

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
    (0 < kappa n (r + 1) ∧ kappa n (r + 1) < (n : ℝ)) := by
  sorry

/-- Lemma 2.1(a), operator norm: `‖A_1(Q_n^{≤ r})‖_op = λ_max(K_{n, r}) = κ_{n, r+1}`. -/
theorem lem_kraw_compress_a_opnorm (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    matOpNorm (weightedCubeAdj n r (fun _ => 1)) = matMaxEig (krawTridiag n r) ∧
    matMaxEig (krawTridiag n r) = kappa n (r + 1) := by
  sorry

/-- Lemma 2.1(a), universal closed-form sandwich for `κ_{n, r+1}`. -/
theorem lem_kraw_compress_a_sandwich (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ) ≤ kappa n (r + 1) ∧
    kappa n (r + 1) < (n : ℝ) ∧
    (2 * r ≤ n + 1 → kappa n (r + 1) < 2 * Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ)) := by
  sorry

/-- Lemma 2.1(a), exact closed-form values for `r = 1, 2, 3` (`κ_{n,2}, κ_{n,3}, κ_{n,4}`). -/
theorem lem_kraw_compress_a_small_r (n : ℕ) :
    (2 ≤ n → kappa n 2 = Real.sqrt (n : ℝ)) ∧
    (3 ≤ n → kappa n 3 = Real.sqrt (3 * (n : ℝ) - 2)) ∧
    (4 ≤ n → kappa n 4 =
      Real.sqrt (3 * (n : ℝ) - 4 + Real.sqrt (6 * (n : ℝ) ^ 2 - 18 * (n : ℝ) + 16))) := by
  sorry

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
    ((c + 1 : ℕ) : ℕ∞) ≤ cgRank P.coneLift := by
  sorry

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
      cStar n r ≤ Nat.ceil (2 * Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ)) - 1) := by
  sorry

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
    Nat.ceil (Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ)) ≤ cStar n r + 1 := by
  sorry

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
    lb ≤ bccRank Q ∧ lb ≤ splitRank Q ∧ lb ≤ cgRank Q := by
  sorry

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
          (∀ g' ∈ (parOpp k).ineqs, g' ≠ g → 0 < g'.eval x')) := by
  sorry

/-- Theorem 3.1(a): Simultaneous seven-hierarchy linear rank on two-way bisubmodular
intersection `R_k` for every `k ≥ 1`; combined with `lem_par_opp_facets`, certifies that `R_k`
is the intersection of two integral bisubmodular polyhedra. -/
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
    lasRank R ≤ (k : ℕ∞) := by
  sorry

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
    lasRank P ≤ ((2 * d : ℕ) : ℕ∞) := by
  sorry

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
    ((n - q : ℕ) : ℕ∞) ≤ bccRank P := by
  sorry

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
    cgRank Q ≤ ((Nat.ceil (Real.logb 2 ((n - 1 : ℕ) : ℝ)) + 2 : ℕ) : ℕ∞) := by
  sorry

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
  sorry

end Paper

end Hierarchies
