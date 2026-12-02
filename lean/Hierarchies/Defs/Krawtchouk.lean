-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Hierarchies.Defs.Operators

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Binary Krawtchouk Polynomials, Tridiagonal Matrices, and Truncated Hypercube Operators

Defines:
- Binary Krawtchouk polynomials `krawtchoukPoly n s : Polynomial ℝ`
- Symmetric tridiagonal matrix `krawTridiag n r : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ` (`K_{n, r}`)
- Smallest root `wMinKraw n d` and spectral threshold `kappa n d = n - 2 w_min(K_d^(n))`
- Optimal integer ceiling `cOpt n r = ⌈kappa n (r + 1)⌉ - 1`
- Universal integer ceiling `cStar n r` across all `W₀(c)`-protected 0--1 polytopes
- Weighted adjacency operator `weightedCubeAdj n r a` on the truncated hypercube `Q_n^{≤ r}`
- Euclidean operator norm `matOpNorm` and largest real eigenvalue `matMaxEig`
-/

open scoped BigOperators

noncomputable section

namespace Hierarchies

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

end Hierarchies
