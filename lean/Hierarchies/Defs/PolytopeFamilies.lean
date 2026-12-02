-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Hierarchies.Defs.Krawtchouk

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Explicit Polytope Families

Defines the explicit 0--1 polytope families studied in the paper:
- Extended binary dual-BCH distribution `D_BCH^+(n, r)` and polytopes `P_Kraw(n, r)`, `Q_Kraw(n, r)`
- Cropped hypercube `Q_{n, ρ}` and symmetric polytope `P_sym(n, r)`
- Sylvester--Hadamard polytopes `P_H(n)` and `Q_H(n)`
- Opposite-parity delta-matroid `PAR_{2k}^{opp}` and bisubmodular intersection `R_k`
- Linear matroid parity `P_MP(M_d, P_d)` (from explicit vectors in `ℚ^{3d+1}`) and `S_{2d+1, d}`
- `q`-uniform independence polytope `P_{n, q}` and clique relaxation `FRAC(K_n)`
- Two-inequality cardinality-disjunction switch `Q^{card}_{n, 1}`
- Three-regime product polytope `K_n = Q_H(⌈√n⌉) × FRAC(K_n)`
-/

open scoped BigOperators

noncomputable section

namespace Hierarchies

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

end Hierarchies
