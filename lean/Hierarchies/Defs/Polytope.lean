-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Binary Linear Relaxations, Half-Integral Layers, and Polytope Constructions

Defines 0--1 linear relaxations `Relaxation01 n` with affine inequalities
`g(x) = d - aᵀ x ≥ 0` (including box inequalities `0 ≤ x_i ≤ 1`) and optional defining
equations `h(x) = 0`, their integer hulls `P_I = conv(P ∩ {0, 1}^n)`, the symmetric
`c`-fixed half-integral layer `W_0(c)`, the non-empty cone lift `Q(P)`, and Cartesian
products `P₁ × P₂`.
-/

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

end Hierarchies
