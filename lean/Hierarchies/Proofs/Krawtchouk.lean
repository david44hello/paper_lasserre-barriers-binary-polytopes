-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Hierarchies.Defs.Krawtchouk

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Binary Krawtchouk Spectrum, Tridiagonal Matrix `K_{n, r}`, and Truncated Hypercube Norm

Proves Lemma 2.1(a) from Lean's three standard axioms alone:
- `lem_kraw_compress_a_roots_proved` (`C06`): generating-function bridge, `r + 1` distinct simple
  roots in `(0, n)`, exact spectrum of `K_{n, r}`, and `κ_{n, r+1} ∈ (0, n)`
- `lem_kraw_compress_a_opnorm_proved` (`C07`): `‖A₁(Q_n^{≤ r})‖_op = λ_max(K_{n, r}) = κ_{n, r+1}`
- `lem_kraw_compress_a_sandwich_proved` (`C08`): universal closed-form sandwich
- `lem_kraw_compress_a_small_r_proved` (`C09`): exact values `κ_{n, 2}, κ_{n, 3}, κ_{n, 4}`
-/

open scoped BigOperators
open Polynomial

namespace Hierarchies.Proofs

/-! ## Section 1: Krawtchouk Generating-Function Bridge and Three-Term Recurrence -/

lemma fallingPoly_eval_nat (m j : ℕ) :
    (fallingPoly j).eval (m : ℝ) = (m.descFactorial j : ℝ) := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih =>
    rw [fallingPoly, Finset.prod_range_succ, eval_mul, ← fallingPoly, ih,
      eval_sub, eval_X, eval_C, Nat.descFactorial_succ]
    by_cases hjm : j ≤ m
    · rw [Nat.cast_mul, Nat.cast_sub hjm]; ring
    · have hgt : m < j := lt_of_not_ge hjm
      have h0 : m.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
      simp [h0]

lemma choosePoly_eval_nat (m j : ℕ) :
    (choosePoly j).eval (m : ℝ) = (m.choose j : ℝ) := by
  rw [choosePoly, eval_smul, smul_eq_mul, fallingPoly_eval_nat,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

lemma natDegree_fallingPoly_le (j : ℕ) : (fallingPoly j).natDegree ≤ j := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih =>
    rw [fallingPoly, Finset.prod_range_succ, ← fallingPoly]
    refine (natDegree_mul_le).trans ?_
    have h1 : (X - C (j : ℝ) : Polynomial ℝ).natDegree ≤ 1 :=
      le_of_eq (natDegree_X_sub_C (j : ℝ))
    omega

lemma natDegree_choosePoly_le (j : ℕ) : (choosePoly j).natDegree ≤ j :=
  (natDegree_smul_le _ _).trans (natDegree_fallingPoly_le j)

lemma natDegree_krawtchoukPoly_le (n s : ℕ) : (krawtchoukPoly n s).natDegree ≤ s := by
  rw [krawtchoukPoly]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le s, fun j hj => ?_⟩
  have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine (natDegree_smul_le _ _).trans ((natDegree_mul_le).trans ?_)
  have h1 := natDegree_choosePoly_le j
  have h2 : ((choosePoly (s - j)).comp (C (n : ℝ) - X)).natDegree ≤ s - j := by
    refine (natDegree_comp_le).trans ?_
    have hlin : (C (n : ℝ) - X : Polynomial ℝ).natDegree ≤ 1 := by
      have : (C (n : ℝ) - X : Polynomial ℝ) = -(X - C (n : ℝ)) := by ring
      rw [this, natDegree_neg, natDegree_X_sub_C]
    calc
      (choosePoly (s - j)).natDegree * (C (n : ℝ) - X).natDegree
        ≤ (s - j) * 1 := Nat.mul_le_mul (natDegree_choosePoly_le (s - j)) hlin
      _ = s - j := mul_one _
  omega

lemma coeff_one_add_X_pow (m k : ℕ) :
    (((1 + X : Polynomial ℝ) ^ m)).coeff k = (m.choose k : ℝ) := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have hterm : ∀ b : ℕ,
      (X ^ b * (1 : Polynomial ℝ) ^ (m - b) * (m.choose b : Polynomial ℝ)).coeff k =
        if b = k then (m.choose b : ℝ) else 0 := by
    intro b
    rw [one_pow, mul_one, ← C_eq_natCast, coeff_mul_C, coeff_X_pow]
    by_cases h : b = k
    · subst h; simp
    · have h' : k ≠ b := Ne.symm h
      simp [h, h']
  simp_rw [hterm]
  by_cases hkm : k ≤ m
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro hk; exact (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))).elim
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hkm), Nat.cast_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbk : b ≠ k := by have := Finset.mem_range.mp hb; omega
    simp [hbk]

lemma coeff_one_sub_X_pow (m k : ℕ) :
    (((1 - X : Polynomial ℝ) ^ m)).coeff k = (-1 : ℝ) ^ k * (m.choose k : ℝ) := by
  have heq : (1 - X : Polynomial ℝ) = C (-1 : ℝ) * X + 1 := by simp [sub_eq_add_neg]; ring
  rw [heq, add_pow, finsetSum_coeff]
  have hterm : ∀ b : ℕ,
      ((C (-1 : ℝ) * X) ^ b * (1 : Polynomial ℝ) ^ (m - b) * (m.choose b : Polynomial ℝ)).coeff k =
        if b = k then (-1 : ℝ) ^ b * (m.choose b : ℝ) else 0 := by
    intro b
    rw [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast, mul_assoc, mul_comm (X ^ b),
      ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
    by_cases h : b = k
    · subst h; simp
    · have h' : k ≠ b := Ne.symm h
      simp [h, h']
  simp_rw [hterm]
  by_cases hkm : k ≤ m
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro hk; exact (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))).elim
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hkm), Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbk : b ≠ k := by have := Finset.mem_range.mp hb; omega
    simp [hbk]

lemma krawtchoukPoly_eval_nat (n s w : ℕ) (hw : w ≤ n) :
    (krawtchoukPoly n s).eval (w : ℝ) =
      (((1 - X : Polynomial ℝ) ^ w) * ((1 + X) ^ (n - w))).coeff s := by
  rw [krawtchoukPoly, eval_finsetSum, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (((1 - X : Polynomial ℝ) ^ w).coeff i) * (((1 + X : Polynomial ℝ) ^ (n - w)).coeff j)) s]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_smul, smul_eq_mul, eval_mul, eval_comp, eval_sub, eval_C, eval_X,
    ← Nat.cast_sub hw, choosePoly_eval_nat, choosePoly_eval_nat,
    coeff_one_sub_X_pow, coeff_one_add_X_pow]
  ring

lemma krawtchouk_recurrence_nat (n s w : ℕ) (hs : s < n) (hw : w ≤ n) :
    ((s + 1 : ℕ) : ℝ) * (krawtchoukPoly n (s + 1)).eval (w : ℝ) +
      (if s = 0 then 0 else ((n - s + 1 : ℕ) : ℝ) * (krawtchoukPoly n (s - 1)).eval (w : ℝ)) =
    ((n : ℝ) - 2 * (w : ℝ)) * (krawtchoukPoly n s).eval (w : ℝ) := by
  let F : Polynomial ℝ := ((1 - X : Polynomial ℝ) ^ w) * ((1 + X) ^ (n - w))
  have hF_eval : ∀ k, (krawtchoukPoly n k).eval (w : ℝ) = F.coeff k :=
    fun k => krawtchoukPoly_eval_nat n k w hw
  have hdiff : (1 - X ^ 2) * derivative F = (C ((n : ℝ) - 2 * (w : ℝ)) - C (n : ℝ) * X) * F := by
    have hd1 : derivative ((1 - X : Polynomial ℝ) ^ w) =
        if w = 0 then 0 else -(C (w : ℝ) * (1 - X : Polynomial ℝ) ^ (w - 1)) := by
      cases w with
      | zero => simp
      | succ w' =>
        simp [derivative_pow, derivative_sub]
    have hd2 : derivative ((1 + X : Polynomial ℝ) ^ (n - w)) =
        if n - w = 0 then 0 else C ((n - w : ℕ) : ℝ) * (1 + X : Polynomial ℝ) ^ (n - w - 1) := by
      cases hnw : n - w with
      | zero => simp
      | succ m' =>
        simp [derivative_pow, derivative_add]
    have hprod : derivative F =
        derivative ((1 - X : Polynomial ℝ) ^ w) * (1 + X) ^ (n - w) +
        (1 - X) ^ w * derivative ((1 + X : Polynomial ℝ) ^ (n - w)) :=
      derivative_mul
    have h1x2 : (1 - X ^ 2 : Polynomial ℝ) = (1 - X) * (1 + X) := by ring
    rw [hprod, mul_add, h1x2, hd1, hd2]
    have hterm1 : (1 - X) * (1 + X) *
        ((if w = 0 then 0 else -(C (w : ℝ) * (1 - X : Polynomial ℝ) ^ (w - 1))) * (1 + X) ^ (n - w)) =
        -(C (w : ℝ) * (1 + X)) * F := by
      cases w with
      | zero => simp [F]
      | succ w' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, F, pow_succ]
        ring
    have hterm2 : (1 - X) * (1 + X) *
        ((1 - X) ^ w * (if n - w = 0 then 0 else C ((n - w : ℕ) : ℝ) * (1 + X : Polynomial ℝ) ^ (n - w - 1))) =
        (C ((n - w : ℕ) : ℝ) * (1 - X)) * F := by
      cases hnw : n - w with
      | zero =>
        simp only [↓reduceIte, mul_zero, Nat.cast_zero, map_zero, zero_mul, F, hnw]
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, F, hnw, pow_succ]
        ring
    rw [hterm1, hterm2, ← add_mul]
    congr 1
    rw [Nat.cast_sub hw, map_sub, map_sub, map_mul, map_ofNat]
    ring
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff s) hdiff
  have hlhs : ((1 - X ^ 2) * derivative F).coeff s =
      ((s + 1 : ℕ) : ℝ) * F.coeff (s + 1) -
      (if s = 0 then 0 else ((s - 1 : ℕ) : ℝ) * F.coeff (s - 1)) := by
    rw [sub_mul, one_mul, coeff_sub, coeff_derivative]
    congr 1
    · push_cast; ring
    · cases s with
      | zero => simp
      | succ s' =>
        cases s' with
        | zero =>
          rw [sq, mul_assoc, coeff_X_mul, coeff_X_mul_zero]
          simp
        | succ s'' =>
          have h1 : (X ^ 2 * derivative F).coeff (s'' + 2) = (derivative F).coeff s'' := by
            simpa [add_comm] using coeff_X_pow_mul (derivative F) 2 s''
          rw [h1, coeff_derivative]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          push_cast; ring
  have hrhs : ((C ((n : ℝ) - 2 * (w : ℝ)) - C (n : ℝ) * X) * F).coeff s =
      ((n : ℝ) - 2 * (w : ℝ)) * F.coeff s -
      (if s = 0 then 0 else (n : ℝ) * F.coeff (s - 1)) := by
    rw [sub_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul]
    congr 1
    cases s with
    | zero => simp
    | succ s' => simp [coeff_X_mul]
  rw [hlhs, hrhs] at hcoeff
  rw [hF_eval (s + 1), hF_eval s]
  cases s with
  | zero =>
    simp at hcoeff ⊢
    linarith
  | succ s' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcoeff ⊢
    rw [hF_eval s']
    have hle : s' + 1 ≤ n := le_of_lt hs
    have hcast : ((n - (s' + 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (s' : ℝ) := by
      have : n - (s' + 1) + 1 = n - s' := by omega
      rw [this, Nat.cast_sub (by omega)]
    rw [hcast]
    linarith

lemma krawtchouk_recurrence (n s : ℕ) (hs : s < n) (w : ℝ) :
    ((s + 1 : ℕ) : ℝ) * (krawtchoukPoly n (s + 1)).eval w +
      (if s = 0 then 0 else ((n - s + 1 : ℕ) : ℝ) * (krawtchoukPoly n (s - 1)).eval w) =
    ((n : ℝ) - 2 * w) * (krawtchoukPoly n s).eval w := by
  let P : Polynomial ℝ :=
    C ((s + 1 : ℕ) : ℝ) * krawtchoukPoly n (s + 1) +
    (if s = 0 then 0 else C ((n - s + 1 : ℕ) : ℝ) * krawtchoukPoly n (s - 1)) -
    (C (n : ℝ) - C (2 : ℝ) * X) * krawtchoukPoly n s
  suffices hP : P = 0 by
    have hev := congrArg (fun p : Polynomial ℝ => p.eval w) hP
    by_cases h0 : s = 0
    · simp only [P, h0, ↓reduceIte, add_zero, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at hev ⊢
      linarith
    · simp only [P, h0, ↓reduceIte, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_zero] at hev ⊢
      linarith
  by_contra hne
  have hdeg : P.natDegree ≤ n := by
    have h1 : (C ((s + 1 : ℕ) : ℝ) * krawtchoukPoly n (s + 1)).natDegree ≤ n :=
      (natDegree_C_mul_le _ _).trans ((natDegree_krawtchoukPoly_le n (s + 1)).trans (by omega))
    have h2 : (if s = 0 then (0 : Polynomial ℝ) else
        C ((n - s + 1 : ℕ) : ℝ) * krawtchoukPoly n (s - 1)).natDegree ≤ n := by
      by_cases h0 : s = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        exact (natDegree_C_mul_le _ _).trans ((natDegree_krawtchoukPoly_le n (s - 1)).trans (by omega))
    have h3 : ((C (n : ℝ) - C (2 : ℝ) * X) * krawtchoukPoly n s).natDegree ≤ n := by
      refine natDegree_mul_le.trans ?_
      have hlin : (C (n : ℝ) - C (2 : ℝ) * X : Polynomial ℝ).natDegree ≤ 1 := by
        refine natDegree_sub_le _ _ |>.trans ?_
        simp only [natDegree_C, zero_le, true_and, max_le_iff]
        exact (natDegree_C_mul_le _ _).trans (by simp)
      have hk := natDegree_krawtchoukPoly_le n s
      omega
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)
  let pts : Finset ℝ := (Finset.range (n + 1)).image (Nat.cast : ℕ → ℝ)
  have hcard_pts : pts.card = n + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub : pts ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w', hw', rfl⟩
    have hwle : w' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw')
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    have hrec := krawtchouk_recurrence_nat n s w' hs hwle
    by_cases h0 : s = 0
    · simp only [P, h0, ↓reduceIte, add_zero, eval_sub, eval_mul, eval_C, eval_X] at hrec ⊢
      linarith
    · simp only [P, h0, ↓reduceIte, eval_sub, eval_add, eval_mul, eval_C, eval_X] at hrec ⊢
      linarith
  have hle : n + 1 ≤ P.natDegree := by
    calc
      n + 1 = pts.card := hcard_pts.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := card_roots' P
  omega

/-! ## Section 2: Tridiagonal Matrix `K_{n, r}` Eigenvectors and Walsh-Fourier Bound -/

lemma krawTridiag_isHermitian (n r : ℕ) : (krawTridiag n r).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, krawTridiag]
  by_cases h1 : b.val + 1 = a.val
  · have h2 : ¬(a.val + 1 = b.val) := by omega
    simp [h1, h2]
  · by_cases h2 : a.val + 1 = b.val
    · simp [h1, h2]
    · simp [h1, h2]

lemma krawTridiag_mulVec_apply (n r : ℕ) (v : Fin (r + 1) → ℝ) (s : Fin (r + 1)) :
    (krawTridiag n r).mulVec v s =
      (if h : s.val + 1 ≤ r then
          Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) * v ⟨s.val + 1, by omega⟩
        else 0) +
      (if h : 0 < s.val then
          Real.sqrt ((s.val * (n - (s.val - 1)) : ℕ) : ℝ) * v ⟨s.val - 1, by omega⟩
        else 0) := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ t : Fin (r + 1),
      krawTridiag n r s t * v t =
      (if t.val = s.val + 1 then Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) * v t else 0) +
      (if t.val + 1 = s.val then Real.sqrt (((t.val + 1) * (n - t.val) : ℕ) : ℝ) * v t else 0) := by
    intro t
    simp only [krawTridiag]
    by_cases h1 : s.val + 1 = t.val
    · have h2 : ¬(t.val + 1 = s.val) := by omega
      simp [h1, h2]
    · by_cases h2 : t.val + 1 = s.val
      · have h1' : ¬(t.val = s.val + 1) := by omega
        simp [h1, h1', h2]
      · have h1' : ¬(t.val = s.val + 1) := by omega
        simp [h1, h1', h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · by_cases h : s.val + 1 ≤ r
    · rw [dif_pos h, Finset.sum_eq_single ⟨s.val + 1, by omega⟩]
      · simp
      · intro t _ ht
        have : t.val ≠ s.val + 1 := fun hv => ht (Fin.ext hv)
        simp [this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [dif_neg h]
      refine Finset.sum_eq_zero fun t _ => ?_
      have : t.val ≠ s.val + 1 := by omega
      simp [this]
  · by_cases h : 0 < s.val
    · rw [dif_pos h, Finset.sum_eq_single ⟨s.val - 1, by omega⟩]
      · have hEq : s.val - 1 + 1 = s.val := by omega
        simp [hEq]
      · intro t _ ht
        have : ¬(t.val + 1 = s.val) := fun hv => ht (Fin.ext (show t.val = s.val - 1 by omega))
        simp [this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [dif_neg h]
      refine Finset.sum_eq_zero fun t _ => ?_
      have : ¬(t.val + 1 = s.val) := by omega
      simp [this]

lemma choose_ratio_sqrt (n s : ℕ) (hs : s < n) :
    Real.sqrt (((s + 1) * (n - s) : ℕ) : ℝ) / Real.sqrt ((n.choose (s + 1) : ℕ) : ℝ) =
      ((s + 1 : ℕ) : ℝ) / Real.sqrt ((n.choose s : ℕ) : ℝ) := by
  have hc1 : 0 < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt hs))
  have hc2 : 0 < (n.choose (s + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs)
  have hrel : (n.choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
      (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) := by
    have hnat := Nat.choose_succ_right_eq n s
    have hnat' : n.choose (s + 1) * (s + 1) = n.choose s * (n - s) := by omega
    exact_mod_cast hnat'
  have hs1 : 0 < ((s + 1 : ℕ) : ℝ) := by positivity
  have hns : 0 < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr hc2)) (ne_of_gt (Real.sqrt_pos.mpr hc1))]
  have hnonneg1 : 0 ≤ Real.sqrt (((s + 1) * (n - s) : ℕ) : ℝ) * Real.sqrt (n.choose s : ℝ) :=
    by positivity
  have hnonneg2 : 0 ≤ ((s + 1 : ℕ) : ℝ) * Real.sqrt (n.choose (s + 1) : ℝ) := by positivity
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ ((s + 1) * (n - s) : ℕ) by positivity),
    Real.sq_sqrt hc1.le, Real.sq_sqrt hc2.le,
    sq_nonneg (Real.sqrt (((s + 1) * (n - s) : ℕ) : ℝ) * Real.sqrt (n.choose s : ℝ) -
      ((s + 1 : ℕ) : ℝ) * Real.sqrt (n.choose (s + 1) : ℝ)),
    show (((s + 1) * (n - s) : ℕ) : ℝ) * (n.choose s : ℝ) =
      (((s + 1 : ℕ) : ℝ) ^ 2) * (n.choose (s + 1) : ℝ) by
        push_cast at hrel ⊢; nlinarith [hrel]]

lemma choose_ratio_sqrt_prev (n s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    Real.sqrt ((s * (n - (s - 1)) : ℕ) : ℝ) / Real.sqrt ((n.choose (s - 1) : ℕ) : ℝ) =
      ((n - s + 1 : ℕ) : ℝ) / Real.sqrt ((n.choose s : ℕ) : ℝ) := by
  have hc1 : 0 < (n.choose (s - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc2 : 0 < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsn)
  have hrel : (n.choose s : ℝ) * (s : ℝ) =
      (n.choose (s - 1) : ℝ) * ((n - (s - 1) : ℕ) : ℝ) := by
    have hnat := Nat.choose_succ_right_eq n (s - 1)
    have hs_eq : s - 1 + 1 = s := by omega
    rw [hs_eq] at hnat
    exact_mod_cast hnat
  have hns_eq : n - s + 1 = n - (s - 1) := by omega
  rw [hns_eq, div_eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr hc1)) (ne_of_gt (Real.sqrt_pos.mpr hc2))]
  have hnonneg1 : 0 ≤ Real.sqrt ((s * (n - (s - 1)) : ℕ) : ℝ) * Real.sqrt (n.choose s : ℝ) :=
    by positivity
  have hnonneg2 : 0 ≤ ((n - (s - 1) : ℕ) : ℝ) * Real.sqrt (n.choose (s - 1) : ℝ) := by positivity
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (s * (n - (s - 1)) : ℕ) by positivity),
    Real.sq_sqrt hc1.le, Real.sq_sqrt hc2.le,
    sq_nonneg (Real.sqrt ((s * (n - (s - 1)) : ℕ) : ℝ) * Real.sqrt (n.choose s : ℝ) -
      ((n - (s - 1) : ℕ) : ℝ) * Real.sqrt (n.choose (s - 1) : ℝ)),
    show ((s * (n - (s - 1)) : ℕ) : ℝ) * (n.choose s : ℝ) =
      (((n - (s - 1) : ℕ) : ℝ) ^ 2) * (n.choose (s - 1) : ℝ) by
        push_cast at hrel ⊢; nlinarith [hrel]]

/-- Normalized Krawtchouk vector `v_s(w) = C(n, s)^{-1/2} K_s^{(n)}(w)`. -/
noncomputable def krawVec (n r : ℕ) (w : ℝ) : Fin (r + 1) → ℝ :=
  fun s => (krawtchoukPoly n s.val).eval w / Real.sqrt ((n.choose s.val : ℕ) : ℝ)

lemma krawVec_zero (n r : ℕ) (w : ℝ) : krawVec n r w ⟨0, Nat.zero_lt_succ r⟩ = 1 := by
  simp [krawVec, krawtchoukPoly, choosePoly, fallingPoly]

lemma krawTridiag_mulVec_krawVec (n r : ℕ) (hn : 1 ≤ n) (hrn : r ≤ n - 1) (w : ℝ) (s : Fin (r + 1)) :
    (krawTridiag n r).mulVec (krawVec n r w) s =
      ((n : ℝ) - 2 * w) * krawVec n r w s -
      (if s.val = r then
        Real.sqrt (((r + 1) * (n - r) : ℕ) : ℝ) *
          ((krawtchoukPoly n (r + 1)).eval w / Real.sqrt ((n.choose (r + 1) : ℕ) : ℝ))
       else 0) := by
  rw [krawTridiag_mulVec_apply]
  have hs_lt_n : s.val < n := by have := s.isLt; omega
  have hrec := krawtchouk_recurrence n s.val hs_lt_n w
  have hc_pos : 0 < Real.sqrt ((n.choose s.val : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt hs_lt_n)))
  have hprev : (if h : 0 < s.val then
        Real.sqrt ((s.val * (n - (s.val - 1)) : ℕ) : ℝ) * krawVec n r w ⟨s.val - 1, by omega⟩
      else 0) =
      (if s.val = 0 then 0 else ((n - s.val + 1 : ℕ) : ℝ) * (krawtchoukPoly n (s.val - 1)).eval w) /
        Real.sqrt ((n.choose s.val : ℕ) : ℝ) := by
    by_cases h0 : s.val = 0
    · simp [h0]
    · have hpos : 0 < s.val := Nat.pos_of_ne_zero h0
      rw [dif_pos hpos, if_neg h0]
      simp only [krawVec]
      have hrat := choose_ratio_sqrt_prev n s.val hpos (le_of_lt hs_lt_n)
      calc
        Real.sqrt ((s.val * (n - (s.val - 1)) : ℕ) : ℝ) *
            ((krawtchoukPoly n (s.val - 1)).eval w / Real.sqrt ((n.choose (s.val - 1) : ℕ) : ℝ))
          = (Real.sqrt ((s.val * (n - (s.val - 1)) : ℕ) : ℝ) / Real.sqrt ((n.choose (s.val - 1) : ℕ) : ℝ)) *
            (krawtchoukPoly n (s.val - 1)).eval w := by ring
        _ = (((n - s.val + 1 : ℕ) : ℝ) / Real.sqrt ((n.choose s.val : ℕ) : ℝ)) *
            (krawtchoukPoly n (s.val - 1)).eval w := by rw [hrat]
        _ = ((n - s.val + 1 : ℕ) : ℝ) * (krawtchoukPoly n (s.val - 1)).eval w /
            Real.sqrt ((n.choose s.val : ℕ) : ℝ) := by ring
  rw [hprev]
  have hrat_next := choose_ratio_sqrt n s.val hs_lt_n
  by_cases hsr : s.val = r
  · have hnot : ¬(s.val + 1 ≤ r) := by omega
    rw [dif_neg hnot, if_pos hsr, zero_add]
    simp only [krawVec]
    have hrat_r := choose_ratio_sqrt n r (by omega)
    have hterm : Real.sqrt (((r + 1) * (n - r) : ℕ) : ℝ) *
        ((krawtchoukPoly n (r + 1)).eval w / Real.sqrt ((n.choose (r + 1) : ℕ) : ℝ)) =
        ((r + 1 : ℕ) : ℝ) * (krawtchoukPoly n (r + 1)).eval w /
          Real.sqrt ((n.choose r : ℕ) : ℝ) := by
      calc
        Real.sqrt (((r + 1) * (n - r) : ℕ) : ℝ) *
            ((krawtchoukPoly n (r + 1)).eval w / Real.sqrt ((n.choose (r + 1) : ℕ) : ℝ))
          = (Real.sqrt (((r + 1) * (n - r) : ℕ) : ℝ) / Real.sqrt ((n.choose (r + 1) : ℕ) : ℝ)) *
            (krawtchoukPoly n (r + 1)).eval w := by ring
        _ = (((r + 1 : ℕ) : ℝ) / Real.sqrt ((n.choose r : ℕ) : ℝ)) *
            (krawtchoukPoly n (r + 1)).eval w := by rw [hrat_r]
        _ = ((r + 1 : ℕ) : ℝ) * (krawtchoukPoly n (r + 1)).eval w /
            Real.sqrt ((n.choose r : ℕ) : ℝ) := by ring
    rw [hterm]
    rw [hsr] at hrec hc_pos ⊢
    have hcne : Real.sqrt ((n.choose r : ℕ) : ℝ) ≠ 0 := ne_of_gt hc_pos
    field_simp
    linarith
  · have hle : s.val + 1 ≤ r := by omega
    rw [dif_pos hle, if_neg hsr, sub_zero]
    simp only [krawVec]
    have hterm : Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) *
        ((krawtchoukPoly n (s.val + 1)).eval w / Real.sqrt ((n.choose (s.val + 1) : ℕ) : ℝ)) =
        ((s.val + 1 : ℕ) : ℝ) * (krawtchoukPoly n (s.val + 1)).eval w /
          Real.sqrt ((n.choose s.val : ℕ) : ℝ) := by
      calc
        Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) *
            ((krawtchoukPoly n (s.val + 1)).eval w / Real.sqrt ((n.choose (s.val + 1) : ℕ) : ℝ))
          = (Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) / Real.sqrt ((n.choose (s.val + 1) : ℕ) : ℝ)) *
            (krawtchoukPoly n (s.val + 1)).eval w := by ring
        _ = (((s.val + 1 : ℕ) : ℝ) / Real.sqrt ((n.choose s.val : ℕ) : ℝ)) *
            (krawtchoukPoly n (s.val + 1)).eval w := by rw [hrat_next]
        _ = ((s.val + 1 : ℕ) : ℝ) * (krawtchoukPoly n (s.val + 1)).eval w /
            Real.sqrt ((n.choose s.val : ℕ) : ℝ) := by ring
    rw [hterm]
    have hcne : Real.sqrt ((n.choose s.val : ℕ) : ℝ) ≠ 0 := ne_of_gt hc_pos
    field_simp
    linarith

/-- Any eigenvector `u` of `K_{n, r}` for eigenvalue `n - 2w` is a scalar multiple of `krawVec n r w`. -/
lemma krawTridiag_eigenvector_unique (n r : ℕ) (hn : 1 ≤ n) (hrn : r ≤ n - 1) (w : ℝ)
    (u : Fin (r + 1) → ℝ)
    (hu : (krawTridiag n r).mulVec u = ((n : ℝ) - 2 * w) • u) :
    u = u ⟨0, Nat.zero_lt_succ r⟩ • krawVec n r w := by
  have hstep : ∀ k (hk : k ≤ r),
      u ⟨k, by omega⟩ = u ⟨0, Nat.zero_lt_succ r⟩ * krawVec n r w ⟨k, by omega⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkr
      cases k with
      | zero => rw [krawVec_zero, mul_one]
      | succ k' =>
        have hk_le : k' ≤ r := by omega
        have hrow_u := congrFun hu ⟨k', by omega⟩
        have hrow_v := krawTridiag_mulVec_krawVec n r hn hrn w ⟨k', by omega⟩
        have hkr_ne : k' ≠ r := by omega
        rw [if_neg hkr_ne, sub_zero] at hrow_v
        rw [krawTridiag_mulVec_apply] at hrow_u hrow_v
        simp only [Pi.smul_apply, smul_eq_mul, dif_pos hkr] at hrow_u hrow_v
        have hcoef_pos : 0 < Real.sqrt (((k' + 1) * (n - k') : ℕ) : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos k') (by omega)))
        have hprev_eq : (if h : 0 < k' then
              Real.sqrt ((k' * (n - (k' - 1)) : ℕ) : ℝ) * u ⟨k' - 1, by omega⟩ else 0) =
            u ⟨0, Nat.zero_lt_succ r⟩ * (if h : 0 < k' then
              Real.sqrt ((k' * (n - (k' - 1)) : ℕ) : ℝ) * krawVec n r w ⟨k' - 1, by omega⟩ else 0) := by
          by_cases h0 : 0 < k'
          · rw [dif_pos h0, dif_pos h0, ih (k' - 1) (by omega) (by omega)]; ring
          · simp [h0]
        rw [hprev_eq, ih k' (by omega) hk_le] at hrow_u
        have hmul_v := congrArg (u ⟨0, Nat.zero_lt_succ r⟩ * ·) hrow_v
        have hmul : Real.sqrt (((k' + 1) * (n - k') : ℕ) : ℝ) * u ⟨k' + 1, by omega⟩ =
            Real.sqrt (((k' + 1) * (n - k') : ℕ) : ℝ) *
              (u ⟨0, Nat.zero_lt_succ r⟩ * krawVec n r w ⟨k' + 1, by omega⟩) := by
          linarith
        exact mul_left_cancel₀ (ne_of_gt hcoef_pos) hmul
  funext s
  exact hstep s.val (Nat.lt_succ_iff.mp s.isLt)

lemma krawTridiag_eigenvalue_iff (n r : ℕ) (hn : 1 ≤ n) (hrn : r ≤ n - 1) (w : ℝ) :
    (∃ v : Fin (r + 1) → ℝ, v ≠ 0 ∧ (krawTridiag n r).mulVec v = ((n : ℝ) - 2 * w) • v) ↔
      (krawtchoukPoly n (r + 1)).eval w = 0 := by
  constructor
  · rintro ⟨u, hu_ne, hu⟩
    have huniq := krawTridiag_eigenvector_unique n r hn hrn w u hu
    have hu0 : u ⟨0, Nat.zero_lt_succ r⟩ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at huniq
      exact hu_ne huniq
    have hrow := congrFun hu ⟨r, Nat.lt_succ_self r⟩
    rw [huniq] at hrow
    have hlin : (krawTridiag n r).mulVec (u ⟨0, Nat.zero_lt_succ r⟩ • krawVec n r w) =
        u ⟨0, Nat.zero_lt_succ r⟩ • (krawTridiag n r).mulVec (krawVec n r w) :=
      Matrix.mulVec_smul _ _ _
    have hrow' := congrFun hlin ⟨r, Nat.lt_succ_self r⟩
    rw [hrow', Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      krawTridiag_mulVec_krawVec n r hn hrn w ⟨r, Nat.lt_succ_self r⟩, if_pos rfl] at hrow
    have h1 : 0 < Real.sqrt (((r + 1) * (n - r) : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos r) (by omega)))
    have h2 : 0 < Real.sqrt ((n.choose (r + 1) : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    have hzero : u ⟨0, Nat.zero_lt_succ r⟩ *
        (Real.sqrt (((r + 1) * (n - r) : ℕ) : ℝ) *
          ((krawtchoukPoly n (r + 1)).eval w / Real.sqrt ((n.choose (r + 1) : ℕ) : ℝ))) = 0 := by
      linarith
    rcases mul_eq_zero.mp hzero with h | h
    · exact (hu0 h).elim
    · rcases mul_eq_zero.mp h with h' | h'
      · exact (ne_of_gt h1 h').elim
      · exact (div_eq_zero_iff.mp h').resolve_right (ne_of_gt h2)
  · intro hroot
    refine ⟨krawVec n r w, ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨0, Nat.zero_lt_succ r⟩
      rw [krawVec_zero] at this
      norm_num at this
    · funext s
      rw [krawTridiag_mulVec_krawVec n r hn hrn w s, hroot, zero_div, mul_zero, ite_self, sub_zero]
      rfl

/-! ## Section 3: Walsh-Fourier Orthonormality and Strict Bound `|λ| < n` -/

/-- Walsh character `χ_A(z) = ∏_{i ∈ A} (-1)^{¬ z i}` on `Fin n → Bool`. -/
def walshChar {n : ℕ} (A : Finset (Fin n)) (z : Fin n → Bool) : ℝ :=
  ∏ i ∈ A, if z i then (1 : ℝ) else -1

lemma walshChar_mul {n : ℕ} (A B : Finset (Fin n)) (z : Fin n → Bool) :
    walshChar A z * walshChar B z = walshChar (symmDiff A B) z := by
  classical
  simp only [walshChar]
  have hsq : ∀ i : Fin n, (if z i then (1 : ℝ) else -1) * (if z i then (1 : ℝ) else -1) = 1 :=
    fun i => by cases z i <;> norm_num
  have h1 : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have h2 : B = (B \ A) ∪ (A ∩ B) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
  have hd1 : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have hd2 : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A
  have hd3 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hsym : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hpA : (∏ i ∈ A, if z i then (1 : ℝ) else -1) =
      (∏ i ∈ A \ B, if z i then (1 : ℝ) else -1) * (∏ i ∈ A ∩ B, if z i then (1 : ℝ) else -1) := by
    conv_lhs => rw [h1]
    exact Finset.prod_union hd1
  have hpB : (∏ i ∈ B, if z i then (1 : ℝ) else -1) =
      (∏ i ∈ B \ A, if z i then (1 : ℝ) else -1) * (∏ i ∈ A ∩ B, if z i then (1 : ℝ) else -1) := by
    conv_lhs => rw [h2]
    exact Finset.prod_union hd2
  rw [hsym, Finset.prod_union hd3, hpA, hpB]
  have hinter : (∏ i ∈ A ∩ B, if z i then (1 : ℝ) else -1) *
      (∏ i ∈ A ∩ B, if z i then (1 : ℝ) else -1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hsq i
  calc
    ((∏ i ∈ A \ B, if z i then (1 : ℝ) else -1) * (∏ i ∈ A ∩ B, if z i then (1 : ℝ) else -1)) *
      ((∏ i ∈ B \ A, if z i then (1 : ℝ) else -1) * (∏ i ∈ A ∩ B, if z i then (1 : ℝ) else -1))
      = (∏ i ∈ A \ B, if z i then (1 : ℝ) else -1) * (∏ i ∈ B \ A, if z i then (1 : ℝ) else -1) *
        ((∏ i ∈ A ∩ B, if z i then (1 : ℝ) else -1) * (∏ i ∈ A ∩ B, if z i then (1 : ℝ) else -1)) := by ring
    _ = (∏ i ∈ A \ B, if z i then (1 : ℝ) else -1) * (∏ i ∈ B \ A, if z i then (1 : ℝ) else -1) := by
        rw [hinter, mul_one]

lemma sum_walshChar {n : ℕ} (S : Finset (Fin n)) :
    ∑ z : Fin n → Bool, walshChar S z = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  classical
  by_cases hS : S = ∅
  · subst hS
    simp [walshChar]
  · rw [if_neg hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun z => Function.update z i (!z i)
        invFun := fun z => Function.update z i (!z i)
        left_inv := fun z => by
          funext j; by_cases h : j = i
          · subst h; simp
          · simp [h]
        right_inv := fun z => by
          funext j; by_cases h : j = i
          · subst h; simp
          · simp [h] }
    have hneg : ∀ z : Fin n → Bool, walshChar S (flip z) = -walshChar S z := by
      intro z
      simp only [walshChar, flip]
      rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
      have hrest : ∏ x ∈ S.erase i, (if Function.update z i (!z i) x then (1 : ℝ) else -1) =
          ∏ x ∈ S.erase i, (if z x then (1 : ℝ) else -1) := by
        refine Finset.prod_congr rfl fun x hx => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      simp only [Equiv.coe_fn_mk]
      rw [hrest]
      simp only [Function.update_self]
      cases z i <;> simp <;> ring
    have hsum := Equiv.sum_comp flip (fun z => walshChar S z)
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum
    linarith

lemma sum_walshChar_mul {n : ℕ} (A B : Finset (Fin n)) :
    ∑ z : Fin n → Bool, walshChar A z * walshChar B z = if A = B then (2 : ℝ) ^ n else 0 := by
  simp_rw [walshChar_mul, sum_walshChar]
  by_cases h : A = B
  · simp [h, symmDiff_self]
  · have hne : symmDiff A B ≠ ∅ := fun hb => h (symmDiff_eq_bot.mp hb)
    simp [h, hne]

lemma sum_walshChar_edge {n : ℕ} (A B : Finset (Fin n)) (i : Fin n) :
    ∑ z : Fin n → Bool, walshChar {i} z * walshChar A z * walshChar B z =
      if symmDiff A B = {i} then (2 : ℝ) ^ n else 0 := by
  have h : ∀ z : Fin n → Bool,
      walshChar {i} z * walshChar A z * walshChar B z = walshChar {i} z * walshChar (symmDiff A B) z :=
    fun z => by rw [mul_assoc, walshChar_mul]
  simp_rw [h, sum_walshChar_mul]
  by_cases heq : symmDiff A B = {i}
  · simp [heq]
  · have hne : ({i} : Finset (Fin n)) ≠ symmDiff A B := Ne.symm heq
    simp [heq, hne]

/-- Layer-symmetric quadratic form identity on the truncated hypercube `Q_n^{≤ r}`:
for any `u : Fin (r + 1) → ℝ`, the `S_n`-invariant lift `v_A = C(n, |A|)^{-1/2} u_{|A|}`
satisfies `‖v‖₂² = ‖u‖₂²` and `vᵀ A₁(Q_n^{≤ r}) v = uᵀ K_{n, r} u`. -/
lemma symm_lift_quad_form (n r : ℕ) (hn : 1 ≤ n) (hrn : r ≤ n - 1) (u : Fin (r + 1) → ℝ) :
    let v : SubsetsLe n r → ℝ :=
      fun A => u ⟨A.val.card, Nat.lt_succ_of_le A.property⟩ /
        Real.sqrt ((n.choose A.val.card : ℕ) : ℝ)
    (∑ A : SubsetsLe n r, (v A) ^ 2 = ∑ s : Fin (r + 1), (u s) ^ 2) ∧
    (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
        v A * weightedCubeAdj n r (fun _ => 1) A B * v B =
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), u a * krawTridiag n r a b * u b) := by
  intro v
  have hnorm : ∑ A : SubsetsLe n r, (v A) ^ 2 = ∑ s : Fin (r + 1), (u s) ^ 2 := by
    have hgroup : ∀ (G : SubsetsLe n r → ℝ),
        ∑ A : SubsetsLe n r, G A =
          ∑ s : Fin (r + 1), ∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val), G A := by
      intro G
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (SubsetsLe n r)))
        (t := (Finset.univ : Finset (Fin (r + 1))))
        (g := fun A : SubsetsLe n r => (⟨A.val.card, Nat.lt_succ_of_le A.property⟩ : Fin (r + 1)))
        (fun _ _ => Finset.mem_univ _) G
      rw [← hfib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have heq : (Finset.univ : Finset (SubsetsLe n r)).filter
          (fun A : SubsetsLe n r => (⟨A.val.card, Nat.lt_succ_of_le A.property⟩ : Fin (r + 1)) = s) =
          (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val) := by
        ext A; simp [Fin.ext_iff]
      rw [heq]
    rw [hgroup]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hcard_f : ((Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val)).card =
        n.choose s.val := by
      have hbij : ((Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val)).image Subtype.val =
          Finset.powersetCard s.val Finset.univ := by
        ext A
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · rintro ⟨⟨B, _⟩, hB, rfl⟩; exact hB
        · intro hA; exact ⟨⟨A, by omega⟩, hA, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hconst : ∀ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val),
        (v A) ^ 2 = (u s) ^ 2 / (n.choose s.val : ℝ) := by
      intro A hA
      have hAs : A.val.card = s.val := (Finset.mem_filter.mp hA).2
      have hfin : (⟨A.val.card, Nat.lt_succ_of_le A.property⟩ : Fin (r + 1)) = s := Fin.ext hAs
      simp only [v, hfin, hAs, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_f, nsmul_eq_mul]
    have hcpos : (n.choose s.val : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
    field_simp
  have hquad : ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
        v A * weightedCubeAdj n r (fun _ => 1) A B * v B =
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), u a * krawTridiag n r a b * u b := by
    have hpair : ∀ (A B : SubsetsLe n r),
        weightedCubeAdj n r (fun _ => 1) A B =
        if (A.val ⊂ B.val ∧ B.val.card = A.val.card + 1) ∨
           (B.val ⊂ A.val ∧ A.val.card = B.val.card + 1) then 1 else 0 := by
      intro A B
      simp only [weightedCubeAdj]
      by_cases hex : ∃ i : Fin n, symmDiff A.val B.val = {i}
      · rcases hex with ⟨i, hi⟩
        have hsum1 : (∑ j : Fin n, if symmDiff A.val B.val = {j} then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro j _ hji
            have : symmDiff A.val B.val ≠ {j} := by
              rw [hi]; intro heq; exact hji (Finset.singleton_injective heq).symm
            simp [this]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hsum1]
        have hcond : (A.val ⊂ B.val ∧ B.val.card = A.val.card + 1) ∨
            (B.val ⊂ A.val ∧ A.val.card = B.val.card + 1) := by
          by_cases hiA : i ∈ A.val
          · right
            have hiB : i ∉ B.val := by
              have hmem : i ∈ symmDiff A.val B.val := by rw [hi]; simp
              rw [Finset.mem_symmDiff] at hmem
              rcases hmem with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact (h hiA).elim
            have hAeq : A.val = insert i B.val := by
              ext j
              have hmem : j ∈ symmDiff A.val B.val ↔ j = i := by rw [hi]; simp
              rw [Finset.mem_symmDiff] at hmem
              simp only [Finset.mem_insert]
              by_cases hji : j = i
              · subst hji; simp [hiA]
              · have := hmem.not.mpr hji; tauto
            refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨by rw [hAeq]; exact Finset.subset_insert i B.val,
              fun heq => hiB (heq ▸ hiA)⟩, ?_⟩
            rw [hAeq, Finset.card_insert_of_notMem hiB]
          · left
            have hiB : i ∈ B.val := by
              have hmem : i ∈ symmDiff A.val B.val := by rw [hi]; simp
              rw [Finset.mem_symmDiff] at hmem
              rcases hmem with ⟨h, _⟩ | ⟨h, _⟩
              · exact (hiA h).elim
              · exact h
            have hBeq : B.val = insert i A.val := by
              ext j
              have hmem : j ∈ symmDiff A.val B.val ↔ j = i := by rw [hi]; simp
              rw [Finset.mem_symmDiff] at hmem
              simp only [Finset.mem_insert]
              by_cases hji : j = i
              · subst hji; simp [hiB]
              · have := hmem.not.mpr hji; tauto
            refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨by rw [hBeq]; exact Finset.subset_insert i A.val,
              fun heq => hiA (heq.symm ▸ hiB)⟩, ?_⟩
            rw [hBeq, Finset.card_insert_of_notMem hiA]
        rw [if_pos hcond]
      · push Not at hex
        have hsum0 : (∑ j : Fin n, if symmDiff A.val B.val = {j} then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hex j]
        rw [hsum0]
        have hnot : ¬((A.val ⊂ B.val ∧ B.val.card = A.val.card + 1) ∨
            (B.val ⊂ A.val ∧ A.val.card = B.val.card + 1)) := by
          rintro (⟨hss, hcard⟩ | ⟨hss, hcard⟩)
          · have hsdiff : (B.val \ A.val).card = 1 := by
              rw [Finset.card_sdiff_of_subset hss.subset]; omega
            obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hsdiff
            refine hex i ?_
            have h1 : A.val \ B.val = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hss.subset
            change (A.val \ B.val) ∪ (B.val \ A.val) = {i}
            rw [h1, Finset.empty_union, hi]
          · have hsdiff : (A.val \ B.val).card = 1 := by
              rw [Finset.card_sdiff_of_subset hss.subset]; omega
            obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hsdiff
            refine hex i ?_
            have h1 : B.val \ A.val = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hss.subset
            change (A.val \ B.val) ∪ (B.val \ A.val) = {i}
            rw [h1, Finset.union_empty, hi]
        rw [if_neg hnot]
    -- Count directed edges between layer `a` and layer `b`
    have hsplit_AB : ∀ (G : SubsetsLe n r → SubsetsLe n r → ℝ),
        ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, G A B =
        ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
          ∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val),
          ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = b.val), G A B := by
      intro G
      have hf1 : ∀ (H : SubsetsLe n r → ℝ),
          ∑ A : SubsetsLe n r, H A =
          ∑ a : Fin (r + 1), ∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val), H A := by
        intro H
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (SubsetsLe n r)))
          (t := (Finset.univ : Finset (Fin (r + 1))))
          (g := fun A : SubsetsLe n r => (⟨A.val.card, Nat.lt_succ_of_le A.property⟩ : Fin (r + 1)))
          (fun _ _ => Finset.mem_univ _) H
        rw [← hfib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have heq : (Finset.univ : Finset (SubsetsLe n r)).filter
            (fun A : SubsetsLe n r => (⟨A.val.card, Nat.lt_succ_of_le A.property⟩ : Fin (r + 1)) = a) =
            (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val) := by
          ext A; simp [Fin.ext_iff]
        rw [heq]
      rw [hf1]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [hf1]
      exact Finset.sum_comm
    rw [hsplit_AB]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hcount_up : ∀ (s : Fin (r + 1)) (hs : s.val + 1 ≤ r),
        ∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val),
        ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = s.val + 1),
          weightedCubeAdj n r (fun _ => 1) A B =
        ((n.choose s.val * (n - s.val) : ℕ) : ℝ) := by
      intro s hs
      have hinner : ∀ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val),
          ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = s.val + 1),
            weightedCubeAdj n r (fun _ => 1) A B = ((n - s.val : ℕ) : ℝ) := by
        intro A hA
        have hAs : A.val.card = s.val := (Finset.mem_filter.mp hA).2
        have hterm' : ∀ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = s.val + 1),
            weightedCubeAdj n r (fun _ => 1) A B = if A.val ⊂ B.val then 1 else 0 := by
          intro B hB
          have hBs : B.val.card = s.val + 1 := (Finset.mem_filter.mp hB).2
          rw [hpair]
          have hnot : ¬(s.val = s.val + 1 + 1) := by omega
          simp only [hAs, hBs, hnot, and_false, or_false, and_true]
        rw [Finset.sum_congr rfl hterm', Finset.sum_boole]
        have hcard_eq : (((Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = s.val + 1)).filter
            (fun B => A.val ⊂ B.val)).card = n - s.val := by
          have hbij : (Finset.univ \ A.val).image (fun i : Fin n =>
              (⟨insert i A.val, by
                have h := Finset.card_insert_le i A.val; omega⟩ : SubsetsLe n r)) =
              ((Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = s.val + 1)).filter
                (fun B => A.val ⊂ B.val) := by
            ext B
            simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_filter]
            constructor
            · rintro ⟨i, hiA, rfl⟩
              exact ⟨by rw [Finset.card_insert_of_notMem hiA, hAs],
                Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert i A.val,
                  fun heq => hiA (heq ▸ Finset.mem_insert_self i A.val)⟩⟩
            · rintro ⟨hBcard, hss⟩
              have hsd : (B.val \ A.val).card = 1 := by
                rw [Finset.card_sdiff_of_subset hss.subset, hBcard, hAs]; omega
              obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hsd
              have hiB : i ∈ B.val \ A.val := by rw [hi]; simp
              have hiA : i ∉ A.val := (Finset.mem_sdiff.mp hiB).2
              refine ⟨i, hiA, Subtype.ext ?_⟩
              ext j
              simp only [Finset.mem_insert]
              by_cases hjA : j ∈ A.val
              · simp [hjA, hss.subset hjA]
              · have : j ∈ B.val ↔ j ∈ B.val \ A.val := by simp [hjA]
                rw [this, hi, Finset.mem_singleton]; simp [hjA]
          rw [← hbij, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, hAs]
          intro i hi j hj hij
          have hval : insert i A.val = insert j A.val := congrArg Subtype.val hij
          have hiA : i ∉ A.val := (Finset.mem_sdiff.mp hi).2
          have : i ∈ insert j A.val := hval ▸ Finset.mem_insert_self i A.val
          exact (Finset.mem_insert.mp this).resolve_right hiA
        rw [hcard_eq]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
      have hcard_f : ((Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val)).card =
          n.choose s.val := by
        have hbij : ((Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val)).image Subtype.val =
            Finset.powersetCard s.val Finset.univ := by
          ext A
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard, Finset.subset_univ]
          constructor
          · rintro ⟨⟨B, _⟩, hB, rfl⟩; exact hB
          · intro hA; exact ⟨⟨A, by omega⟩, hA, rfl⟩
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard_f, Nat.cast_mul]
    have hfactor : ∀ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val),
        ∀ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = b.val),
        v A * weightedCubeAdj n r (fun _ => 1) A B * v B =
        (u a * u b / (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ))) *
          weightedCubeAdj n r (fun _ => 1) A B := by
      intro A hA B hB
      have hAa : A.val.card = a.val := (Finset.mem_filter.mp hA).2
      have hBb : B.val.card = b.val := (Finset.mem_filter.mp hB).2
      have hfa : (⟨A.val.card, Nat.lt_succ_of_le A.property⟩ : Fin (r + 1)) = a := Fin.ext hAa
      have hfb : (⟨B.val.card, Nat.lt_succ_of_le B.property⟩ : Fin (r + 1)) = b := Fin.ext hBb
      simp only [v, hfa, hfb, hAa, hBb]; ring
    have hpulled : (∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val),
        ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = b.val),
          v A * weightedCubeAdj n r (fun _ => 1) A B * v B) =
        (u a * u b / (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ))) *
        (∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val),
         ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = b.val),
          weightedCubeAdj n r (fun _ => 1) A B) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun B hB => hfactor A hA B hB
    rw [hpulled]
    by_cases h1 : a.val + 1 = b.val
    · have hle : a.val + 1 ≤ r := by omega
      have hcnt := hcount_up a hle
      rw [h1] at hcnt
      rw [hcnt]
      rw [krawTridiag, if_pos h1]
      have hca : 0 < (n.choose a.val : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hcb : 0 < (n.choose b.val : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hrel : (n.choose b.val : ℝ) * ((a.val + 1 : ℕ) : ℝ) =
          (n.choose a.val : ℝ) * ((n - a.val : ℕ) : ℝ) := by
        rw [← h1]
        exact_mod_cast (Nat.choose_succ_right_eq n a.val)
      have hsqrt_id : ((n.choose a.val * (n - a.val) : ℕ) : ℝ) /
          (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ)) =
          Real.sqrt (((a.val + 1) * (n - a.val) : ℕ) : ℝ) := by
        rw [div_eq_iff (mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hca)) (ne_of_gt (Real.sqrt_pos.mpr hcb)))]
        have hnn1 : 0 ≤ ((n.choose a.val * (n - a.val) : ℕ) : ℝ) := by positivity
        have hnn2 : 0 ≤ Real.sqrt (((a.val + 1) * (n - a.val) : ℕ) : ℝ) *
            (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ)) := by positivity
        have hsq : (Real.sqrt (((a.val + 1) * (n - a.val) : ℕ) : ℝ) *
            (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ))) ^ 2 =
            (((n.choose a.val * (n - a.val) : ℕ) : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hca.le, Real.sq_sqrt hcb.le]
          rw [Nat.cast_mul, Nat.cast_mul]
          calc (((a.val + 1 : ℕ) : ℝ) * ((n - a.val : ℕ) : ℝ)) *
                ((n.choose a.val : ℝ) * (n.choose b.val : ℝ))
              = ((n.choose a.val : ℝ) * ((n - a.val : ℕ) : ℝ)) *
                ((n.choose b.val : ℝ) * ((a.val + 1 : ℕ) : ℝ)) := by ring
            _ = ((n.choose a.val : ℝ) * ((n - a.val : ℕ) : ℝ)) ^ 2 := by rw [hrel]; ring
        nlinarith [sq_nonneg (((n.choose a.val * (n - a.val) : ℕ) : ℝ) -
          Real.sqrt (((a.val + 1) * (n - a.val) : ℕ) : ℝ) *
            (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ)))]
      calc
        (u a * u b / (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ))) *
            ((n.choose a.val * (n - a.val) : ℕ) : ℝ)
          = u a * u b * (((n.choose a.val * (n - a.val) : ℕ) : ℝ) /
              (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ))) := by ring
        _ = u a * u b * Real.sqrt (((a.val + 1) * (n - a.val) : ℕ) : ℝ) := by rw [hsqrt_id]
        _ = u a * Real.sqrt (((a.val + 1) * (n - a.val) : ℕ) : ℝ) * u b := by ring
    · by_cases h2 : b.val + 1 = a.val
      · have hle : b.val + 1 ≤ r := by omega
        have hsym : ∀ A B : SubsetsLe n r,
            weightedCubeAdj n r (fun _ => 1) A B = weightedCubeAdj n r (fun _ => 1) B A := by
          intro A B; simp only [weightedCubeAdj, symmDiff_comm]
        have hswap :
            (∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val),
             ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = b.val),
               weightedCubeAdj n r (fun _ => 1) A B) =
            ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = b.val),
            ∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val),
              weightedCubeAdj n r (fun _ => 1) B A :=
          (Finset.sum_comm).trans
            (Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => hsym A B)
        rw [hswap]
        have hcnt := hcount_up b hle
        rw [h2] at hcnt
        rw [hcnt]
        rw [krawTridiag, if_neg h1, if_pos h2]
        have hca : 0 < (n.choose a.val : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hcb : 0 < (n.choose b.val : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hrel : (n.choose a.val : ℝ) * ((b.val + 1 : ℕ) : ℝ) =
            (n.choose b.val : ℝ) * ((n - b.val : ℕ) : ℝ) := by
          rw [← h2]
          exact_mod_cast (Nat.choose_succ_right_eq n b.val)
        have hsqrt_id : ((n.choose b.val * (n - b.val) : ℕ) : ℝ) /
            (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ)) =
            Real.sqrt (((b.val + 1) * (n - b.val) : ℕ) : ℝ) := by
          rw [div_eq_iff (mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hca)) (ne_of_gt (Real.sqrt_pos.mpr hcb)))]
          have hnn1 : 0 ≤ ((n.choose b.val * (n - b.val) : ℕ) : ℝ) := by positivity
          have hnn2 : 0 ≤ Real.sqrt (((b.val + 1) * (n - b.val) : ℕ) : ℝ) *
              (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ)) := by positivity
          have hsq : (Real.sqrt (((b.val + 1) * (n - b.val) : ℕ) : ℝ) *
              (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ))) ^ 2 =
              (((n.choose b.val * (n - b.val) : ℕ) : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hca.le, Real.sq_sqrt hcb.le]
            rw [Nat.cast_mul, Nat.cast_mul]
            calc (((b.val + 1 : ℕ) : ℝ) * ((n - b.val : ℕ) : ℝ)) *
                  ((n.choose a.val : ℝ) * (n.choose b.val : ℝ))
                = ((n.choose b.val : ℝ) * ((n - b.val : ℕ) : ℝ)) *
                  ((n.choose a.val : ℝ) * ((b.val + 1 : ℕ) : ℝ)) := by ring
              _ = ((n.choose b.val : ℝ) * ((n - b.val : ℕ) : ℝ)) ^ 2 := by rw [hrel]; ring
          nlinarith [sq_nonneg (((n.choose b.val * (n - b.val) : ℕ) : ℝ) -
            Real.sqrt (((b.val + 1) * (n - b.val) : ℕ) : ℝ) *
              (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ)))]
        calc
          (u a * u b / (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ))) *
              ((n.choose b.val * (n - b.val) : ℕ) : ℝ)
            = u a * u b * (((n.choose b.val * (n - b.val) : ℕ) : ℝ) /
                (Real.sqrt (n.choose a.val : ℝ) * Real.sqrt (n.choose b.val : ℝ))) := by ring
          _ = u a * u b * Real.sqrt (((b.val + 1) * (n - b.val) : ℕ) : ℝ) := by rw [hsqrt_id]
          _ = u a * Real.sqrt (((b.val + 1) * (n - b.val) : ℕ) : ℝ) * u b := by ring
      · simp only [krawTridiag, h1, h2, ↓reduceIte, mul_zero, zero_mul]
        have hzero : (∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val),
            ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = b.val),
              weightedCubeAdj n r (fun _ => 1) A B) = 0 := by
          refine Finset.sum_eq_zero fun A hA => Finset.sum_eq_zero fun B hB => ?_
          have hAa : A.val.card = a.val := (Finset.mem_filter.mp hA).2
          have hBb : B.val.card = b.val := (Finset.mem_filter.mp hB).2
          rw [hpair, if_neg]
          omega
        rw [hzero, mul_zero]
  exact ⟨hnorm, hquad⟩

/-- Every real eigenvalue `λ` of `K_{n, r}` (`1 ≤ r ≤ n - 1`) satisfies `|λ| < n`. -/
lemma krawTridiag_eigenvalue_abs_lt_n (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1)
    {lam : ℝ} {u : Fin (r + 1) → ℝ} (hu_ne : u ≠ 0)
    (heig : (krawTridiag n r).mulVec u = lam • u) :
    |lam| < (n : ℝ) := by
  have hlt_n : ∀ {μ : ℝ} {w : Fin (r + 1) → ℝ}, w ≠ 0 →
      (krawTridiag n r).mulVec w = μ • w → μ < (n : ℝ) := by
    intro μ w hw_ne hwe
    let v : SubsetsLe n r → ℝ :=
      fun A => w ⟨A.val.card, Nat.lt_succ_of_le A.property⟩ /
        Real.sqrt ((n.choose A.val.card : ℕ) : ℝ)
    let f : (Fin n → Bool) → ℝ := fun z => ∑ A : SubsetsLe n r, v A * walshChar A.val z
    have hsym := symm_lift_quad_form n r (by omega) hrn w
    dsimp only at hsym
    have hf_l2 : ∑ z : Fin n → Bool, (f z) ^ 2 = (2 : ℝ) ^ n * ∑ s : Fin (r + 1), (w s) ^ 2 := by
      have hexp : ∀ z : Fin n → Bool, (f z) ^ 2 =
          ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, v A * v B * (walshChar A.val z * walshChar B.val z) := by
        intro z
        simp only [f, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      trans ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
          v A * v B * ∑ z : Fin n → Bool, walshChar A.val z * walshChar B.val z
      · refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.mul_sum]
      · simp_rw [sum_walshChar_mul]
        have hdiag : ∀ A : SubsetsLe n r,
            (∑ B : SubsetsLe n r, v A * v B * if A.val = B.val then (2 : ℝ) ^ n else 0) =
            (2 : ℝ) ^ n * (v A) ^ 2 := by
          intro A
          rw [Finset.sum_eq_single A]
          · simp; ring
          · intro B _ hBA
            have : A.val ≠ B.val := fun h => hBA (Subtype.ext h.symm)
            simp [this]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp_rw [hdiag]
        rw [← Finset.mul_sum, hsym.1]
    have hf_quad : ∑ z : Fin n → Bool, (∑ i : Fin n, walshChar {i} z) * (f z) ^ 2 =
        (2 : ℝ) ^ n * ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), w a * krawTridiag n r a b * w b := by
      have hexp : ∀ z : Fin n → Bool, (∑ i : Fin n, walshChar {i} z) * (f z) ^ 2 =
          ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
            v A * v B * ∑ i : Fin n, walshChar {i} z * walshChar A.val z * walshChar B.val z := by
        intro z
        have hf2 : (f z) ^ 2 = ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
            v A * v B * (walshChar A.val z * walshChar B.val z) := by
          simp only [f, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun B _ => by ring
        rw [hf2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      trans ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
          v A * v B * ∑ i : Fin n, ∑ z : Fin n → Bool,
            walshChar {i} z * walshChar A.val z * walshChar B.val z
      · refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
      · simp_rw [sum_walshChar_edge]
        have hstep : ∀ A B : SubsetsLe n r,
            v A * v B * (∑ i : Fin n, if symmDiff A.val B.val = {i} then (2 : ℝ) ^ n else 0) =
            (2 : ℝ) ^ n * (v A * weightedCubeAdj n r (fun _ => 1) A B * v B) := by
          intro A B
          simp only [weightedCubeAdj]
          have : (∑ i : Fin n, if symmDiff A.val B.val = {i} then (2 : ℝ) ^ n else 0) =
              (2 : ℝ) ^ n * ∑ i : Fin n, if symmDiff A.val B.val = {i} then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          rw [this]; ring
        simp_rw [hstep]
        have hpull : (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
            (2 : ℝ) ^ n * (v A * weightedCubeAdj n r (fun _ => 1) A B * v B)) =
            (2 : ℝ) ^ n * ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
              v A * weightedCubeAdj n r (fun _ => 1) A B * v B := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => by rw [Finset.mul_sum]
        rw [hpull, hsym.2]
    have hquad_w : ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), w a * krawTridiag n r a b * w b =
        μ * ∑ s : Fin (r + 1), (w s) ^ 2 := by
      have h1 : ∀ a : Fin (r + 1),
          (∑ b : Fin (r + 1), w a * krawTridiag n r a b * w b) =
          w a * ((krawTridiag n r).mulVec w a) := by
        intro a
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [h1, hwe, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hw_pos : 0 < ∑ s : Fin (r + 1), (w s) ^ 2 := by
      have hex : ∃ s, w s ≠ 0 := by
        by_contra h; push Not at h; exact hw_ne (funext h)
      rcases hex with ⟨s₀, hs₀⟩
      exact Finset.sum_pos' (fun s _ => sq_nonneg (w s)) ⟨s₀, Finset.mem_univ _, sq_pos_of_ne_zero hs₀⟩
    have hdiff_sum : ∑ z : Fin n → Bool, ((n : ℝ) - ∑ i : Fin n, walshChar {i} z) * (f z) ^ 2 =
        (2 : ℝ) ^ n * ((n : ℝ) - μ) * ∑ s : Fin (r + 1), (w s) ^ 2 := by
      have hsplit : ∀ z : Fin n → Bool,
          ((n : ℝ) - ∑ i : Fin n, walshChar {i} z) * (f z) ^ 2 =
          (n : ℝ) * (f z) ^ 2 - (∑ i : Fin n, walshChar {i} z) * (f z) ^ 2 := fun z => by ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hf_l2, hf_quad, hquad_w]
      ring
    have hterm_nonneg : ∀ z : Fin n → Bool,
        0 ≤ ((n : ℝ) - ∑ i : Fin n, walshChar {i} z) * (f z) ^ 2 := by
      intro z
      refine mul_nonneg ?_ (sq_nonneg _)
      have hle : ∑ i : Fin n, walshChar {i} z ≤ (n : ℝ) := by
        calc
          ∑ i : Fin n, walshChar {i} z ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by simp only [walshChar, Finset.prod_singleton]; cases z i <;> norm_num
          _ = (n : ℝ) := by simp
      linarith
    have hnonneg : 0 ≤ (2 : ℝ) ^ n * ((n : ℝ) - μ) * ∑ s : Fin (r + 1), (w s) ^ 2 := by
      rw [← hdiff_sum]; exact Finset.sum_nonneg fun z _ => hterm_nonneg z
    have hle_n : μ ≤ (n : ℝ) := by
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hprod : (0 : ℝ) < (2 : ℝ) ^ n * ∑ s : Fin (r + 1), (w s) ^ 2 := mul_pos h2n hw_pos
      nlinarith
    by_contra hge
    have hμn : μ = (n : ℝ) := le_antisymm hle_n (le_of_not_gt hge)
    rw [hμn, sub_self, mul_zero, zero_mul] at hdiff_sum
    have hall_zero : ∀ z : Fin n → Bool,
        ((n : ℝ) - ∑ i : Fin n, walshChar {i} z) * (f z) ^ 2 = 0 :=
      fun z => (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm_nonneg y)).mp hdiff_sum z (Finset.mem_univ z)
    have hf_zero_ne : ∀ z : Fin n → Bool, z ≠ (fun _ => true) → f z = 0 := by
      intro z hz
      have hex : ∃ i : Fin n, z i = false := by
        by_contra hall; push Not at hall
        exact hz (funext fun i => by cases h : z i; exact (hall i h).elim; rfl)
      rcases hex with ⟨i₀, hi₀⟩
      have hlt : ∑ i : Fin n, walshChar {i} z < (n : ℝ) := by
        have hle : ∑ i : Fin n, walshChar {i} z < ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_lt_sum (fun i _ => by
            simp only [walshChar, Finset.prod_singleton]; cases z i <;> norm_num)
            ⟨i₀, Finset.mem_univ _, by simp [walshChar, hi₀]⟩
        simpa using hle
      have h0 := hall_zero z
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · exact sq_eq_zero_iff.mp h
    have htop_orth : ∑ z : Fin n → Bool, walshChar Finset.univ z * f z = 0 := by
      simp only [f, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun A _ => ?_
      have hpull : ∑ z : Fin n → Bool, walshChar Finset.univ z * (v A * walshChar A.val z) =
          v A * ∑ z : Fin n → Bool, walshChar Finset.univ z * walshChar A.val z := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, sum_walshChar_mul]
      have hne : (Finset.univ : Finset (Fin n)) ≠ A.val := by
        intro heq
        have hc := congrArg Finset.card heq
        simp only [Finset.card_univ, Fintype.card_fin] at hc
        have := A.property; omega
      simp [hne]
    have htop_single : ∑ z : Fin n → Bool, walshChar Finset.univ z * f z = f (fun _ => true) := by
      rw [Finset.sum_eq_single (fun _ => true)]
      · simp [walshChar]
      · intro z _ hz; rw [hf_zero_ne z hz, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hf_true : f (fun _ => true) = 0 := by rw [← htop_single, htop_orth]
    have hf_all0 : ∀ z : Fin n → Bool, f z = 0 := fun z => by
      by_cases hz : z = fun _ => true
      · rw [hz, hf_true]
      · exact hf_zero_ne z hz
    simp_rw [hf_all0] at hf_l2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at hf_l2
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith
  -- Bipartite sign-flip conjugates `K_{n, r}` to `-K_{n, r}`
  let u' : Fin (r + 1) → ℝ := fun s => (-1 : ℝ) ^ s.val * u s
  have hu'_ne : u' ≠ 0 := by
    intro h0
    apply hu_ne
    funext s
    have hs := congrFun h0 s
    simp only [u', Pi.zero_apply] at hs
    rcases mul_eq_zero.mp hs with h | h
    · exact ((pow_ne_zero s.val (by norm_num : (-1 : ℝ) ≠ 0)) h).elim
    · exact h
  have hu'_eig : (krawTridiag n r).mulVec u' = (-lam) • u' := by
    funext s
    rw [krawTridiag_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hrow := congrFun heig s
    rw [krawTridiag_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have h1 : (if h : s.val + 1 ≤ r then
          Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) * u' ⟨s.val + 1, by omega⟩ else 0) =
        -((-1 : ℝ) ^ s.val * (if h : s.val + 1 ≤ r then
          Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) * u ⟨s.val + 1, by omega⟩ else 0)) := by
      by_cases h : s.val + 1 ≤ r
      · rw [dif_pos h, dif_pos h]; simp only [u', pow_succ]; ring
      · simp [h]
    have h2 : (if h : 0 < s.val then
          Real.sqrt ((s.val * (n - (s.val - 1)) : ℕ) : ℝ) * u' ⟨s.val - 1, by omega⟩ else 0) =
        -((-1 : ℝ) ^ s.val * (if h : 0 < s.val then
          Real.sqrt ((s.val * (n - (s.val - 1)) : ℕ) : ℝ) * u ⟨s.val - 1, by omega⟩ else 0)) := by
      by_cases h : 0 < s.val
      · rw [dif_pos h, dif_pos h]; simp only [u']
        have hpow : (-1 : ℝ) ^ s.val = -((-1 : ℝ) ^ (s.val - 1)) := by
          have : s.val = (s.val - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        rw [hpow]; ring
      · simp [h]
    rw [h1, h2]
    simp only [u']
    have hmul := congrArg (fun t => -((-1 : ℝ) ^ s.val * t)) hrow
    linarith
  exact abs_lt.mpr ⟨by linarith [hlt_n hu'_ne hu'_eig], hlt_n hu_ne heig⟩

/-! ## Section 4: `C06`, `C07`, `C08`, `C09` (Lemma 2.1(a)) -/

/-- Real symmetric matrix spectral helpers: `matMaxEig`, `matOpNorm`, and Rayleigh quotient. -/
lemma hermitian_rayleigh_le_maxEig {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (∀ u : ι → ℝ, ∑ i, ∑ j, u i * M i j * u j ≤ matMaxEig M * ∑ i, (u i) ^ 2) ∧
    (∃ lam : ℝ, lam = matMaxEig M ∧ ∃ v : ι → ℝ, v ≠ 0 ∧ M.mulVec v = lam • v) ∧
    (∀ lam : ℝ, (∃ v : ι → ℝ, v ≠ 0 ∧ M.mulVec v = lam • v) → lam ≤ matMaxEig M) := by
  classical
  let eigs := hM.eigenvalues
  let b := hM.eigenvectorBasis
  have heig_mem : ∀ k : ι, ∃ v : ι → ℝ, v ≠ 0 ∧ M.mulVec v = eigs k • v := by
    intro k
    refine ⟨⇑(b k), ?_, ?_⟩
    · intro h0
      have hn : ‖b k‖ = 1 := b.orthonormal.1 k
      have hb0 : b k = 0 := by ext i; exact congrFun h0 i
      rw [hb0, norm_zero] at hn; norm_num at hn
    · exact hM.mulVec_eigenvectorBasis k
  have hspec_bdd : BddAbove {lam : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ M.mulVec v = lam • v} := by
    obtain ⟨k₀, hk₀⟩ := Finset.exists_max_image Finset.univ eigs Finset.univ_nonempty
    refine ⟨eigs k₀, ?_⟩
    rintro lam ⟨v, hv_ne, hv⟩
    let vx : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hvx_ne : vx ≠ 0 := fun h => hv_ne (funext fun i => congrFun (congrArg WithLp.ofLp h) i)
    have hcoeff_ne : ∃ k : ι, inner ℝ (b k) vx ≠ 0 := by
      by_contra hall; push Not at hall
      have hzero : vx = 0 := by
        rw [← b.sum_repr' vx]
        refine Finset.sum_eq_zero fun k _ => by rw [hall k, zero_smul]
      exact hvx_ne hzero
    rcases hcoeff_ne with ⟨k, hk⟩
    have hinner_eq : lam * inner ℝ (b k) vx = eigs k * inner ℝ (b k) vx := by
      have h1 : inner ℝ (b k) (M.toEuclideanLin vx) = lam * inner ℝ (b k) vx := by
        have hmv : M.toEuclideanLin vx = lam • vx := by
          ext i
          have := congrFun hv i
          simpa [Matrix.toLpLin_apply, WithLp.ofLp_toLp, vx] using this
        rw [hmv, inner_smul_right]
      have h2 : inner ℝ (b k) (M.toEuclideanLin vx) = eigs k * inner ℝ (b k) vx := by
        have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) (b k) vx
        have hbk : M.toEuclideanLin (b k) = eigs k • b k := by
          ext i
          have := congrFun (hM.mulVec_eigenvectorBasis k) i
          simpa [Matrix.toLpLin_apply] using this
        rw [← hsym, hbk, inner_smul_left]
        simp
      linarith
    have hlameq : lam = eigs k := mul_right_cancel₀ hk hinner_eq
    rw [hlameq]
    exact hk₀.2 k (Finset.mem_univ k)
  obtain ⟨kmax, hkmax⟩ := Finset.exists_max_image Finset.univ eigs Finset.univ_nonempty
  have hmax_eq : matMaxEig M = eigs kmax := by
    apply le_antisymm
    · refine csSup_le ⟨eigs kmax, heig_mem kmax⟩ ?_
      rintro lam ⟨v, hv_ne, hv⟩
      let vx : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      have hvx_ne : vx ≠ 0 := fun h => hv_ne (funext fun i => congrFun (congrArg WithLp.ofLp h) i)
      have hcoeff_ne : ∃ k : ι, inner ℝ (b k) vx ≠ 0 := by
        by_contra hall; push Not at hall
        have hzero : vx = 0 := by
          rw [← b.sum_repr' vx]
          refine Finset.sum_eq_zero fun k _ => by rw [hall k, zero_smul]
        exact hvx_ne hzero
      rcases hcoeff_ne with ⟨k, hk⟩
      have hinner_eq : lam * inner ℝ (b k) vx = eigs k * inner ℝ (b k) vx := by
        have h1 : inner ℝ (b k) (M.toEuclideanLin vx) = lam * inner ℝ (b k) vx := by
          have hmv : M.toEuclideanLin vx = lam • vx := by
            ext i; have := congrFun hv i; simpa [Matrix.toLpLin_apply, WithLp.ofLp_toLp, vx] using this
          rw [hmv, inner_smul_right]
        have h2 : inner ℝ (b k) (M.toEuclideanLin vx) = eigs k * inner ℝ (b k) vx := by
          have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) (b k) vx
          have hbk : M.toEuclideanLin (b k) = eigs k • b k := by
            ext i; have := congrFun (hM.mulVec_eigenvectorBasis k) i
            simpa [Matrix.toLpLin_apply] using this
          rw [← hsym, hbk, inner_smul_left]; simp
        linarith
      rw [mul_right_cancel₀ hk hinner_eq]
      exact hkmax.2 k (Finset.mem_univ k)
    · exact le_csSup hspec_bdd (heig_mem kmax)
  refine ⟨fun u => ?_, ⟨eigs kmax, hmax_eq.symm, heig_mem kmax⟩, fun lam h => le_csSup hspec_bdd h⟩
  let ux : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hnorm_sq : ∑ i : ι, (u i) ^ 2 = ∑ k : ι, (inner ℝ (b k) ux) ^ 2 := by
    have h1 : ‖ux‖ ^ 2 = ∑ i : ι, (u i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by simp [ux]
    have h2 : ‖ux‖ ^ 2 = ∑ k : ι, (inner ℝ (b k) ux) ^ 2 := by
      have hp := b.sum_sq_inner_right ux
      simpa [Real.norm_eq_abs, sq_abs] using hp.symm
    linarith
  have hquad_eq : ∑ i : ι, ∑ j : ι, u i * M i j * u j =
      ∑ k : ι, eigs k * (inner ℝ (b k) ux) ^ 2 := by
    have hlhs : ∑ i : ι, ∑ j : ι, u i * M i j * u j = inner ℝ ux (M.toEuclideanLin ux) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, ux]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hlhs]
    conv_lhs => rw [← b.sum_repr' ux]
    rw [map_sum, inner_sum]
    have hterm : ∀ k : ι,
        inner ℝ (∑ l : ι, inner ℝ (b l) ux • b l) (M.toEuclideanLin (inner ℝ (b k) ux • b k)) =
        eigs k * (inner ℝ (b k) ux) ^ 2 := by
      intro k
      rw [map_smul]
      have hbk : M.toEuclideanLin (b k) = eigs k • b k := by
        ext i; have := congrFun (hM.mulVec_eigenvectorBasis k) i
        simpa [Matrix.toLpLin_apply] using this
      rw [hbk, smul_smul, sum_inner]
      have hsum_k : ∑ l : ι, inner ℝ (inner ℝ (b l) ux • b l) (b k) = inner ℝ (b k) ux := by
        rw [Finset.sum_eq_single k]
        · rw [inner_smul_left]; simp [b.orthonormal.1 k]
        · intro l _ hlk
          rw [inner_smul_left, b.orthonormal.2 hlk]; simp
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hpull : (∑ l : ι, inner ℝ (inner ℝ (b l) ux • b l) ((inner ℝ (b k) ux * eigs k) • b k)) =
          (inner ℝ (b k) ux * eigs k) * ∑ l : ι, inner ℝ (inner ℝ (b l) ux • b l) (b k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [inner_smul_right]
      rw [hpull, hsum_k]; ring
    exact Finset.sum_congr rfl fun k _ => hterm k
  rw [hquad_eq, hnorm_sq, hmax_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hkmax.2 k (Finset.mem_univ k)) (sq_nonneg _)

/-- For a real symmetric matrix `M`, `‖M‖_op ≤ C` iff `|uᵀ M u| ≤ C ‖u‖₂²` for all `u`
(in fact `‖M‖_op = max_k |λ_k|`). -/
lemma hermitian_opNorm_le_of_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ u : ι → ℝ, |∑ i, ∑ j, u i * M i j * u j| ≤ C * ∑ i, (u i) ^ 2) :
    matOpNorm M ≤ C := by
  classical
  rw [matOpNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  let b := hM.eigenvectorBasis
  let eigs := hM.eigenvalues
  have heig_le : ∀ k : ι, |eigs k| ≤ C := by
    intro k
    have hq := hquad (⇑(b k))
    have hnorm1 : ∑ i : ι, (b k i) ^ 2 = 1 := by
      have hn := b.orthonormal.1 k
      have hsq : ‖b k‖ ^ 2 = ∑ i : ι, (b k i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by simp
      nlinarith
    have hval : ∑ i : ι, ∑ j : ι, b k i * M i j * b k j = eigs k := by
      have h1 : ∀ i : ι, (∑ j : ι, b k i * M i j * b k j) = b k i * (M.mulVec (⇑(b k)) i) := by
        intro i; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      have hmul : M.mulVec (⇑(b k)) = eigs k • ⇑(b k) := hM.mulVec_eigenvectorBasis k
      simp_rw [hmul, Pi.smul_apply, smul_eq_mul]
      have : ∑ i : ι, b k i * (eigs k * b k i) = eigs k * ∑ i : ι, (b k i) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hnorm1, mul_one]
    rw [hval, hnorm1, mul_one] at hq
    exact hq
  have hnorm_Mx : ‖M.toEuclideanLin x‖ ^ 2 = ∑ k : ι, (eigs k * inner ℝ (b k) x) ^ 2 := by
    have h1 := b.sum_sq_inner_right (M.toEuclideanLin x)
    have h2 : ∀ k : ι, inner ℝ (b k) (M.toEuclideanLin x) = eigs k * inner ℝ (b k) x := by
      intro k
      have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) (b k) x
      have hbk : M.toEuclideanLin (b k) = eigs k • b k := by
        ext i; have := congrFun (hM.mulVec_eigenvectorBasis k) i
        simpa [Matrix.toLpLin_apply] using this
      rw [← hsym, hbk, inner_smul_left]; simp
    have h3 : ∑ k : ι, (inner ℝ (b k) (M.toEuclideanLin x)) ^ 2 = ‖M.toEuclideanLin x‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using h1
    rw [← h3]
    exact Finset.sum_congr rfl fun k _ => by rw [h2 k]
  have hnorm_x : ‖x‖ ^ 2 = ∑ k : ι, (inner ℝ (b k) x) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_inner_right x).symm
  have hsq_le : ‖M.toEuclideanLin x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [hnorm_Mx, mul_pow, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_pow]
    have hck : (eigs k) ^ 2 ≤ C ^ 2 := by
      have := heig_le k
      rw [← sq_abs (eigs k)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact mul_le_mul_of_nonneg_right hck (sq_nonneg _)
  have hnn1 : 0 ≤ ‖(M.toEuclideanLin.toContinuousLinearMap) x‖ := norm_nonneg _
  have hnn2 : 0 ≤ C * ‖x‖ := mul_nonneg hC (norm_nonneg _)
  change ‖M.toEuclideanLin x‖ ≤ C * ‖x‖
  nlinarith [sq_nonneg (‖M.toEuclideanLin x‖ - C * ‖x‖)]

/-- C06 (Lemma 2.1(a), roots and spectrum): generating-function bridge, real-argument 3-term
recurrence, `r + 1` distinct simple real roots in `(0, n)`, exact spectrum of `K_{n, r}`, and
`κ_{n, r+1} ∈ (0, n)`. -/
theorem lem_kraw_compress_a_roots_proved (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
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
  classical
  have hgen : ∀ s ≤ n, ∀ w ≤ n,
      (krawtchoukPoly n s).eval (w : ℝ) =
        (((1 - Polynomial.X : Polynomial ℝ) ^ w) * ((1 + Polynomial.X) ^ (n - w))).coeff s :=
    fun s _ w hw => krawtchoukPoly_eval_nat n s w hw
  have hrec_all : ∀ s < n, ∀ w : ℝ,
      ((s + 1 : ℕ) : ℝ) * (krawtchoukPoly n (s + 1)).eval w +
        (if s = 0 then 0 else ((n - s + 1 : ℕ) : ℝ) * (krawtchoukPoly n (s - 1)).eval w) =
      ((n : ℝ) - 2 * w) * (krawtchoukPoly n s).eval w :=
    fun s hs w => krawtchouk_recurrence n s hs w
  have heig_iff : ∀ w : ℝ, (∃ v : Fin (r + 1) → ℝ, v ≠ 0 ∧
        (krawTridiag n r).mulVec v = ((n : ℝ) - 2 * w) • v) ↔
      (krawtchoukPoly n (r + 1)).eval w = 0 :=
    fun w => krawTridiag_eigenvalue_iff n r (by omega) hrn w
  have hH := krawTridiag_isHermitian n r
  let eigs := hH.eigenvalues
  let b := hH.eigenvectorBasis
  have heigs_inj : Function.Injective eigs := by
    intro i j hij
    by_contra hne
    let w₀ : ℝ := ((n : ℝ) - eigs i) / 2
    have hlam : eigs i = (n : ℝ) - 2 * w₀ := by simp [w₀]; ring
    have hbi : (krawTridiag n r).mulVec (⇑(b i)) = ((n : ℝ) - 2 * w₀) • ⇑(b i) := by
      rw [← hlam]; exact hH.mulVec_eigenvectorBasis i
    have hbj : (krawTridiag n r).mulVec (⇑(b j)) = ((n : ℝ) - 2 * w₀) • ⇑(b j) := by
      rw [← hlam, hij]; exact hH.mulVec_eigenvectorBasis j
    have hui := krawTridiag_eigenvector_unique n r (by omega) hrn w₀ (⇑(b i)) hbi
    have huj := krawTridiag_eigenvector_unique n r (by omega) hrn w₀ (⇑(b j)) hbj
    have hbi0 : b i ⟨0, Nat.zero_lt_succ r⟩ ≠ 0 := by
      intro h0
      have hb0 : b i = 0 := by
        ext k
        have hk := congrFun hui k
        simp only [Pi.smul_apply, smul_eq_mul] at hk
        rw [h0, zero_mul] at hk
        exact hk
      have hn1 := b.orthonormal.1 i
      rw [hb0, norm_zero] at hn1; norm_num at hn1
    have hbj0 : b j ⟨0, Nat.zero_lt_succ r⟩ ≠ 0 := by
      intro h0
      have hb0 : b j = 0 := by
        ext k
        have hk := congrFun huj k
        simp only [Pi.smul_apply, smul_eq_mul] at hk
        rw [h0, zero_mul] at hk
        exact hk
      have hn1 := b.orthonormal.1 j
      rw [hb0, norm_zero] at hn1; norm_num at hn1
    have horth : inner ℝ (b i) (b j) = 0 := b.orthonormal.2 hne
    have hinner : inner ℝ (b i) (b j) =
        b i ⟨0, Nat.zero_lt_succ r⟩ * b j ⟨0, Nat.zero_lt_succ r⟩ *
          ∑ s : Fin (r + 1), (krawVec n r w₀ s) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hi_s := congrFun hui s
      have hj_s := congrFun huj s
      simp only [Pi.smul_apply, smul_eq_mul] at hi_s hj_s
      change b j s * b i s = _
      rw [hi_s, hj_s]; ring
    have hv_pos : 0 < ∑ s : Fin (r + 1), (krawVec n r w₀ s) ^ 2 :=
      Finset.sum_pos' (fun s _ => sq_nonneg _)
        ⟨⟨0, Nat.zero_lt_succ r⟩, Finset.mem_univ _, by rw [krawVec_zero]; norm_num⟩
    rw [hinner] at horth
    rcases mul_eq_zero.mp horth with h | h
    · rcases mul_eq_zero.mp h with h1 | h2
      · exact hbi0 h1
      · exact hbj0 h2
    · exact ne_of_gt hv_pos h
  let rootFinset : Finset ℝ := Finset.univ.image fun k : Fin (r + 1) => ((n : ℝ) - eigs k) / 2
  have hroot_inj : Function.Injective (fun k : Fin (r + 1) => ((n : ℝ) - eigs k) / 2) := by
    intro i j hij
    apply heigs_inj
    linarith
  have hcard_roots : rootFinset.card = r + 1 := by
    rw [Finset.card_image_of_injective _ hroot_inj, Finset.card_univ, Fintype.card_fin]
  let wEmb : Fin (r + 1) ↪o ℝ := rootFinset.orderEmbOfFin hcard_roots
  let w : Fin (r + 1) → ℝ := fun i => wEmb i
  have hw_strict : StrictMono w := wEmb.strictMono
  have hw_mem_root : ∀ x ∈ rootFinset, (krawtchoukPoly n (r + 1)).eval x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [← heig_iff]
    refine ⟨⇑(b k), ?_, ?_⟩
    · intro h0
      have hb0 : b k = 0 := by ext i; exact congrFun h0 i
      have hn1 := b.orthonormal.1 k
      rw [hb0, norm_zero] at hn1; norm_num at hn1
    · have hlam : (n : ℝ) - 2 * (((n : ℝ) - eigs k) / 2) = eigs k := by ring
      rw [hlam]
      exact hH.mulVec_eigenvectorBasis k
  have hw_bounds : ∀ i : Fin (r + 1), 0 < w i ∧ w i < (n : ℝ) := by
    intro i
    have hmem : w i ∈ rootFinset := Finset.orderEmbOfFin_mem rootFinset hcard_roots i
    rcases Finset.mem_image.mp hmem with ⟨k, _, hwk⟩
    have hbk_ne : (⇑(b k) : Fin (r + 1) → ℝ) ≠ 0 := by
      intro h0
      have hb0 : b k = 0 := by ext j; exact congrFun h0 j
      have hn1 := b.orthonormal.1 k
      rw [hb0, norm_zero] at hn1; norm_num at hn1
    have habs := krawTridiag_eigenvalue_abs_lt_n n r hn hr1 hrn hbk_ne (hH.mulVec_eigenvectorBasis k)
    rw [abs_lt] at habs
    rw [← hwk]
    exact ⟨by linarith, by linarith⟩
  have hK_ne : krawtchoukPoly n (r + 1) ≠ 0 := by
    intro h0
    have hev := congrArg (fun p : Polynomial ℝ => p.eval (0 : ℝ)) h0
    have hnat := krawtchoukPoly_eval_nat n (r + 1) 0 (Nat.zero_le n)
    simp only [Nat.cast_zero, pow_zero, one_mul, Nat.sub_zero, coeff_one_add_X_pow] at hnat
    rw [hnat, eval_zero] at hev
    have hpos : (0 : ℝ) < (n.choose (r + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    linarith
  have hw_iff : ∀ x : ℝ, (krawtchoukPoly n (r + 1)).eval x = 0 ↔ ∃ i, x = w i := by
    intro x
    constructor
    · intro hx
      by_contra hnot
      have hnot_mem : x ∉ rootFinset := by
        intro hmem
        have : x ∈ Set.range wEmb := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        rcases this with ⟨i, hi⟩
        exact hnot ⟨i, hi.symm⟩
      have hsub : insert x rootFinset ⊆ (krawtchoukPoly n (r + 1)).roots.toFinset := by
        intro y hy
        rw [Multiset.mem_toFinset, mem_roots hK_ne, IsRoot.def]
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hx
        · exact hw_mem_root y hy'
      have hcard_le : (insert x rootFinset).card ≤ (krawtchoukPoly n (r + 1)).natDegree :=
        (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
      rw [Finset.card_insert_of_notMem hnot_mem, hcard_roots] at hcard_le
      have hdeg := natDegree_krawtchoukPoly_le n (r + 1)
      omega
    · rintro ⟨i, rfl⟩
      exact hw_mem_root (w i) (Finset.orderEmbOfFin_mem rootFinset hcard_roots i)
  have hw_simple : ∀ i : Fin (r + 1), (krawtchoukPoly n (r + 1)).derivative.eval (w i) ≠ 0 := by
    -- Every root in `rootFinset` has multiplicity 1 since `card = r + 1 ≥ natDegree`
    have hmult_sum : rootFinset.card ≤ (krawtchoukPoly n (r + 1)).roots.card := by
      have hsub : rootFinset ⊆ (krawtchoukPoly n (r + 1)).roots.toFinset := by
        intro y hy
        rw [Multiset.mem_toFinset, mem_roots hK_ne, IsRoot.def]
        exact hw_mem_root y hy
      exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    have hdeg_le := natDegree_krawtchoukPoly_le n (r + 1)
    have hroots_card_eq : (krawtchoukPoly n (r + 1)).roots.card = r + 1 := by
      have := card_roots' (krawtchoukPoly n (r + 1))
      omega
    have hroots_eq : (krawtchoukPoly n (r + 1)).roots = rootFinset.val := by
      have hle : rootFinset.val ≤ (krawtchoukPoly n (r + 1)).roots := by
        rw [Multiset.le_iff_count]
        intro a
        by_cases ha : a ∈ rootFinset
        · have h1 : Multiset.count a rootFinset.val = 1 :=
            Multiset.count_eq_one_of_mem rootFinset.nodup ha
          have h2 : 1 ≤ Multiset.count a (krawtchoukPoly n (r + 1)).roots :=
            Multiset.one_le_count_iff_mem.mpr ((mem_roots hK_ne).mpr (hw_mem_root a ha))
          omega
        · have h0 : Multiset.count a rootFinset.val = 0 := Multiset.count_eq_zero.mpr ha
          omega
      exact (Multiset.eq_of_le_of_card_le hle (by rw [hroots_card_eq, ← hcard_roots]; rfl)).symm
    intro i hderiv
    have hwi_mem : w i ∈ rootFinset := Finset.orderEmbOfFin_mem rootFinset hcard_roots i
    have hwi_root : (krawtchoukPoly n (r + 1)).IsRoot (w i) := hw_mem_root (w i) hwi_mem
    have hcount_le : (krawtchoukPoly n (r + 1)).rootMultiplicity (w i) = 1 := by
      rw [← count_roots, hroots_eq]
      exact Multiset.count_eq_one_of_mem rootFinset.nodup hwi_mem
    have hdvd : (X - C (w i)) ^ 2 ∣ krawtchoukPoly n (r + 1) := by
      obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hwi_root
      have hQ_root : Q.eval (w i) = 0 := by
        have hd := congrArg derivative hQ
        simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hd
        have hev := congrArg (fun p : Polynomial ℝ => p.eval (w i)) hd
        simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hev
        linarith
      obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hQ_root
      refine ⟨R, ?_⟩
      rw [hQ, hR]; ring
    have h2le : 2 ≤ (krawtchoukPoly n (r + 1)).rootMultiplicity (w i) :=
      (le_rootMultiplicity_iff hK_ne).mpr hdvd
    omega
  have hwmin_eq : wMinKraw n (r + 1) = w ⟨0, Nat.zero_lt_succ r⟩ := by
    rw [wMinKraw]
    apply le_antisymm
    · refine csInf_le ⟨0, ?_⟩ ?_
      · intro x hx
        rcases (hw_iff x).mp hx with ⟨i, rfl⟩
        exact (hw_bounds i).1.le
      · exact (hw_iff _).mpr ⟨⟨0, Nat.zero_lt_succ r⟩, rfl⟩
    · refine le_csInf ⟨w ⟨0, Nat.zero_lt_succ r⟩, (hw_iff _).mpr ⟨⟨0, Nat.zero_lt_succ r⟩, rfl⟩⟩ ?_
      intro x hx
      rcases (hw_iff x).mp hx with ⟨i, rfl⟩
      exact hw_strict.monotone (Fin.zero_le i)
  have hkappa_bounds : 0 < kappa n (r + 1) ∧ kappa n (r + 1) < (n : ℝ) := by
    rw [kappa, hwmin_eq]
    have hb0 := hw_bounds ⟨0, Nat.zero_lt_succ r⟩
    -- Also show `w 0 < n / 2` because the spectrum is symmetric (`-λ` is an eigenvalue, so `n - w_0` is a root)
    have hsym_root : (krawtchoukPoly n (r + 1)).eval ((n : ℝ) - w ⟨0, Nat.zero_lt_succ r⟩) = 0 := by
      have hmem : w ⟨0, Nat.zero_lt_succ r⟩ ∈ rootFinset :=
        Finset.orderEmbOfFin_mem rootFinset hcard_roots ⟨0, Nat.zero_lt_succ r⟩
      rcases Finset.mem_image.mp hmem with ⟨k, _, hwk⟩
      have hlam_pos : ∃ v : Fin (r + 1) → ℝ, v ≠ 0 ∧
          (krawTridiag n r).mulVec v = (-(eigs k)) • v := by
        let v : Fin (r + 1) → ℝ := fun s => (-1 : ℝ) ^ s.val * b k s
        refine ⟨v, ?_, ?_⟩
        · intro h0
          have hb0 : b k = 0 := by
            ext s
            have hs := congrFun h0 s
            simp only [v, Pi.zero_apply] at hs
            exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero s.val (by norm_num))
          have hn1 := b.orthonormal.1 k
          rw [hb0, norm_zero] at hn1; norm_num at hn1
        · funext s
          rw [krawTridiag_mulVec_apply, Pi.smul_apply, smul_eq_mul]
          have hrow := congrFun (hH.mulVec_eigenvectorBasis k) s
          rw [krawTridiag_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
          have h1 : (if h : s.val + 1 ≤ r then
                Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) * v ⟨s.val + 1, by omega⟩ else 0) =
              -((-1 : ℝ) ^ s.val * (if h : s.val + 1 ≤ r then
                Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) * b k ⟨s.val + 1, by omega⟩ else 0)) := by
            by_cases h : s.val + 1 ≤ r
            · rw [dif_pos h, dif_pos h]; simp only [v, pow_succ]; ring
            · simp [h]
          have h2 : (if h : 0 < s.val then
                Real.sqrt ((s.val * (n - (s.val - 1)) : ℕ) : ℝ) * v ⟨s.val - 1, by omega⟩ else 0) =
              -((-1 : ℝ) ^ s.val * (if h : 0 < s.val then
                Real.sqrt ((s.val * (n - (s.val - 1)) : ℕ) : ℝ) * b k ⟨s.val - 1, by omega⟩ else 0)) := by
            by_cases h : 0 < s.val
            · rw [dif_pos h, dif_pos h]; simp only [v]
              have hpow : (-1 : ℝ) ^ s.val = -((-1 : ℝ) ^ (s.val - 1)) := by
                have : s.val = (s.val - 1) + 1 := by omega
                conv_lhs => rw [this, pow_succ]
                ring
              rw [hpow]; ring
            · simp [h]
          rw [h1, h2]; simp only [v]
          have hmul := congrArg (fun t => -((-1 : ℝ) ^ s.val * t)) hrow
          linarith
      rw [← heig_iff]
      have heq_lam : (n : ℝ) - 2 * ((n : ℝ) - w ⟨0, Nat.zero_lt_succ r⟩) = -(eigs k) := by linarith
      rw [heq_lam]
      exact hlam_pos
    rcases (hw_iff _).mp hsym_root with ⟨j, hj⟩
    have hw_le : w ⟨0, Nat.zero_lt_succ r⟩ ≤ (n : ℝ) - w ⟨0, Nat.zero_lt_succ r⟩ := by
      rw [hj]; exact hw_strict.monotone (Fin.zero_le j)
    have hne_half : w ⟨0, Nat.zero_lt_succ r⟩ ≠ (n : ℝ) - w ⟨0, Nat.zero_lt_succ r⟩ := by
      intro heq
      have h0 : w ⟨0, Nat.zero_lt_succ r⟩ = (n : ℝ) / 2 := by linarith
      -- Since `r + 1 ≥ 2`, there is another root `w 1 > w 0 = n/2`, whose reflection `n - w 1 < n/2 = w 0`
      have hw1_gt : w ⟨0, Nat.zero_lt_succ r⟩ < w ⟨1, by omega⟩ :=
        hw_strict (show (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) < ⟨1, by omega⟩ by simp [Fin.lt_def])
      have hmem1 : w ⟨1, by omega⟩ ∈ rootFinset :=
        Finset.orderEmbOfFin_mem rootFinset hcard_roots ⟨1, by omega⟩
      rcases Finset.mem_image.mp hmem1 with ⟨k1, _, hwk1⟩
      have hsym1 : (krawtchoukPoly n (r + 1)).eval ((n : ℝ) - w ⟨1, by omega⟩) = 0 := by
        rw [← heig_iff]
        have heq_lam1 : (n : ℝ) - 2 * ((n : ℝ) - w ⟨1, by omega⟩) = -(eigs k1) := by linarith
        rw [heq_lam1]
        let v : Fin (r + 1) → ℝ := fun s => (-1 : ℝ) ^ s.val * b k1 s
        refine ⟨v, ?_, ?_⟩
        · intro hv0
          have hb0 : b k1 = 0 := by
            ext s; have hs := congrFun hv0 s; simp only [v, Pi.zero_apply] at hs
            exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero s.val (by norm_num))
          have hn1 := b.orthonormal.1 k1; rw [hb0, norm_zero] at hn1; norm_num at hn1
        · funext s
          rw [krawTridiag_mulVec_apply, Pi.smul_apply, smul_eq_mul]
          have hrow := congrFun (hH.mulVec_eigenvectorBasis k1) s
          rw [krawTridiag_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
          have h1 : (if h : s.val + 1 ≤ r then
                Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) * v ⟨s.val + 1, by omega⟩ else 0) =
              -((-1 : ℝ) ^ s.val * (if h : s.val + 1 ≤ r then
                Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) * b k1 ⟨s.val + 1, by omega⟩ else 0)) := by
            by_cases h : s.val + 1 ≤ r
            · rw [dif_pos h, dif_pos h]; simp only [v, pow_succ]; ring
            · simp [h]
          have h2 : (if h : 0 < s.val then
                Real.sqrt ((s.val * (n - (s.val - 1)) : ℕ) : ℝ) * v ⟨s.val - 1, by omega⟩ else 0) =
              -((-1 : ℝ) ^ s.val * (if h : 0 < s.val then
                Real.sqrt ((s.val * (n - (s.val - 1)) : ℕ) : ℝ) * b k1 ⟨s.val - 1, by omega⟩ else 0)) := by
            by_cases h : 0 < s.val
            · rw [dif_pos h, dif_pos h]; simp only [v]
              have hpow : (-1 : ℝ) ^ s.val = -((-1 : ℝ) ^ (s.val - 1)) := by
                have : s.val = (s.val - 1) + 1 := by omega
                conv_lhs => rw [this, pow_succ]
                ring
              rw [hpow]; ring
            · simp [h]
          rw [h1, h2]; simp only [v]
          have hmul := congrArg (fun t => -((-1 : ℝ) ^ s.val * t)) hrow
          linarith
      rcases (hw_iff _).mp hsym1 with ⟨j1, hj1⟩
      have hge1 : w ⟨0, Nat.zero_lt_succ r⟩ ≤ (n : ℝ) - w ⟨1, by omega⟩ := by
        rw [hj1]; exact hw_strict.monotone (Fin.zero_le j1)
      linarith
    exact ⟨by linarith [lt_of_le_of_ne hw_le hne_half], by linarith [hb0.1]⟩
  exact ⟨hgen, hrec_all, ⟨w, hw_strict, hw_bounds, hw_iff, hw_simple⟩, heig_iff, hkappa_bounds⟩

/-- Out-degree of a size-`s` subset into layer `s + 1` in `Q_n^{≤ r}` is `n - s`. -/
lemma weightedCubeAdj_deg_out (n r : ℕ) (s : Fin (r + 1)) (hs : s.val + 1 ≤ r)
    (A : SubsetsLe n r) (hAs : A.val.card = s.val) :
    ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = s.val + 1),
      weightedCubeAdj n r (fun _ => 1) A B = ((n - s.val : ℕ) : ℝ) := by
  let Ls1 := (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = s.val + 1)
  have hsum_i : ∀ B ∈ Ls1,
      weightedCubeAdj n r (fun _ => 1) A B =
      ∑ i ∈ Finset.univ \ A.val, if B.val = insert i A.val then (1 : ℝ) else 0 := by
    intro B hB
    have hBs : B.val.card = s.val + 1 := (Finset.mem_filter.mp hB).2
    simp only [weightedCubeAdj]
    rw [← Finset.sum_sdiff (Finset.subset_univ A.val)]
    have hzero_A : ∑ i ∈ A.val, (if symmDiff A.val B.val = {i} then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : symmDiff A.val B.val ≠ {i} := by
        intro heq
        have hsub : B.val ⊆ A.val := by
          intro j hj
          by_contra hjA
          have hjm : j ∈ symmDiff A.val B.val := Finset.mem_symmDiff.mpr (Or.inr ⟨hj, hjA⟩)
          rw [heq, Finset.mem_singleton] at hjm; subst hjm; exact hjA hi
        have hle := Finset.card_le_card hsub
        omega
      simp [hne]
    rw [hzero_A, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiA : i ∉ A.val := (Finset.mem_sdiff.mp hi).2
    have hiff : symmDiff A.val B.val = {i} ↔ B.val = insert i A.val := by
      constructor
      · intro heq
        have h1 : B.val = symmDiff A.val {i} := by rw [← heq, symmDiff_symmDiff_cancel_left]
        rw [h1]
        ext j
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hji : j = i
        · subst hji; simp [hiA]
        · simp [hji]
      · intro hBeq
        rw [hBeq]
        ext j
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        by_cases hji : j = i
        · subst hji; simp [hiA]
        · simp [hji]
    by_cases h : symmDiff A.val B.val = {i}
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  change ∑ B ∈ Ls1, weightedCubeAdj n r (fun _ => 1) A B = _
  rw [Finset.sum_congr rfl hsum_i, Finset.sum_comm]
  have h1 : ∀ i ∈ Finset.univ \ A.val,
      ∑ B ∈ Ls1, (if B.val = insert i A.val then (1 : ℝ) else 0) = 1 := by
    intro i hi
    have hiA : i ∉ A.val := (Finset.mem_sdiff.mp hi).2
    let Bi : SubsetsLe n r := ⟨insert i A.val, by rw [Finset.card_insert_of_notMem hiA, hAs]; exact hs⟩
    have hBi : Bi ∈ Ls1 := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [Bi, Finset.card_insert_of_notMem hiA, hAs]⟩
    rw [Finset.sum_eq_single Bi]
    · simp [Bi]
    · intro B _ hBne
      have : B.val ≠ insert i A.val := fun h => hBne (Subtype.ext h)
      simp [this]
    · intro hm; exact (hm hBi).elim
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, hAs, nsmul_eq_mul, mul_one]

/-- In-degree of a size-`(s + 1)` subset from layer `s` in `Q_n^{≤ r}` is `s + 1`. -/
lemma weightedCubeAdj_deg_in (n r : ℕ) (s : Fin (r + 1))
    (B : SubsetsLe n r) (hBs : B.val.card = s.val + 1) :
    ∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val),
      weightedCubeAdj n r (fun _ => 1) A B = ((s.val + 1 : ℕ) : ℝ) := by
  let Ls := (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val)
  have hsum_i : ∀ A ∈ Ls,
      weightedCubeAdj n r (fun _ => 1) A B =
      ∑ i ∈ B.val, if A.val = B.val.erase i then (1 : ℝ) else 0 := by
    intro A hA
    have hAs : A.val.card = s.val := (Finset.mem_filter.mp hA).2
    simp only [weightedCubeAdj]
    rw [← Finset.sum_sdiff (Finset.subset_univ B.val)]
    have hzero_out : ∑ i ∈ Finset.univ \ B.val,
        (if symmDiff A.val B.val = {i} then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiB : i ∉ B.val := (Finset.mem_sdiff.mp hi).2
      have hne : symmDiff A.val B.val ≠ {i} := by
        intro heq
        have hsub : B.val ⊆ A.val := by
          intro j hj
          by_contra hjA
          have hm : j ∈ symmDiff A.val B.val := Finset.mem_symmDiff.mpr (Or.inr ⟨hj, hjA⟩)
          rw [heq, Finset.mem_singleton] at hm; subst hm; exact hiB hj
        have hle := Finset.card_le_card hsub
        omega
      simp [hne]
    rw [hzero_out, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiff : symmDiff A.val B.val = {i} ↔ A.val = B.val.erase i := by
      constructor
      · intro heq
        have h1 : A.val = symmDiff {i} B.val := by
          rw [← heq, symmDiff_symmDiff_cancel_right]
        rw [h1]
        ext j
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [hji]
      · intro hAeq
        rw [hAeq]
        ext j
        simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
        by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [hji]
    by_cases h : symmDiff A.val B.val = {i}
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  change ∑ A ∈ Ls, weightedCubeAdj n r (fun _ => 1) A B = _
  rw [Finset.sum_congr rfl hsum_i, Finset.sum_comm]
  have h1 : ∀ i ∈ B.val,
      ∑ A ∈ Ls, (if A.val = B.val.erase i then (1 : ℝ) else 0) = 1 := by
    intro i hi
    let Ai : SubsetsLe n r := ⟨B.val.erase i, by rw [Finset.card_erase_of_mem hi, hBs]; have := B.property; omega⟩
    have hAi : Ai ∈ Ls := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [Ai, Finset.card_erase_of_mem hi, hBs]⟩
    rw [Finset.sum_eq_single Ai]
    · simp [Ai]
    · intro A _ hAne
      have : A.val ≠ B.val.erase i := fun h => hAne (Subtype.ext h)
      simp [this]
    · intro hm; exact (hm hAi).elim
  rw [Finset.sum_congr rfl h1, Finset.sum_const, hBs, nsmul_eq_mul, mul_one]

/-- C07 (Lemma 2.1(a), operator norm): `‖A₁(Q_n^{≤ r})‖_op = λ_max(K_{n, r}) = κ_{n, r+1}`. -/
theorem lem_kraw_compress_a_opnorm_proved (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    matOpNorm (weightedCubeAdj n r (fun _ => 1)) = matMaxEig (krawTridiag n r) ∧
    matMaxEig (krawTridiag n r) = kappa n (r + 1) := by
  have hroots := lem_kraw_compress_a_roots_proved n r hn hr1 hrn
  rcases hroots.2.2.1 with ⟨w, hw_strict, hw_bounds, hw_iff, _⟩
  have heig_iff := hroots.2.2.2.1
  have hkappa_pos := hroots.2.2.2.2.1
  have hH := krawTridiag_isHermitian n r
  have hspec := hermitian_rayleigh_le_maxEig hH
  have hmax_eq : matMaxEig (krawTridiag n r) = kappa n (r + 1) := by
    have hwmin_eq : wMinKraw n (r + 1) = w ⟨0, Nat.zero_lt_succ r⟩ := by
      rw [wMinKraw]
      apply le_antisymm
      · refine csInf_le ⟨0, fun x hx => ?_⟩ ((hw_iff _).mpr ⟨⟨0, Nat.zero_lt_succ r⟩, rfl⟩)
        rcases (hw_iff x).mp hx with ⟨i, rfl⟩; exact (hw_bounds i).1.le
      · refine le_csInf ⟨w ⟨0, Nat.zero_lt_succ r⟩, (hw_iff _).mpr ⟨⟨0, Nat.zero_lt_succ r⟩, rfl⟩⟩ ?_
        intro x hx; rcases (hw_iff x).mp hx with ⟨i, rfl⟩; exact hw_strict.monotone (Fin.zero_le i)
    rw [kappa, hwmin_eq]
    apply le_antisymm
    · rcases hspec.2.1 with ⟨lam, hlam_eq, v, hv_ne, hv⟩
      rw [← hlam_eq]
      let x : ℝ := ((n : ℝ) - lam) / 2
      have hlam_x : lam = (n : ℝ) - 2 * x := by simp [x]; ring
      have hx_root : (krawtchoukPoly n (r + 1)).eval x = 0 :=
        (heig_iff x).mp ⟨v, hv_ne, by rw [← hlam_x]; exact hv⟩
      rcases (hw_iff x).mp hx_root with ⟨i, hi⟩
      rw [hi] at hlam_x
      have hle : w ⟨0, Nat.zero_lt_succ r⟩ ≤ w i := hw_strict.monotone (Fin.zero_le i)
      linarith
    · exact hspec.2.2 _ ((heig_iff (w ⟨0, Nat.zero_lt_succ r⟩)).mpr
        ((hw_iff _).mpr ⟨⟨0, Nat.zero_lt_succ r⟩, rfl⟩))
  -- Prove `matOpNorm (weightedCubeAdj n r 1) = matMaxEig (krawTridiag n r)`
  have hop_eq : matOpNorm (weightedCubeAdj n r (fun _ => 1)) = matMaxEig (krawTridiag n r) := by
    apply le_antisymm
    · -- Upper bound via layer Cauchy-Schwarz + Rayleigh bound for `K_{n, r}`
      have hA_herm : (weightedCubeAdj n r (fun _ => 1)).IsHermitian := by
        ext A B; simp [Matrix.conjTranspose_apply, weightedCubeAdj, symmDiff_comm]
      refine hermitian_opNorm_le_of_quad hA_herm (by linarith [hmax_eq]) fun v => ?_
      let N : Fin (r + 1) → ℝ := fun s =>
        Real.sqrt (∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val), (v A) ^ 2)
      have hN_sq : ∀ s : Fin (r + 1), (N s) ^ 2 =
          ∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val), (v A) ^ 2 :=
        fun s => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hN_norm : ∑ s : Fin (r + 1), (N s) ^ 2 = ∑ A : SubsetsLe n r, (v A) ^ 2 := by
        simp_rw [hN_sq]
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (SubsetsLe n r)))
          (t := (Finset.univ : Finset (Fin (r + 1))))
          (g := fun A : SubsetsLe n r => (⟨A.val.card, Nat.lt_succ_of_le A.property⟩ : Fin (r + 1)))
          (fun _ _ => Finset.mem_univ _) (fun A => (v A) ^ 2)
        rw [← hfib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have heq : (Finset.univ : Finset (SubsetsLe n r)).filter
            (fun A : SubsetsLe n r => (⟨A.val.card, Nat.lt_succ_of_le A.property⟩ : Fin (r + 1)) = s) =
            (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val) := by
          ext A; simp [Fin.ext_iff]
        rw [heq]
      -- Layer edge sum bound: `|∑_{|A|=s, |B|=s+1, A⊂B} v_A v_B| ≤ √((s+1)(n-s)) N_s N_{s+1}`
      have hlayer_cs : ∀ (s : Fin (r + 1)) (hs : s.val + 1 ≤ r),
          |∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val),
           ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = s.val + 1),
             v A * weightedCubeAdj n r (fun _ => 1) A B * v B| ≤
          Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) * N s * N ⟨s.val + 1, by omega⟩ := by
        intro s hs
        let Ls := (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = s.val)
        let Ls1 := (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = s.val + 1)
        have hstep1 : |∑ A ∈ Ls, ∑ B ∈ Ls1, v A * weightedCubeAdj n r (fun _ => 1) A B * v B| ≤
            ∑ A ∈ Ls, ∑ B ∈ Ls1, |v A| * weightedCubeAdj n r (fun _ => 1) A B * |v B| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B _ => ?_)
          have hnn : 0 ≤ weightedCubeAdj n r (fun _ => 1) A B :=
            Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
          rw [abs_mul, abs_mul, abs_of_nonneg hnn]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ls ×ˢ Ls1)
          (fun p => Real.sqrt (weightedCubeAdj n r (fun _ => 1) p.1 p.2) * |v p.1|)
          (fun p => Real.sqrt (weightedCubeAdj n r (fun _ => 1) p.1 p.2) * |v p.2|)
        have hsum_mid : ∑ p ∈ Ls ×ˢ Ls1,
            (Real.sqrt (weightedCubeAdj n r (fun _ => 1) p.1 p.2) * |v p.1|) *
            (Real.sqrt (weightedCubeAdj n r (fun _ => 1) p.1 p.2) * |v p.2|) =
            ∑ A ∈ Ls, ∑ B ∈ Ls1, |v A| * weightedCubeAdj n r (fun _ => 1) A B * |v B| := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
          have hnn : 0 ≤ weightedCubeAdj n r (fun _ => 1) A B :=
            Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
          calc
            (Real.sqrt (weightedCubeAdj n r (fun _ => 1) A B) * |v A|) *
              (Real.sqrt (weightedCubeAdj n r (fun _ => 1) A B) * |v B|)
              = (Real.sqrt (weightedCubeAdj n r (fun _ => 1) A B)) ^ 2 * |v A| * |v B| := by ring
            _ = |v A| * weightedCubeAdj n r (fun _ => 1) A B * |v B| := by
                rw [Real.sq_sqrt hnn]; ring
        have hdeg_out : ∀ A ∈ Ls,
            ∑ B ∈ Ls1, weightedCubeAdj n r (fun _ => 1) A B = ((n - s.val : ℕ) : ℝ) :=
          fun A hA => weightedCubeAdj_deg_out n r s hs A (Finset.mem_filter.mp hA).2
        have hdeg_in : ∀ B ∈ Ls1,
            ∑ A ∈ Ls, weightedCubeAdj n r (fun _ => 1) A B = ((s.val + 1 : ℕ) : ℝ) :=
          fun B hB => weightedCubeAdj_deg_in n r s B (Finset.mem_filter.mp hB).2
        have hleft_sq : ∑ p ∈ Ls ×ˢ Ls1,
            (Real.sqrt (weightedCubeAdj n r (fun _ => 1) p.1 p.2) * |v p.1|) ^ 2 =
            ((n - s.val : ℕ) : ℝ) * (N s) ^ 2 := by
          rw [Finset.sum_product, hN_sq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A hA => ?_
          have hnn : ∀ B, 0 ≤ weightedCubeAdj n r (fun _ => 1) A B :=
            fun B => Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
          have hterm : ∀ B, (Real.sqrt (weightedCubeAdj n r (fun _ => 1) A B) * |v A|) ^ 2 =
              weightedCubeAdj n r (fun _ => 1) A B * (v A) ^ 2 := fun B => by
            rw [mul_pow, Real.sq_sqrt (hnn B), sq_abs]
          simp_rw [hterm, ← Finset.sum_mul, hdeg_out A hA]
        have hright_sq : ∑ p ∈ Ls ×ˢ Ls1,
            (Real.sqrt (weightedCubeAdj n r (fun _ => 1) p.1 p.2) * |v p.2|) ^ 2 =
            ((s.val + 1 : ℕ) : ℝ) * (N ⟨s.val + 1, by omega⟩) ^ 2 := by
          rw [Finset.sum_product, Finset.sum_comm, hN_sq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun B hB => ?_
          have hnn : ∀ A, 0 ≤ weightedCubeAdj n r (fun _ => 1) A B :=
            fun A => Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
          have hterm : ∀ A, (Real.sqrt (weightedCubeAdj n r (fun _ => 1) A B) * |v B|) ^ 2 =
              weightedCubeAdj n r (fun _ => 1) A B * (v B) ^ 2 := fun A => by
            rw [mul_pow, Real.sq_sqrt (hnn A), sq_abs]
          simp_rw [hterm, ← Finset.sum_mul, hdeg_in B hB]
        rw [hsum_mid, hleft_sq, hright_sq] at hcs
        have hrhs_nn : 0 ≤ Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) * N s * N ⟨s.val + 1, by omega⟩ :=
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        have hmid_nn : 0 ≤ ∑ A ∈ Ls, ∑ B ∈ Ls1, |v A| * weightedCubeAdj n r (fun _ => 1) A B * |v B| :=
          Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ =>
            mul_nonneg (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)) (abs_nonneg _)
        have hsq_rhs : (Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) * N s * N ⟨s.val + 1, by omega⟩) ^ 2 =
            ((n - s.val : ℕ) : ℝ) * (N s) ^ 2 * (((s.val + 1 : ℕ) : ℝ) * (N ⟨s.val + 1, by omega⟩) ^ 2) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
        have hmid_le : ∑ A ∈ Ls, ∑ B ∈ Ls1, |v A| * weightedCubeAdj n r (fun _ => 1) A B * |v B| ≤
            Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) * N s * N ⟨s.val + 1, by omega⟩ := by
          nlinarith [sq_nonneg ((∑ A ∈ Ls, ∑ B ∈ Ls1, |v A| * weightedCubeAdj n r (fun _ => 1) A B * |v B|) -
            Real.sqrt (((s.val + 1) * (n - s.val) : ℕ) : ℝ) * N s * N ⟨s.val + 1, by omega⟩)]
        exact hstep1.trans hmid_le
      -- Combine all `(a, b)` blocks via triangle inequality
      have hsplit_AB : (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
            v A * weightedCubeAdj n r (fun _ => 1) A B * v B) =
          ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
            ∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val),
            ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = b.val),
              v A * weightedCubeAdj n r (fun _ => 1) A B * v B := by
        have hf1 : ∀ (H : SubsetsLe n r → ℝ),
            ∑ A : SubsetsLe n r, H A =
            ∑ a : Fin (r + 1), ∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val), H A := by
          intro H
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (SubsetsLe n r)))
            (t := (Finset.univ : Finset (Fin (r + 1))))
            (g := fun A : SubsetsLe n r => (⟨A.val.card, Nat.lt_succ_of_le A.property⟩ : Fin (r + 1)))
            (fun _ _ => Finset.mem_univ _) H
          rw [← hfib]
          refine Finset.sum_congr rfl fun a _ => ?_
          have heq : (Finset.univ : Finset (SubsetsLe n r)).filter
              (fun A : SubsetsLe n r => (⟨A.val.card, Nat.lt_succ_of_le A.property⟩ : Fin (r + 1)) = a) =
              (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val) := by
            ext A; simp [Fin.ext_iff]
          rw [heq]
        rw [hf1]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [hf1]
        exact Finset.sum_comm
      rw [hsplit_AB]
      have htri : |∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
            ∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val),
            ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = b.val),
              v A * weightedCubeAdj n r (fun _ => 1) A B * v B| ≤
          ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), N a * krawTridiag n r a b * N b := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        by_cases h1 : a.val + 1 = b.val
        · have hle : a.val + 1 ≤ r := by omega
          have hcs := hlayer_cs a hle
          have hb_eq : (⟨a.val + 1, by omega⟩ : Fin (r + 1)) = b := Fin.ext h1
          rw [hb_eq] at hcs
          rw [krawTridiag, if_pos h1]
          have hcard_eq : (∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val),
              ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = b.val),
                v A * weightedCubeAdj n r (fun _ => 1) A B * v B) =
              ∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val),
              ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = a.val + 1),
                v A * weightedCubeAdj n r (fun _ => 1) A B * v B := by rw [h1]
          rw [hcard_eq]
          have hcomm : N a * Real.sqrt (((a.val + 1) * (n - a.val) : ℕ) : ℝ) * N b =
              Real.sqrt (((a.val + 1) * (n - a.val) : ℕ) : ℝ) * N a * N b := by ring
          linarith
        · by_cases h2 : b.val + 1 = a.val
          · have hle : b.val + 1 ≤ r := by omega
            have hcs := hlayer_cs b hle
            have ha_eq : (⟨b.val + 1, by omega⟩ : Fin (r + 1)) = a := Fin.ext h2
            rw [ha_eq] at hcs
            rw [krawTridiag, if_neg h1, if_pos h2]
            have hswap : (∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val),
                ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = b.val),
                  v A * weightedCubeAdj n r (fun _ => 1) A B * v B) =
                ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = b.val),
                ∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = b.val + 1),
                  v B * weightedCubeAdj n r (fun _ => 1) B A * v A := by
              rw [Finset.sum_comm, ← h2]
              refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
              have hsym : weightedCubeAdj n r (fun _ => 1) A B = weightedCubeAdj n r (fun _ => 1) B A := by
                simp only [weightedCubeAdj, symmDiff_comm]
              rw [hsym]; ring
            rw [hswap]
            have hcomm : N a * Real.sqrt (((b.val + 1) * (n - b.val) : ℕ) : ℝ) * N b =
                Real.sqrt (((b.val + 1) * (n - b.val) : ℕ) : ℝ) * N b * N a := by ring
            linarith
          · simp only [krawTridiag, h1, h2, ↓reduceIte, mul_zero, zero_mul]
            have hzero : (∑ A ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun A => A.val.card = a.val),
                ∑ B ∈ (Finset.univ : Finset (SubsetsLe n r)).filter (fun B => B.val.card = b.val),
                  v A * weightedCubeAdj n r (fun _ => 1) A B * v B) = 0 := by
              refine Finset.sum_eq_zero fun A hA => Finset.sum_eq_zero fun B hB => ?_
              have hAa : A.val.card = a.val := (Finset.mem_filter.mp hA).2
              have hBb : B.val.card = b.val := (Finset.mem_filter.mp hB).2
              have hadj0 : weightedCubeAdj n r (fun _ => 1) A B = 0 := by
                simp only [weightedCubeAdj]
                refine Finset.sum_eq_zero fun i _ => ?_
                have hne : symmDiff A.val B.val ≠ {i} := by
                  intro heq
                  have h1' : (A.val \ B.val).card + (B.val \ A.val).card = 1 := by
                    have hd : Disjoint (A.val \ B.val) (B.val \ A.val) := disjoint_sdiff_sdiff
                    have hc := congrArg Finset.card heq
                    change ((A.val \ B.val) ∪ (B.val \ A.val)).card = 1 at hc
                    rw [Finset.card_union_of_disjoint hd] at hc
                    exact hc
                  have h2' := Finset.card_sdiff_add_card_inter A.val B.val
                  have h3' := Finset.card_sdiff_add_card_inter B.val A.val
                  rw [Finset.inter_comm] at h3'
                  omega
                simp [hne]
              rw [hadj0]; ring
            rw [hzero, abs_zero]
      exact htri.trans (by rw [← hN_norm]; exact hspec.1 N)
    · -- Lower bound via top eigenvector `u` lifted to `v`
      rcases hspec.2.1 with ⟨lam, hlam_eq, u, hu_ne, hu⟩
      rw [← hlam_eq]
      let v : SubsetsLe n r → ℝ :=
        fun A => u ⟨A.val.card, Nat.lt_succ_of_le A.property⟩ /
          Real.sqrt ((n.choose A.val.card : ℕ) : ℝ)
      let vx : EuclideanSpace ℝ (SubsetsLe n r) := WithLp.toLp 2 v
      have hsym := symm_lift_quad_form n r (by omega) hrn u
      dsimp only at hsym
      have hu_pos : 0 < ∑ s : Fin (r + 1), (u s) ^ 2 := by
        have hex : ∃ s, u s ≠ 0 := by by_contra h; push Not at h; exact hu_ne (funext h)
        rcases hex with ⟨s₀, hs₀⟩
        exact Finset.sum_pos' (fun s _ => sq_nonneg _) ⟨s₀, Finset.mem_univ _, sq_pos_of_ne_zero hs₀⟩
      have hnorm_vx : ‖vx‖ ^ 2 = ∑ s : Fin (r + 1), (u s) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have : ∑ A : SubsetsLe n r, ‖vx A‖ ^ 2 = ∑ A : SubsetsLe n r, (v A) ^ 2 :=
          Finset.sum_congr rfl fun A _ => by simp [vx]
        rw [this, hsym.1]
      have hinner_vx : inner ℝ vx ((weightedCubeAdj n r (fun _ => 1)).toEuclideanLin vx) =
          lam * ‖vx‖ ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        have hlhs : WithLp.ofLp ((weightedCubeAdj n r (fun _ => 1)).toEuclideanLin vx) ⬝ᵥ star (WithLp.ofLp vx) =
            ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
              v A * weightedCubeAdj n r (fun _ => 1) A B * v B := by
          simp only [dotProduct, star_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, vx]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun B _ => by ring
        rw [hlhs, hsym.2, hnorm_vx]
        have hq : ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), u a * krawTridiag n r a b * u b =
            lam * ∑ s : Fin (r + 1), (u s) ^ 2 := by
          have h1 : ∀ a, ∑ b, u a * krawTridiag n r a b * u b = u a * (krawTridiag n r).mulVec u a :=
            fun a => by simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          simp_rw [h1, hu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
        exact hq
      have hcs := real_inner_le_norm vx ((weightedCubeAdj n r (fun _ => 1)).toEuclideanLin vx)
      have hop := ContinuousLinearMap.le_opNorm ((weightedCubeAdj n r (fun _ => 1)).toEuclideanLin.toContinuousLinearMap) vx
      have hvx_pos : 0 < ‖vx‖ := by
        have : 0 < ‖vx‖ ^ 2 := by rw [hnorm_vx]; exact hu_pos
        nlinarith [norm_nonneg vx]
      rw [hinner_vx] at hcs
      have hmul_le : lam * ‖vx‖ ^ 2 ≤ matOpNorm (weightedCubeAdj n r (fun _ => 1)) * ‖vx‖ ^ 2 := by
        calc
          lam * ‖vx‖ ^ 2 ≤ ‖vx‖ * ‖(weightedCubeAdj n r (fun _ => 1)).toEuclideanLin vx‖ := hcs
          _ ≤ ‖vx‖ * (matOpNorm (weightedCubeAdj n r (fun _ => 1)) * ‖vx‖) :=
              mul_le_mul_of_nonneg_left hop (norm_nonneg _)
          _ = matOpNorm (weightedCubeAdj n r (fun _ => 1)) * ‖vx‖ ^ 2 := by ring
      exact le_of_mul_le_mul_right hmul_le (sq_pos_of_pos hvx_pos)
  exact ⟨hop_eq, hmax_eq⟩

/-- C08 (Lemma 2.1(a), closed-form sandwich): `√(r(n - r + 1)) ≤ κ_{n, r+1} < n` and
`κ_{n, r+1} < 2√(r(n - r + 1))` for `2r ≤ n + 1`. -/
theorem lem_kraw_compress_a_sandwich_proved (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ) ≤ kappa n (r + 1) ∧
    kappa n (r + 1) < (n : ℝ) ∧
    (2 * r ≤ n + 1 → kappa n (r + 1) < 2 * Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ)) := by
  have hroots := lem_kraw_compress_a_roots_proved n r hn hr1 hrn
  have hop := lem_kraw_compress_a_opnorm_proved n r hn hr1 hrn
  have hH := krawTridiag_isHermitian n r
  have hspec := hermitian_rayleigh_le_maxEig hH
  have hlt_n : kappa n (r + 1) < (n : ℝ) := hroots.2.2.2.2.2
  -- Lower bound via test vector `u = e_{r-1} + e_r` (`‖u‖₂² = 2`, `uᵀ K_{n, r} u = 2 √(r(n - r + 1))`)
  have hlb : Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ) ≤ kappa n (r + 1) := by
    rw [← hop.2]
    let ir1 : Fin (r + 1) := ⟨r - 1, by omega⟩
    let ir : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
    let u : Fin (r + 1) → ℝ := fun s => if s = ir1 ∨ s = ir then 1 else 0
    have hray := hspec.1 u
    have hne : ir1 ≠ ir := fun h => by have := congrArg Fin.val h; simp [ir1, ir] at this; omega
    have hnorm : ∑ s : Fin (r + 1), (u s) ^ 2 = 2 := by
      have hsplit : ∀ s : Fin (r + 1), (u s) ^ 2 = (if s = ir1 then (1 : ℝ) else 0) + (if s = ir then 1 else 0) := by
        intro s
        by_cases h1 : s = ir1
        · subst h1; simp [u, hne]
        · by_cases h2 : s = ir
          · subst h2; simp [u, Ne.symm hne]
          · simp [u, h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp
      norm_num
    have hquad : ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), u a * krawTridiag n r a b * u b =
        2 * Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ) := by
      have hsplit : ∀ a : Fin (r + 1),
          (∑ b : Fin (r + 1), u a * krawTridiag n r a b * u b) =
          u a * (krawTridiag n r a ir1 + krawTridiag n r a ir) := by
        intro a
        have hb : ∀ b : Fin (r + 1), u a * krawTridiag n r a b * u b =
            (if b = ir1 then u a * krawTridiag n r a ir1 else 0) +
            (if b = ir then u a * krawTridiag n r a ir else 0) := by
          intro b
          by_cases h1 : b = ir1
          · subst h1; simp [u, hne]
          · by_cases h2 : b = ir
            · subst h2; simp [u, Ne.symm hne]
            · simp [u, h1, h2]
        simp_rw [hb, Finset.sum_add_distrib]
        simp [mul_add]
      simp_rw [hsplit]
      have ha : ∀ a : Fin (r + 1), u a * (krawTridiag n r a ir1 + krawTridiag n r a ir) =
          (if a = ir1 then krawTridiag n r ir1 ir1 + krawTridiag n r ir1 ir else 0) +
          (if a = ir then krawTridiag n r ir ir1 + krawTridiag n r ir ir else 0) := by
        intro a
        by_cases h1 : a = ir1
        · subst h1; simp [u, hne]
        · by_cases h2 : a = ir
          · subst h2; simp [u, Ne.symm hne]
          · simp [u, h1, h2]
      simp_rw [ha, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h00 : krawTridiag n r ir1 ir1 = 0 := by simp [krawTridiag]
      have h11 : krawTridiag n r ir ir = 0 := by simp [krawTridiag]
      have hstep : ir1.val + 1 = ir.val := by simp [ir1, ir]; omega
      have hstep' : ir1.val + 1 = r := by simp [ir1]; omega
      have hnr : n - ir1.val = n - r + 1 := by simp [ir1]; omega
      have h01 : krawTridiag n r ir1 ir = Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ) := by
        rw [krawTridiag, if_pos hstep, hstep', hnr]
      have h10 : krawTridiag n r ir ir1 = Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ) := by
        have hnot : ¬(ir.val + 1 = ir1.val) := by omega
        rw [krawTridiag, if_neg hnot, if_pos hstep, hstep', hnr]
      rw [h00, h11, h01, h10]; ring
    rw [hnorm, hquad] at hray
    linarith
  -- Gershgorin upper bound for `2 * r ≤ n + 1`
  have hub : 2 * r ≤ n + 1 → kappa n (r + 1) < 2 * Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ) := by
    intro h2r
    rcases hspec.2.1 with ⟨lam, hlam_eq, u, hu_ne, hu⟩
    have hlam_kap : lam = kappa n (r + 1) := by rw [hlam_eq, hop.2]
    rw [← hlam_kap]
    obtain ⟨s₀, hs₀⟩ := Finset.exists_max_image Finset.univ (fun s : Fin (r + 1) => |u s|) Finset.univ_nonempty
    have hu_s0_pos : 0 < |u s₀| := by
      have hex : ∃ s, u s ≠ 0 := by by_contra h; push Not at h; exact hu_ne (funext h)
      rcases hex with ⟨s₁, hs₁⟩
      exact lt_of_lt_of_le (abs_pos.mpr hs₁) (hs₀.2 s₁ (Finset.mem_univ _))
    have hrow := congrFun hu s₀
    rw [krawTridiag_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have hkap_pos : 0 < lam := by rw [hlam_kap]; exact hroots.2.2.2.2.1
    have hlam_bound : lam * |u s₀| ≤
        ((if s₀.val + 1 ≤ r then Real.sqrt (((s₀.val + 1) * (n - s₀.val) : ℕ) : ℝ) else 0) +
         (if 0 < s₀.val then Real.sqrt ((s₀.val * (n - (s₀.val - 1)) : ℕ) : ℝ) else 0)) * |u s₀| := by
      have habs_lhs : |lam * u s₀| = lam * |u s₀| := by rw [abs_mul, abs_of_pos hkap_pos]
      rw [← habs_lhs, ← hrow]
      refine (abs_add_le _ _).trans ?_
      conv_rhs => rw [add_mul]
      refine add_le_add ?_ ?_
      · by_cases h : s₀.val + 1 ≤ r
        · rw [dif_pos h, if_pos h, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hs₀.2 ⟨s₀.val + 1, by omega⟩ (Finset.mem_univ _)) (Real.sqrt_nonneg _)
        · simp [h]
      · by_cases h : 0 < s₀.val
        · rw [dif_pos h, if_pos h, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hs₀.2 ⟨s₀.val - 1, by omega⟩ (Finset.mem_univ _)) (Real.sqrt_nonneg _)
        · simp [h]
    have hrow_lt :
        (if s₀.val + 1 ≤ r then Real.sqrt (((s₀.val + 1) * (n - s₀.val) : ℕ) : ℝ) else 0) +
        (if 0 < s₀.val then Real.sqrt ((s₀.val * (n - (s₀.val - 1)) : ℕ) : ℝ) else 0) <
        2 * Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ) := by
      have hf_mono : ∀ t : ℕ, t ≤ r → t * (n + 1 - t) ≤ r * (n + 1 - r) := by
        intro t ht
        zify [show t ≤ n + 1 by omega, show r ≤ n + 1 by omega]
        nlinarith
      have hf_strict : ∀ t : ℕ, t < r → t * (n + 1 - t) < r * (n + 1 - r) := by
        intro t ht
        zify [show t ≤ n + 1 by omega, show r ≤ n + 1 by omega]
        nlinarith
      have hnr_eq : n - r + 1 = n + 1 - r := by omega
      have hroot_pos : 0 < Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hr1 (by omega)))
      by_cases hhi : s₀.val + 1 ≤ r
      · rw [if_pos hhi]
        have h1 : Real.sqrt (((s₀.val + 1) * (n - s₀.val) : ℕ) : ℝ) ≤
            Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ) := by
          refine Real.sqrt_le_sqrt ?_
          have heq1 : n - s₀.val = n + 1 - (s₀.val + 1) := by omega
          rw [heq1, hnr_eq]
          exact_mod_cast hf_mono (s₀.val + 1) hhi
        have h2 : (if 0 < s₀.val then Real.sqrt ((s₀.val * (n - (s₀.val - 1)) : ℕ) : ℝ) else 0) <
            Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ) := by
          by_cases hlo : 0 < s₀.val
          · rw [if_pos hlo]
            refine Real.sqrt_lt_sqrt (by positivity) ?_
            have heq2 : n - (s₀.val - 1) = n + 1 - s₀.val := by omega
            rw [heq2, hnr_eq]
            exact_mod_cast hf_strict s₀.val (by omega)
          · rw [if_neg hlo]; exact hroot_pos
        linarith
      · rw [if_neg hhi, zero_add]
        have hs_eq : s₀.val = r := by omega
        have hlo : 0 < s₀.val := by omega
        rw [if_pos hlo, hs_eq]
        have heq : n - (r - 1) = n - r + 1 := by omega
        rw [heq]
        linarith
    have hstrict := lt_of_le_of_lt hlam_bound (mul_lt_mul_of_pos_right hrow_lt hu_s0_pos)
    exact lt_of_mul_lt_mul_right hstrict hu_s0_pos.le
  exact ⟨hlb, hlt_n, hub⟩

/-- C09 (Lemma 2.1(a), exact small-`r` values): `κ_{n, 2}, κ_{n, 3}, κ_{n, 4}`. -/
theorem lem_kraw_compress_a_small_r_proved (n : ℕ) :
    (2 ≤ n → kappa n 2 = Real.sqrt (n : ℝ)) ∧
    (3 ≤ n → kappa n 3 = Real.sqrt (3 * (n : ℝ) - 2)) ∧
    (4 ≤ n → kappa n 4 =
      Real.sqrt (3 * (n : ℝ) - 4 + Real.sqrt (6 * (n : ℝ) ^ 2 - 18 * (n : ℝ) + 16))) := by
  -- Express `K_2, K_3, K_4` explicitly as polynomials in `λ = n - 2w` using the 3-term recurrence
  have hK0 : ∀ w : ℝ, (krawtchoukPoly n 0).eval w = 1 := fun w => by
    simp [krawtchoukPoly, choosePoly, fallingPoly]
  have hK1 : ∀ (hn : 1 ≤ n) (w : ℝ), (krawtchoukPoly n 1).eval w = (n : ℝ) - 2 * w := fun hn w => by
    have h := krawtchouk_recurrence n 0 hn w
    simp [hK0] at h; exact h
  have hK2 : ∀ (hn : 2 ≤ n) (w : ℝ),
      2 * (krawtchoukPoly n 2).eval w = ((n : ℝ) - 2 * w) ^ 2 - (n : ℝ) := fun hn w => by
    have h := krawtchouk_recurrence n 1 (by omega) w
    have hcast : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
    simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte, tsub_self, hK0, hK1 (by omega), hcast,
      mul_one] at h
    norm_num at h
    nlinarith
  have hK3 : ∀ (hn : 3 ≤ n) (w : ℝ),
      6 * (krawtchoukPoly n 3).eval w =
        ((n : ℝ) - 2 * w) * (((n : ℝ) - 2 * w) ^ 2 - (3 * (n : ℝ) - 2)) := fun hn w => by
    have h := krawtchouk_recurrence n 2 (by omega) w
    have h2 := hK2 (by omega) w
    have h1 := hK1 (by omega) w
    have hcast : ((n - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : n - 2 + 1 = n - 1 := by omega
      rw [this, Nat.cast_sub (by omega)]; norm_num
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hcast] at h
    norm_num at h
    have hmul : 6 * (krawtchoukPoly n 3).eval w + 2 * ((n : ℝ) - 1) * (krawtchoukPoly n 1).eval w =
        ((n : ℝ) - 2 * w) * (2 * (krawtchoukPoly n 2).eval w) := by linarith
    rw [h1, h2] at hmul
    linarith
  have hK4 : ∀ (hn : 4 ≤ n) (w : ℝ),
      24 * (krawtchoukPoly n 4).eval w =
        ((n : ℝ) - 2 * w) ^ 4 - (6 * (n : ℝ) - 8) * ((n : ℝ) - 2 * w) ^ 2 +
        3 * (n : ℝ) * ((n : ℝ) - 2) := fun hn w => by
    have h := krawtchouk_recurrence n 3 (by omega) w
    have h3 := hK3 (by omega) w
    have h2 := hK2 (by omega) w
    have hcast : ((n - 3 + 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      have : n - 3 + 1 = n - 2 := by omega
      rw [this, Nat.cast_sub (by omega)]; norm_num
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hcast] at h
    norm_num at h
    have hmul : 24 * (krawtchoukPoly n 4).eval w + 3 * ((n : ℝ) - 2) * (2 * (krawtchoukPoly n 2).eval w) =
        ((n : ℝ) - 2 * w) * (6 * (krawtchoukPoly n 3).eval w) := by linarith
    rw [h2, h3] at hmul
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    have hroots := lem_kraw_compress_a_roots_proved n 1 hn (le_refl 1) (by omega)
    rcases hroots.2.2.1 with ⟨w, hw_strict, hw_bounds, hw_iff, _⟩
    have hwmin : wMinKraw n 2 = w ⟨0, by omega⟩ := by
      rw [wMinKraw]
      apply le_antisymm
      · refine csInf_le ⟨0, fun x hx => by rcases (hw_iff x).mp hx with ⟨i, rfl⟩; exact (hw_bounds i).1.le⟩
          ((hw_iff _).mpr ⟨⟨0, by omega⟩, rfl⟩)
      · refine le_csInf ⟨w ⟨0, by omega⟩, (hw_iff _).mpr ⟨⟨0, by omega⟩, rfl⟩⟩ fun x hx => ?_
        rcases (hw_iff x).mp hx with ⟨i, rfl⟩; exact hw_strict.monotone (Fin.zero_le i)
    rw [kappa, hwmin]
    have hpos : 0 < (n : ℝ) - 2 * w ⟨0, by omega⟩ := by rw [← hwmin]; exact hroots.2.2.2.2.1
    have h0 := (hw_iff (w ⟨0, by omega⟩)).mpr ⟨⟨0, by omega⟩, rfl⟩
    have hsq := hK2 hn (w ⟨0, by omega⟩)
    rw [h0, mul_zero] at hsq
    have hsq' : ((n : ℝ) - 2 * w ⟨0, by omega⟩) ^ 2 = (n : ℝ) := by linarith
    conv_rhs => rw [← hsq']
    rw [Real.sqrt_sq hpos.le]
  · intro hn
    have hroots := lem_kraw_compress_a_roots_proved n 2 (by omega) (by omega) (by omega)
    rcases hroots.2.2.1 with ⟨w, hw_strict, hw_bounds, hw_iff, _⟩
    have hwmin : wMinKraw n 3 = w ⟨0, by omega⟩ := by
      rw [wMinKraw]
      apply le_antisymm
      · refine csInf_le ⟨0, fun x hx => by rcases (hw_iff x).mp hx with ⟨i, rfl⟩; exact (hw_bounds i).1.le⟩
          ((hw_iff _).mpr ⟨⟨0, by omega⟩, rfl⟩)
      · refine le_csInf ⟨w ⟨0, by omega⟩, (hw_iff _).mpr ⟨⟨0, by omega⟩, rfl⟩⟩ fun x hx => ?_
        rcases (hw_iff x).mp hx with ⟨i, rfl⟩; exact hw_strict.monotone (Fin.zero_le i)
    rw [kappa, hwmin]
    have hpos : 0 < (n : ℝ) - 2 * w ⟨0, by omega⟩ := by rw [← hwmin]; exact hroots.2.2.2.2.1
    have h0 := (hw_iff (w ⟨0, by omega⟩)).mpr ⟨⟨0, by omega⟩, rfl⟩
    have hfac := hK3 hn (w ⟨0, by omega⟩)
    rw [h0, mul_zero] at hfac
    have hsq : ((n : ℝ) - 2 * w ⟨0, by omega⟩) ^ 2 = 3 * (n : ℝ) - 2 := by
      rcases mul_eq_zero.mp hfac.symm with h | h
      · linarith
      · linarith
    conv_rhs => rw [← hsq]
    rw [Real.sqrt_sq hpos.le]
  · intro hn
    have hroots := lem_kraw_compress_a_roots_proved n 3 (by omega) (by omega) (by omega)
    rcases hroots.2.2.1 with ⟨w, hw_strict, hw_bounds, hw_iff, _⟩
    have hwmin : wMinKraw n 4 = w ⟨0, by omega⟩ := by
      rw [wMinKraw]
      apply le_antisymm
      · refine csInf_le ⟨0, fun x hx => by rcases (hw_iff x).mp hx with ⟨i, rfl⟩; exact (hw_bounds i).1.le⟩
          ((hw_iff _).mpr ⟨⟨0, by omega⟩, rfl⟩)
      · refine le_csInf ⟨w ⟨0, by omega⟩, (hw_iff _).mpr ⟨⟨0, by omega⟩, rfl⟩⟩ fun x hx => ?_
        rcases (hw_iff x).mp hx with ⟨i, rfl⟩; exact hw_strict.monotone (Fin.zero_le i)
    rw [kappa, hwmin]
    have hpos : 0 < (n : ℝ) - 2 * w ⟨0, by omega⟩ := by rw [← hwmin]; exact hroots.2.2.2.2.1
    let D : ℝ := 6 * (n : ℝ) ^ 2 - 18 * (n : ℝ) + 16
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hD_pos : 0 < D := by simp only [D]; nlinarith
    let L : ℝ := Real.sqrt (3 * (n : ℝ) - 4 + Real.sqrt D)
    have hL_arg_pos : 0 < 3 * (n : ℝ) - 4 + Real.sqrt D := by
      have : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
      linarith
    have hL_pos : 0 < L := Real.sqrt_pos.mpr hL_arg_pos
    have hL_sq : L ^ 2 = 3 * (n : ℝ) - 4 + Real.sqrt D := Real.sq_sqrt hL_arg_pos.le
    -- `w_L := (n - L) / 2` is a root of `K_4^{(n)}`
    have hL_root : (krawtchoukPoly n 4).eval (((n : ℝ) - L) / 2) = 0 := by
      have h4 := hK4 hn (((n : ℝ) - L) / 2)
      have hsub : (n : ℝ) - 2 * (((n : ℝ) - L) / 2) = L := by ring
      rw [hsub] at h4
      have hbiq : L ^ 4 - (6 * (n : ℝ) - 8) * L ^ 2 + 3 * (n : ℝ) * ((n : ℝ) - 2) = 0 := by
        have hDsq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD_pos.le
        have hL4 : L ^ 4 = (L ^ 2) ^ 2 := by ring
        rw [hL4, hL_sq]
        simp only [D] at hDsq
        nlinarith [hDsq]
      linarith
    rcases (hw_iff _).mp hL_root with ⟨iL, hiL⟩
    have hge_L : L ≤ (n : ℝ) - 2 * w ⟨0, by omega⟩ := by
      have h0le : w ⟨0, by omega⟩ ≤ w iL := hw_strict.monotone (Fin.zero_le iL)
      linarith
    -- Conversely, `lam = n - 2 w_0` satisfies the same biquadratic so `lam^2 ≤ L^2`
    have h0 := (hw_iff (w ⟨0, by omega⟩)).mpr ⟨⟨0, by omega⟩, rfl⟩
    have h4 := hK4 hn (w ⟨0, by omega⟩)
    rw [h0, mul_zero] at h4
    set lam := (n : ℝ) - 2 * w ⟨0, by omega⟩
    have hquad_lam : (lam ^ 2 - (3 * (n : ℝ) - 4)) ^ 2 = D := by
      simp only [D]; nlinarith
    have hlam_sq_le : lam ^ 2 ≤ 3 * (n : ℝ) - 4 + Real.sqrt D := by
      have habs : |lam ^ 2 - (3 * (n : ℝ) - 4)| = Real.sqrt D := by
        rw [← Real.sqrt_sq_eq_abs, hquad_lam]
      linarith [le_abs_self (lam ^ 2 - (3 * (n : ℝ) - 4))]
    have hle_L : lam ≤ L := by
      nlinarith [sq_nonneg (lam - L), hL_sq]
    exact le_antisymm hle_L hge_L

end Hierarchies.Proofs
