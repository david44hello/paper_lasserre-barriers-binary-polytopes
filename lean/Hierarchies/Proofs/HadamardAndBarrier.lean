-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Hierarchies.Proofs.Krawtchouk
public import Hierarchies.Proofs.LasserreBarrier

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Sylvester--Hadamard Orthogonality & Facet Irredundancy, and Theorem 2.2 (C12, C14, C15, C16)

Proves from Lean's three standard axioms alone:
- `lem_sylvester_hadamard_proved` (C12): `N ∈ [n, 2n - 2]`, `2N ≤ 4n - 4`, `Nodup`, tight and
  strictly separating box-interior facet irredundancy witnesses for all `2N` non-box inequalities
  of `P_H(n)`, and tight-frame orthogonality `∑_k a_k a_kᵀ = N I_n`.
- `thm_kraw_barrier_a_proved` (C14): exact universal `W₀(c)` Lasserre barrier across all 0--1
  polytopes, explicit `P_sym(n, r)` attainer, `1 ≤ cOpt n r`, `cStar n r = ⌈κ_{n, r+1}⌉ - 1`,
  and closed-form brackets.
- `thm_kraw_barrier_b_proved` (C15): constructive polynomial-facet attainment via dual-BCH
  `P_Kraw(n, r)` and `Q_Kraw(n, r)`.
- `thm_kraw_barrier_c_proved` (C16): level-1 attainment on `≤ 4n - 4` facets (`± 2` integer
  coefficients) via Sylvester--Hadamard `P_H(n)` and `Q_H(n)` for every `n ≥ 2`, including
  `cStar n 1 = ⌈√n⌉ - 1` and `W₀(cStar n 1) ⊆ P_H(n)`.
-/

open scoped BigOperators
open Matrix

noncomputable section

namespace Hierarchies.Proofs

/-! ## Section 1: Sylvester--Hadamard Properties & Geometric Facet Irredundancy (C12) -/

/-- Parity of `(Nat.digits 2 m).sum` equals parity of `(m % 2) + (Nat.digits 2 (m / 2)).sum`. -/
lemma digits2_sum_mod2 (m : ℕ) :
    (Nat.digits 2 m).sum % 2 = (m % 2 + (Nat.digits 2 (m / 2)).sum) % 2 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [Nat.digits_def' (by omega : 1 < 2) (Nat.pos_of_ne_zero hm)]
    simp

/-- Parity of popcount of bitwise AND is additive in `k` (mod 2):
`sylvesterEntry (k₁ ^^^ k₂) j = sylvesterEntry k₁ j * sylvesterEntry k₂ j`. -/
lemma digits2_and_xor_mod2 (a b j : ℕ) :
    (Nat.digits 2 ((a ^^^ b) &&& j)).sum % 2 =
      ((Nat.digits 2 (a &&& j)).sum + (Nat.digits 2 (b &&& j)).sum) % 2 := by
  induction j using Nat.strong_induction_on generalizing a b with
  | h j ih =>
    by_cases hj : j = 0
    · subst hj; simp
    · have h1 := digits2_sum_mod2 ((a ^^^ b) &&& j)
      have h2 := digits2_sum_mod2 (a &&& j)
      have h3 := digits2_sum_mod2 (b &&& j)
      have hdiv_all : ∀ x y : ℕ, (x &&& y) / 2 = (x / 2) &&& (y / 2) := fun x y => by
        have hsr : ∀ m : ℕ, m / 2 = m >>> 1 := fun m => (Nat.shiftRight_eq_div_pow m 1).symm
        rw [hsr, hsr x, hsr y, Nat.shiftRight_and_distrib]
      have hdiv_xor : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
        have hsr : ∀ m : ℕ, m / 2 = m >>> 1 := fun m => (Nat.shiftRight_eq_div_pow m 1).symm
        rw [hsr, hsr a, hsr b, Nat.shiftRight_xor_distrib]
      have hmod_bit : ∀ m : ℕ, m % 2 = if m.testBit 0 then 1 else 0 := fun m => by
        rw [Nat.testBit_zero]
        have hm2 : m % 2 < 2 := Nat.mod_lt m (by omega)
        by_cases h : m % 2 = 1
        · simp [h]
        · have h0 : m % 2 = 0 := by omega
          simp [h0]
      have hmod_and : ∀ x y : ℕ, (x &&& y) % 2 = (x % 2) * (y % 2) := fun x y => by
        rw [hmod_bit (x &&& y), hmod_bit x, hmod_bit y, Nat.testBit_and]
        cases x.testBit 0 <;> cases y.testBit 0 <;> simp
      have hmod_xor : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
        rw [hmod_bit (a ^^^ b), hmod_bit a, hmod_bit b, Nat.testBit_xor]
        cases a.testBit 0 <;> cases b.testBit 0 <;> simp
      have hih := ih (j / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hj) (by omega)) (a / 2) (b / 2)
      rw [h1, hdiv_all, hdiv_xor, hmod_and, hmod_xor]
      rw [Nat.add_mod, hih, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, h2, h3, hdiv_all, hdiv_all, hmod_and, hmod_and]
      have hbit : (a % 2 + b % 2) % 2 * (j % 2) % 2 = (a % 2 * (j % 2) + b % 2 * (j % 2)) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2 <;>
          simp [ha, hb, hj2]
      omega

/-- Symmetry of `sylvesterEntry`: `sylvesterEntry k j = sylvesterEntry j k`. -/
lemma sylvesterEntry_comm (k j : ℕ) : sylvesterEntry k j = sylvesterEntry j k := by
  simp only [sylvesterEntry, Nat.and_comm]

/-- `sylvesterEntry k j ∈ {-1, +1}`. -/
lemma sylvesterEntry_sign (k j : ℕ) : sylvesterEntry k j = 1 ∨ sylvesterEntry k j = -1 := by
  simp only [sylvesterEntry]; split_ifs <;> simp

/-- Multiplicativity of `sylvesterEntry` in `j` under bitwise XOR. -/
lemma sylvesterEntry_xor_right (k i j : ℕ) :
    sylvesterEntry k (i ^^^ j) = sylvesterEntry k i * sylvesterEntry k j := by
  rw [sylvesterEntry_comm k (i ^^^ j), sylvesterEntry_comm k i, sylvesterEntry_comm k j]
  simp only [sylvesterEntry, digits2_and_xor_mod2]
  have ha : (Nat.digits 2 (i &&& k)).sum % 2 < 2 := Nat.mod_lt _ (by omega)
  have hb : (Nat.digits 2 (j &&& k)).sum % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h1 : (Nat.digits 2 (i &&& k)).sum % 2 = 0 <;>
    by_cases h2 : (Nat.digits 2 (j &&& k)).sum % 2 = 0 <;>
    simp [h1, h2] <;> omega

/-- Value of `sylvesterEntry k (2^b)`: `-1` iff bit `b` of `k` is set. -/
lemma sylvesterEntry_two_pow (k b : ℕ) :
    sylvesterEntry k (2 ^ b) = if k.testBit b then -1 else 1 := by
  simp only [sylvesterEntry]
  have hand : k &&& 2 ^ b = if k.testBit b then 2 ^ b else 0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases ht : b = t
    · subst ht; cases hk : k.testBit b <;> simp
    · cases hk : k.testBit b <;> simp [ht]
  rw [hand]
  have hsum_pow : ∀ m : ℕ, (Nat.digits 2 (2 ^ m)).sum = 1 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have hpos : 0 < 2 ^ (m + 1) := by positivity
      rw [Nat.digits_def' (by omega : 1 < 2) hpos, List.sum_cons, pow_succ',
        Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2), zero_add]
      exact ih
  cases hk : k.testBit b
  · simp
  · simp only [↓reduceIte, hsum_pow b]
    norm_num

/-- Orthogonality of Sylvester--Hadamard characters over `k < 2^B`:
if `m ≠ 0` and `m < 2^B`, then `∑ k : Fin (2^B), sylvesterEntry k m = 0`. -/
lemma sum_sylvesterEntry_eq_zero (B m : ℕ) (hm0 : m ≠ 0) (hmB : m < 2 ^ B) :
    ∑ k : Fin (2 ^ B), sylvesterEntry k.val m = 0 := by
  -- Find a bit b < B where m.testBit b = true
  have hex_b : ∃ b < B, m.testBit b = true := by
    by_contra hall
    push Not at hall
    apply hm0
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.zero_testBit]
    by_cases ht : t < B
    · exact Bool.eq_false_iff.mpr (hall t ht)
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hmB (Nat.pow_le_pow_right (by omega) (le_of_not_gt ht)))
  rcases hex_b with ⟨b, hbB, hmb⟩
  have hpow_lt : 2 ^ b < 2 ^ B := Nat.pow_lt_pow_right (by omega) hbB
  have hxor_lt : ∀ k : ℕ, k < 2 ^ B → k ^^^ 2 ^ b < 2 ^ B := by
    intro k hk
    exact Nat.xor_lt_two_pow hk hpow_lt
  let toggle : Fin (2 ^ B) ≃ Fin (2 ^ B) :=
    { toFun := fun k => ⟨k.val ^^^ 2 ^ b, hxor_lt k.val k.isLt⟩
      invFun := fun k => ⟨k.val ^^^ 2 ^ b, hxor_lt k.val k.isLt⟩
      left_inv := fun k => Fin.ext (by simp [Nat.xor_assoc])
      right_inv := fun k => Fin.ext (by simp [Nat.xor_assoc]) }
  have hshift : ∑ k : Fin (2 ^ B), sylvesterEntry k.val m =
      ∑ k : Fin (2 ^ B), sylvesterEntry (toggle k).val m :=
    Fintype.sum_equiv toggle.symm _ _ (fun k => by simp)
  have hneg : ∀ k : Fin (2 ^ B), sylvesterEntry (toggle k).val m = -sylvesterEntry k.val m := by
    intro k
    change sylvesterEntry (k.val ^^^ 2 ^ b) m = -sylvesterEntry k.val m
    rw [sylvesterEntry_comm (k.val ^^^ 2 ^ b) m, sylvesterEntry_xor_right,
      sylvesterEntry_comm m k.val, sylvesterEntry_two_pow m b, hmb]
    simp
  simp_rw [hneg, Finset.sum_neg_distrib] at hshift
  linarith

/-- C12 (`lem_sylvester_hadamard`): Sylvester--Hadamard size bounds, `2N` non-box facet count,
`Nodup`, tight and strictly separating box-interior facet irredundancy witnesses for every
`g ∈ (pHadamard n).ineqs`, and tight-frame orthogonality `∑_k a_k a_kᵀ = N I_n`. -/
theorem lem_sylvester_hadamard_proved (n : ℕ) (hn : 2 ≤ n) :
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
        if i = j then (sylvesterSize n : ℝ) else 0) := by
  set B := Nat.clog 2 n
  set N := sylvesterSize n
  have hN_def : N = 2 ^ B := rfl
  have hB_pos : 1 ≤ B := by
    have h1 : 1 < n := by omega
    exact Nat.clog_pos (by omega : 1 < 2) h1
  have hn_le_N : n ≤ N := Nat.le_pow_clog (by omega : 1 < 2) n
  have hprev_lt : 2 ^ (B - 1) < n := by
    have h := Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < 2) (by omega : 1 < n)
    exact h
  have hN_le : N ≤ 2 * n - 2 := by
    have hpow : N = 2 * 2 ^ (B - 1) := by
      rw [hN_def, ← pow_succ', Nat.sub_add_cancel hB_pos]
    omega
  have hcount : (pHadamard n).nonBoxFacetCount = 2 * N := by
    simp [pHadamard, Relaxation01.nonBoxFacetCount, List.length_flatMap]
    ring
  have hcount_le : (pHadamard n).nonBoxFacetCount ≤ 4 * n - 4 := by omega
  -- Helper: signed rows (σ, k) are pairwise distinct for all k < N, σ ∈ {true, false}
  have hrow_zero : ∀ k : Fin N, hadamardRow n k ⟨0, by omega⟩ = 1 := fun k => by
    simp [hadamardRow, sylvesterEntry]
  have hrows_inj : ∀ k₁ k₂ : Fin N, hadamardRow n k₁ = hadamardRow n k₂ → k₁ = k₂ := by
    intro k₁ k₂ heq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < B
    · have h2b_lt : 2 ^ b < n := by
        have hle : 2 ^ b ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hpt := congrFun heq ⟨2 ^ b, h2b_lt⟩
      simp only [hadamardRow, sylvesterEntry_two_pow] at hpt
      cases h1 : k₁.val.testBit b <;> cases h2 : k₂.val.testBit b <;>
        simp [h1, h2] at hpt ⊢ <;> norm_num at hpt
    · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le k₁.isLt (Nat.pow_le_pow_right (by omega) (le_of_not_gt hb)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le k₂.isLt (Nat.pow_le_pow_right (by omega) (le_of_not_gt hb)))
      rw [h1, h2]
  have hrows_ne_neg : ∀ k₁ k₂ : Fin N, hadamardRow n k₁ ≠ fun i => -hadamardRow n k₂ i := by
    intro k₁ k₂ heq
    have h0 := congrFun heq ⟨0, by omega⟩
    rw [hrow_zero k₁, hrow_zero k₂] at h0
    norm_num at h0
  -- Helper: spinHalfspace injectivity on distinct sign vectors
  have hspin_inj : ∀ (a₁ a₂ : Fin n → ℝ) (R : ℝ),
      spinHalfspace a₁ R = spinHalfspace a₂ R → a₁ = a₂ := by
    intro a₁ a₂ R heq
    have ha : (spinHalfspace a₁ R).a = (spinHalfspace a₂ R).a := congrArg AffineIneq.a heq
    funext i
    have hi := congrFun ha i
    simp only [spinHalfspace] at hi
    linarith
  -- Prove (pHadamard n).ineqs.Nodup
  have hnodup : (pHadamard n).ineqs.Nodup := by
    dsimp only [pHadamard]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro k _
      rw [List.nodup_cons, List.mem_singleton]
      refine ⟨?_, List.nodup_singleton _⟩
      intro heq
      exact hrows_ne_neg k k (hspin_inj _ _ _ heq)
    · refine (List.nodup_finRange N).imp_of_mem ?_
      -- Pairwise disjointness across distinct k₁ ≠ k₂
      intro k₁ k₂ _ _ hne g hg₁ hg₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
      rcases hg₁ with rfl | rfl <;> rcases hg₂ with h | h
      · exact hne (hrows_inj k₁ k₂ (hspin_inj _ _ _ h))
      · exact hrows_ne_neg k₁ k₂ (hspin_inj _ _ _ h)
      · exact hrows_ne_neg k₂ k₁ (hspin_inj _ _ _ h.symm)
      · have h1 := hspin_inj _ _ _ h
        have h2 : hadamardRow n k₁ = hadamardRow n k₂ := by
          funext i; have := congrFun h1 i; linarith
        exact hne (hrows_inj k₁ k₂ h2)
  -- R bounds: 1 ≤ R ≤ n - 1
  set R_nat : ℕ := Nat.ceil (Real.sqrt (n : ℝ)) - 1
  set R : ℝ := (R_nat : ℝ)
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hceil_ge2 : 2 ≤ Nat.ceil (Real.sqrt (n : ℝ)) := by
    by_contra hlt
    have hle1 : Nat.ceil (Real.sqrt (n : ℝ)) ≤ 1 := by omega
    have h1 : Real.sqrt (n : ℝ) ≤ (1 : ℝ) := by
      have := Nat.le_ceil (Real.sqrt (n : ℝ))
      have hcast : (Nat.ceil (Real.sqrt (n : ℝ)) : ℝ) ≤ 1 := by exact_mod_cast hle1
      linarith
    linarith
  have hR_ge1 : 1 ≤ R_nat := by omega
  have hR_lt_sqrt : R < Real.sqrt (n : ℝ) := by
    have h1 : (Nat.ceil (Real.sqrt (n : ℝ)) : ℝ) - 1 < Real.sqrt (n : ℝ) := by
      have hpos : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have := Nat.ceil_lt_add_one hpos
      linarith
    have hcast : R = (Nat.ceil (Real.sqrt (n : ℝ)) : ℝ) - 1 := by
      simp only [R, R_nat]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hR_lt_n : R_nat ≤ n - 1 := by
    have hsq : R ^ 2 < (n : ℝ) := by
      have hRnn : 0 ≤ R := Nat.cast_nonneg _
      have h1 := sq_lt_sq' (by linarith) hR_lt_sqrt
      rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at h1
    have hRsq_nat : R_nat * R_nat < n := by
      have : (R_nat : ℝ) * (R_nat : ℝ) < (n : ℝ) := by simpa [sq] using hsq
      exact_mod_cast this
    have hR_lt : R_nat < n := by nlinarith
    omega
  -- Helper: any g ∈ (pHadamard n).ineqs is spinHalfspace s R with s ∈ {-1, +1}^n
  have hmem_sign : ∀ g ∈ (pHadamard n).ineqs,
      ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ g = spinHalfspace s R := by
    intro g hg
    simp only [pHadamard, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ⟨k, rfl | rfl⟩
    · exact ⟨hadamardRow n k, fun i => sylvesterEntry_sign k.val i.val, rfl⟩
    · refine ⟨fun i => -hadamardRow n k i, fun i => ?_, rfl⟩
      simp only [hadamardRow]
      rcases sylvesterEntry_sign k.val i.val with h | h <;> simp [h]
  -- Dot product of distinct ±1 vectors is ≤ n - 2
  have hdot_distinct : ∀ (s s' : Fin n → ℝ),
      (∀ i, s i = 1 ∨ s i = -1) → (∀ i, s' i = 1 ∨ s' i = -1) → s' ≠ s →
      (∑ i : Fin n, s' i * s i) ≤ (n : ℝ) - 2 := by
    intro s s' hs hs' hne
    have hex : ∃ i₀ : Fin n, s' i₀ ≠ s i₀ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hprod_le : ∀ i : Fin n, s' i * s i ≤ if i = i₀ then -1 else 1 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        rcases hs i with h1 | h1 <;> rcases hs' i with h2 | h2
        · exact absurd (h2.trans h1.symm) hi₀
        · simp [h1, h2]
        · simp [h1, h2]
        · exact absurd (h2.trans h1.symm) hi₀
      · rcases hs i with h1 | h1 <;> rcases hs' i with h2 | h2 <;> simp [hi, h1, h2]
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hprod_le i
    have hrhs : (∑ i : Fin n, if i = i₀ then (-1 : ℝ) else 1) = (n : ℝ) - 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : (∑ i ∈ Finset.univ.erase i₀, if i = i₀ then (-1 : ℝ) else 1) =
          ((n - 1 : ℕ) : ℝ) := by
        have h1 : ∀ i ∈ Finset.univ.erase i₀, (if i = i₀ then (-1 : ℝ) else 1) = 1 :=
          fun i hi => if_neg (Finset.ne_of_mem_erase hi)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [if_pos rfl, hrest, Nat.cast_sub (by omega), Nat.cast_one]
      ring
    linarith
  -- Geometric facet irredundancy witnesses for every g ∈ (pHadamard n).ineqs
  have hirred : ∀ g ∈ (pHadamard n).ineqs,
      (∃ x ∈ (pHadamard n).polytope,
        (∀ i : Fin n, 0 < x i ∧ x i < 1) ∧
        g.eval x = 0 ∧
        (∀ g' ∈ (pHadamard n).ineqs, g' ≠ g → 0 < g'.eval x)) ∧
      (∃ x' : Fin n → ℝ,
        (∀ i : Fin n, 0 < x' i ∧ x' i < 1) ∧
        g.eval x' < 0 ∧
        (∀ g' ∈ (pHadamard n).ineqs, g' ≠ g → 0 < g'.eval x')) := by
    intro g hg
    rcases hmem_sign g hg with ⟨s, hs, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR_ge1
    have hR_le_n1 : R ≤ (n : ℝ) - 1 := by
      have h1 : (R_nat : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hR_lt_n
      have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hss : ∑ i : Fin n, s i * s i = (n : ℝ) := by
      have h1 : ∀ i : Fin n, s i * s i = 1 := fun i => by rcases hs i with h | h <;> simp [h]
      simp [h1]
    constructor
    · -- Tight box-interior witness: spin vector (R / n) * s
      let t : ℝ := R / (n : ℝ)
      let x : Fin n → ℝ := fun i => (1 + t * s i) / 2
      have ht_pos : 0 < t := div_pos hR_pos hn_pos
      have ht_lt1 : t < 1 := (div_lt_one hn_pos).mpr (by linarith)
      have hx_int : ∀ i : Fin n, 0 < x i ∧ x i < 1 := fun i => by
        simp only [x]
        rcases hs i with h | h <;> rw [h] <;> constructor <;> linarith
      have hx_spin : ∀ i : Fin n, 2 * x i - 1 = t * s i := fun i => by simp only [x]; ring
      have hg_zero : (spinHalfspace s R).eval x = 0 := by
        rw [eval_spinHalfspace]
        have hdot : ∑ i : Fin n, s i * (2 * x i - 1) = t * (n : ℝ) := by
          simp_rw [hx_spin]
          calc ∑ i : Fin n, s i * (t * s i) = t * ∑ i : Fin n, s i * s i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = t * (n : ℝ) := by rw [hss]
        rw [hdot]; simp only [t]; field_simp [ne_of_gt hn_pos]; ring
      have hg'_pos : ∀ g' ∈ (pHadamard n).ineqs, g' ≠ spinHalfspace s R → 0 < g'.eval x := by
        intro g' hg' hne
        rcases hmem_sign g' hg' with ⟨s', hs', rfl⟩
        have hs_ne : s' ≠ s := fun heq => hne (by rw [heq])
        rw [eval_spinHalfspace]
        have hdot : ∑ i : Fin n, s' i * (2 * x i - 1) = t * ∑ i : Fin n, s' i * s i := by
          simp_rw [hx_spin]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have hd := hdot_distinct s s' hs hs' hs_ne
        have htn : t * (n : ℝ) = R := by simp only [t]; field_simp [ne_of_gt hn_pos]
        rw [hdot]
        nlinarith
      refine ⟨x, ⟨fun i => ⟨(hx_int i).1.le, (hx_int i).2.le⟩, ?_, by simp [pHadamard]⟩,
        hx_int, hg_zero, hg'_pos⟩
      intro g' hg'
      by_cases hEq : g' = spinHalfspace s R
      · rw [hEq, hg_zero]
      · exact (hg'_pos g' hg' hEq).le
    · -- Strictly separating box-interior witness: spin vector t' * s where t' = R * (n + 1) / n^2
      let t' : ℝ := R * ((n : ℝ) + 1) / ((n : ℝ) ^ 2)
      let x' : Fin n → ℝ := fun i => (1 + t' * s i) / 2
      have ht'_pos : 0 < t' := by positivity
      have ht'_lt1 : t' < 1 := by
        rw [div_lt_one (by positivity)]
        nlinarith
      have hx'_int : ∀ i : Fin n, 0 < x' i ∧ x' i < 1 := fun i => by
        simp only [x']
        rcases hs i with h | h <;> rw [h] <;> constructor <;> linarith
      have hx'_spin : ∀ i : Fin n, 2 * x' i - 1 = t' * s i := fun i => by simp only [x']; ring
      have hg_neg : (spinHalfspace s R).eval x' < 0 := by
        rw [eval_spinHalfspace]
        have hdot : ∑ i : Fin n, s i * (2 * x' i - 1) = t' * (n : ℝ) := by
          simp_rw [hx'_spin]
          calc ∑ i : Fin n, s i * (t' * s i) = t' * ∑ i : Fin n, s i * s i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = t' * (n : ℝ) := by rw [hss]
        rw [hdot]
        have hgt : R < t' * (n : ℝ) := by
          simp only [t']
          have h1 : R * ((n : ℝ) + 1) / (n : ℝ) ^ 2 * (n : ℝ) = R + R / (n : ℝ) := by
            field_simp [ne_of_gt hn_pos]
          rw [h1]
          have : 0 < R / (n : ℝ) := div_pos hR_pos hn_pos
          linarith
        linarith
      have hg'_pos : ∀ g' ∈ (pHadamard n).ineqs, g' ≠ spinHalfspace s R → 0 < g'.eval x' := by
        intro g' hg' hne
        rcases hmem_sign g' hg' with ⟨s', hs', rfl⟩
        have hs_ne : s' ≠ s := fun heq => hne (by rw [heq])
        rw [eval_spinHalfspace]
        have hdot : ∑ i : Fin n, s' i * (2 * x' i - 1) = t' * ∑ i : Fin n, s' i * s i := by
          simp_rw [hx'_spin]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have hd := hdot_distinct s s' hs hs' hs_ne
        have hlt_R : t' * ((n : ℝ) - 2) < R := by
          simp only [t']
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        rw [hdot]
        nlinarith
      exact ⟨x', hx'_int, hg_neg, hg'_pos⟩
  -- Tight-frame orthogonality: ∑ k, hadamardRow n k i * hadamardRow n k j = if i = j then N else 0
  have horth : ∀ i j : Fin n,
      ∑ k : Fin N, hadamardRow n k i * hadamardRow n k j = if i = j then (N : ℝ) else 0 := by
    intro i j
    have hprod : ∀ k : Fin N, hadamardRow n k i * hadamardRow n k j =
        sylvesterEntry k.val (i.val ^^^ j.val) := fun k => by
      simp only [hadamardRow, sylvesterEntry_xor_right]
    simp_rw [hprod]
    by_cases hij : i = j
    · subst hij
      simp [sylvesterEntry, Nat.xor_self]
    · rw [if_neg hij]
      have hm0 : i.val ^^^ j.val ≠ 0 := by
        intro h
        apply hij
        apply Fin.ext
        apply Nat.eq_of_testBit_eq
        intro t
        have ht := congrArg (fun m : ℕ => m.testBit t) h
        rw [Nat.testBit_xor, Nat.zero_testBit] at ht
        cases h1 : i.val.testBit t <;> cases h2 : j.val.testBit t <;> simp [h1, h2] at ht ⊢
      have hmB : i.val ^^^ j.val < 2 ^ B :=
        Nat.xor_lt_two_pow (lt_of_lt_of_le i.isLt hn_le_N) (lt_of_lt_of_le j.isLt hn_le_N)
      exact sum_sylvesterEntry_eq_zero B (i.val ^^^ j.val) hm0 hmB
  exact ⟨hn_le_N, hN_le, hcount, hcount_le, hnodup, hirred, horth⟩

/-! ## Section 2: Exact Universal Lasserre Barrier (C14) and Dual-BCH Attainment (C15) -/

/-- Helper: existence of a unit vector `w0 : SubsetsLe n r → ℝ` whose `A₁(Q_n^{≤ r})`
quadratic form equals `kappa n (r + 1)`. -/
lemma exists_unit_vec_quad_eq_kappa (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    ∃ w0 : SubsetsLe n r → ℝ,
      (∑ A : SubsetsLe n r, w0 A ^ 2 = 1) ∧
      (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
        w0 A * weightedCubeAdj n r (fun _ => 1) A B * w0 B = kappa n (r + 1)) := by
  have hop := lem_kraw_compress_a_opnorm_proved n r hn hr1 hrn
  have hspec := hermitian_rayleigh_le_maxEig (krawTridiag_isHermitian n r)
  rcases hspec.2.1 with ⟨lam, hlam_eq, u, hu_ne, hu⟩
  have hlam_kap : lam = kappa n (r + 1) := by rw [hlam_eq, hop.2]
  have hu_pos : 0 < ∑ s : Fin (r + 1), u s ^ 2 := by
    have hex : ∃ s, u s ≠ 0 := by by_contra h; push Not at h; exact hu_ne (funext h)
    rcases hex with ⟨s₀, hs₀⟩
    exact Finset.sum_pos' (fun s _ => sq_nonneg _) ⟨s₀, Finset.mem_univ _, sq_pos_of_ne_zero hs₀⟩
  let normu : ℝ := Real.sqrt (∑ s : Fin (r + 1), u s ^ 2)
  have hnormu_pos : 0 < normu := Real.sqrt_pos.mpr hu_pos
  let γ : Fin (r + 1) → ℝ := fun s => u s / normu
  have hγ_norm : ∑ s : Fin (r + 1), γ s ^ 2 = 1 := by
    simp only [γ, div_pow, ← Finset.sum_div, normu, Real.sq_sqrt hu_pos.le]
    exact div_self (ne_of_gt hu_pos)
  have hγ_quad : ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), γ a * krawTridiag n r a b * γ b =
      kappa n (r + 1) := by
    have hq_u : ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), u a * krawTridiag n r a b * u b =
        lam * ∑ s : Fin (r + 1), u s ^ 2 := by
      have h1 : ∀ a, ∑ b, u a * krawTridiag n r a b * u b = u a * (krawTridiag n r).mulVec u a :=
        fun a => by simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [h1, hu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hpull : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), γ a * krawTridiag n r a b * γ b) =
        (∑ a : Fin (r + 1), ∑ b : Fin (r + 1), u a * krawTridiag n r a b * u b) / normu ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => by simp only [γ]; ring
    rw [hpull, hq_u]
    simp only [normu]
    rw [Real.sq_sqrt hu_pos.le, mul_div_cancel_right₀ _ (ne_of_gt hu_pos), hlam_kap]
  have hsym := symm_lift_quad_form n r (by omega) hrn γ
  dsimp only at hsym
  refine ⟨fun A => γ ⟨A.val.card, Nat.lt_succ_of_le A.property⟩ / Real.sqrt ((n.choose A.val.card : ℕ) : ℝ),
    by rw [hsym.1, hγ_norm], by rw [hsym.2, hγ_quad]⟩

/-- Helper: `A₁(Q_n^{≤ r})` quadratic form is bounded by `kappa n (r + 1) * ‖w‖₂²`. -/
lemma weightedCubeAdj_one_quad_le_kappa (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1)
    (w : SubsetsLe n r → ℝ) :
    (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
      w A * weightedCubeAdj n r (fun _ => 1) A B * w B) ≤
    kappa n (r + 1) * ∑ A : SubsetsLe n r, w A ^ 2 := by
  have hop := lem_kraw_compress_a_opnorm_proved n r hn hr1 hrn
  let wx : EuclideanSpace ℝ (SubsetsLe n r) := WithLp.toLp 2 w
  have hinner : inner ℝ wx ((weightedCubeAdj n r (fun _ => 1)).toEuclideanLin wx) =
      ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, w A * weightedCubeAdj n r (fun _ => 1) A B * w B := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, wx]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun B _ => by ring
  have hnorm_sq : ‖wx‖ ^ 2 = ∑ A : SubsetsLe n r, w A ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun A _ => by simp [wx]
  have hcs := real_inner_le_norm wx ((weightedCubeAdj n r (fun _ => 1)).toEuclideanLin wx)
  have hop_bd := ContinuousLinearMap.le_opNorm
    ((weightedCubeAdj n r (fun _ => 1)).toEuclideanLin.toContinuousLinearMap) wx
  calc ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, w A * weightedCubeAdj n r (fun _ => 1) A B * w B
      = inner ℝ wx ((weightedCubeAdj n r (fun _ => 1)).toEuclideanLin wx) := hinner.symm
    _ ≤ ‖wx‖ * ‖(weightedCubeAdj n r (fun _ => 1)).toEuclideanLin wx‖ := hcs
    _ ≤ ‖wx‖ * (matOpNorm (weightedCubeAdj n r (fun _ => 1)) * ‖wx‖) :=
        mul_le_mul_of_nonneg_left hop_bd (norm_nonneg _)
    _ = matOpNorm (weightedCubeAdj n r (fun _ => 1)) * ‖wx‖ ^ 2 := by ring
    _ = kappa n (r + 1) * ∑ A : SubsetsLe n r, w A ^ 2 := by rw [hop.1, hop.2, hnorm_sq]

/-- C14 (`thm_kraw_barrier_a`): Exact universal `W₀(c)` Lasserre barrier across all 0--1 polytopes,
including explicit attainment by `P_sym(n, r)` for every `n ≥ 2`, `1 ≤ r ≤ n - 1`. -/
theorem thm_kraw_barrier_a_proved (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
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
  have hroots := lem_kraw_compress_a_roots_proved n r hn hr1 hrn
  have hsand := lem_kraw_compress_a_sandwich_proved n r hn hr1 hrn
  have hkap_pos : 0 < kappa n (r + 1) := hroots.2.2.2.2.1
  have hkap_lt_n : kappa n (r + 1) < (n : ℝ) := hsand.2.1
  -- 1. Universal barrier
  have huniv : ∀ (P : Relaxation01 n) (c : ℕ),
      kappa n (r + 1) ≤ (c : ℝ) → W0 n c ⊆ P.polytope →
      halfVec n ∈ lasSet P r ∧
      (P.intHull = ∅ → ((r + 1 : ℕ) : ℕ∞) ≤ lasRank P) := by
    intro P c hkc hW
    have hc1 : 1 ≤ c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      rw [hc0, Nat.cast_zero] at hkc
      linarith
    have hhalf : halfVec n ∈ lasSet P r :=
      halfVec_mem_lasSet_of_W0_quad_bound P hc1 hW (fun w =>
        (weightedCubeAdj_one_quad_le_kappa n r hn hr1 hrn w).trans
          (mul_le_mul_of_nonneg_right hkc (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    refine ⟨hhalf, fun hI => ?_⟩
    apply le_hierarchyRank_of_antitone_ne (lasSet P) P.intHull (lasSet_antitone P) (intHull_subset_lasSet P)
    intro heq
    have hmem : halfVec n ∈ P.intHull := heq ▸ hhalf
    rw [hI] at hmem
    exact hmem
  -- 2. Bounds on cOpt n r: 1 ≤ cOpt n r, cOpt n r < kappa, cOpt n r ≤ n - 1
  have hcopt_ge1 : 1 ≤ cOpt n r := by
    have hsq_gt1 : (1 : ℝ) < Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ) := by
      have hprod : 2 ≤ r * (n - r + 1) := by
        have h1 : 2 ≤ n - r + 1 := by omega
        nlinarith
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 1 < r * (n - r + 1)))
    have hkap_gt1 : (1 : ℝ) < kappa n (r + 1) := lt_of_lt_of_le hsq_gt1 hsand.1
    have hceil_ge2 : 2 ≤ Nat.ceil (kappa n (r + 1)) := by
      by_contra hlt
      have hle1 : Nat.ceil (kappa n (r + 1)) ≤ 1 := by omega
      have : kappa n (r + 1) ≤ (1 : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hle1)
      linarith
    simp only [cOpt]; omega
  have hcopt_lt_kap : (cOpt n r : ℝ) < kappa n (r + 1) := by
    simp only [cOpt]
    have hceil_pos : 1 ≤ Nat.ceil (kappa n (r + 1)) := by
      have : 1 ≤ Nat.ceil (kappa n (r + 1)) - 1 := hcopt_ge1; omega
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    have := Nat.ceil_lt_add_one hkap_pos.le
    linarith
  have hcopt_le_n1 : cOpt n r ≤ n - 1 := by
    simp only [cOpt]
    have hceil_le : Nat.ceil (kappa n (r + 1)) ≤ n := Nat.ceil_le.mpr hkap_lt_n.le
    omega
  -- 3. Explicit pSym n r attainer
  have hpsym_W0 : W0 n (cOpt n r) ⊆ (pSym n r).polytope := by
    refine W0_subset_of_spinHalfspaces (pSym n r) rfl ?_
    intro g hg
    simp only [pSym, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨s, rfl⟩
    exact ⟨fun i => if s i then 1 else -1, fun i => by cases h : s i <;> simp [h], rfl⟩
  have hpsym_las : lasSet (pSym n r) r = ∅ := by
    rcases exists_unit_vec_quad_eq_kappa n r hn hr1 hrn with ⟨w0, hw_norm, hw_quad⟩
    refine lasSet_empty_of_indep_dist (pSym n r)
      (fun (s : Fin n → Bool) (i : Fin n) => if s i then (1 : ℝ) else -1)
      (cOpt n r : ℝ)
      (fun s i => by cases h : s i <;> simp [h])
      (fun S hS _ => fullSign_indep n S hS)
      (fun s => by
        simp only [pSym, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
        exact ⟨s, rfl⟩)
      w0 (kappa n (r + 1)) hcopt_lt_kap hw_norm hw_quad
  have hpsym_int : (pSym n r).intHull = ∅ := by
    have hsub := intHull_subset_lasSet (pSym n r) r
    rw [hpsym_las] at hsub
    exact Set.subset_empty_iff.mp hsub
  have hpsym_rank : lasRank (pSym n r) ≤ (r : ℕ∞) :=
    hierarchyRank_le_of_eq (lasSet (pSym n r)) (pSym n r).intHull (t := r) (by rw [hpsym_las, hpsym_int])
  -- 4. Exact cStar n r = cOpt n r
  have hcstar_eq : cStar n r = cOpt n r := by
    let S : Set ℕ := {c : ℕ | ∃ P : Relaxation01 n,
      P.intHull = ∅ ∧ W0 n c ⊆ P.polytope ∧ lasRank P ≤ (r : ℕ∞)}
    have hmem : cOpt n r ∈ S := ⟨pSym n r, hpsym_int, hpsym_W0, hpsym_rank⟩
    have hbdd : ∀ c ∈ S, c ≤ cOpt n r := by
      rintro c ⟨P, hI, hW, hrank⟩
      by_contra hgt
      have hge : Nat.ceil (kappa n (r + 1)) ≤ c := by
        simp only [cOpt] at hgt
        have : 1 ≤ Nat.ceil (kappa n (r + 1)) := by
          have := hcopt_ge1; simp only [cOpt] at this; omega
        omega
      have hkc : kappa n (r + 1) ≤ (c : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hge)
      have hlb := (huniv P c hkc hW).2 hI
      have hle : ((r + 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := le_trans hlb hrank
      have hnat : r + 1 ≤ r := Nat.cast_le.mp hle
      omega
    have hBddAbove : BddAbove S := ⟨cOpt n r, hbdd⟩
    exact le_antisymm (csSup_le ⟨cOpt n r, hmem⟩ hbdd) (le_csSup hBddAbove hmem)
  -- 5. Closed-form brackets
  have hlb_br : Nat.ceil (Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ)) - 1 ≤ cStar n r := by
    rw [hcstar_eq, cOpt]
    exact Nat.sub_le_sub_right (Nat.ceil_mono hsand.1) 1
  have hub_br : 2 * r ≤ n + 1 →
      cStar n r ≤ Nat.ceil (2 * Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ)) - 1 := fun h2r => by
    rw [hcstar_eq, cOpt]
    exact Nat.sub_le_sub_right (Nat.ceil_mono (hsand.2.2 h2r).le) 1
  exact ⟨huniv, ⟨hpsym_int, hpsym_W0, hpsym_las, hpsym_rank⟩, hcopt_ge1,
    hcstar_eq, hlb_br, hcstar_eq.symm ▸ hcopt_le_n1, hub_br⟩

/-- C15 (`thm_kraw_barrier_b`): Constructive polynomial-facet attainment via dual-BCH
`P_Kraw(n, r)` and `Q_Kraw(n, r)` for `n = 2^m - 1`, `m ≥ 3`, `1 ≤ r ≤ (n - 1) / 2`. -/
theorem thm_kraw_barrier_b_proved (m r : ℕ) (hm : 3 ≤ m) (hr1 : 1 ≤ r) (hr : 2 * r ≤ (2 ^ m - 1) - 1) :
    have hm0 : m ≠ 0 := by omega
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
  have hm0 : m ≠ 0 := by omega
  set n := 2 ^ m - 1
  have hn7 : 7 ≤ n := by
    have : 8 ≤ 2 ^ m := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) hm)
    omega
  have hn2 : 2 ≤ n := by omega
  have hrn : r ≤ n - 1 := by omega
  have hbch := lem_bch_indep_proved m r hm hr1 hr
  have hbar := thm_kraw_barrier_a_proved n r hn2 hr1 hrn
  have hcstar_eq : cStar n r = cOpt n r := hbar.2.2.2.1
  have hcopt_ge1 : 1 ≤ cOpt n r := hbar.2.2.1
  have hcopt_le_n1 : cOpt n r ≤ n - 1 := hcstar_eq ▸ hbar.2.2.2.2.2.1
  have hroots := lem_kraw_compress_a_roots_proved n r hn2 hr1 hrn
  have hcopt_lt_kap : (cOpt n r : ℝ) < kappa n (r + 1) := by
    simp only [cOpt]
    have hceil_pos : 1 ≤ Nat.ceil (kappa n (r + 1)) := by
      have := hcopt_ge1; simp only [cOpt] at this; omega
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    have := Nat.ceil_lt_add_one hroots.2.2.2.2.1.le
    linarith
  letI : Fintype (BCHParam m r) := Fintype.ofFinite _
  haveI : Nonempty (BCHParam m r) := ⟨(0, 0)⟩
  have ha_sign : ∀ (v : BCHParam m r) (i : Fin n),
      bchSignVec m r hm0 v i = 1 ∨ bchSignVec m r hm0 v i = -1 := fun v i => by
    simp only [bchSignVec, zmod2Sign]; split_ifs <;> simp
  have ha_mem : ∀ v : BCHParam m r,
      spinHalfspace (bchSignVec m r hm0 v) (cOpt n r : ℝ) ∈ (pKraw m r hm0).ineqs := by
    intro v
    dsimp only [pKraw]
    rw [List.mem_map]
    refine ⟨bchSignVec m r hm0 v, ?_, rfl⟩
    rw [Finset.mem_toList]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
  rcases exists_unit_vec_quad_eq_kappa n r hn2 hr1 hrn with ⟨w0, hw_norm, hw_quad⟩
  have hP_las : lasSet (pKraw m r hm0) r = ∅ :=
    lasSet_empty_of_indep_dist (pKraw m r hm0) (bchSignVec m r hm0) (cOpt n r : ℝ)
      ha_sign hbch.2.2 ha_mem w0 (kappa n (r + 1)) hcopt_lt_kap hw_norm hw_quad
  have hP_int : (pKraw m r hm0).intHull = ∅ := by
    have hsub := intHull_subset_lasSet (pKraw m r hm0) r
    rw [hP_las] at hsub
    exact Set.subset_empty_iff.mp hsub
  have hQ_int : (qKraw m r hm0).intHull = {(0 : Fin (n + 1) → ℝ)} :=
    thm_cone_lift_int_hull_proved (pKraw m r hm0) hP_int
  have hP_W0 : W0 n (cStar n r) ⊆ (pKraw m r hm0).polytope := by
    rw [hcstar_eq]
    refine W0_subset_of_spinHalfspaces (pKraw m r hm0) rfl ?_
    intro g hg
    dsimp only [pKraw] at hg
    rw [List.mem_map] at hg
    rcases hg with ⟨a, ha, rfl⟩
    rw [Finset.mem_toList, Finset.mem_image] at ha
    rcases ha with ⟨v, _, rfl⟩
    exact ⟨bchSignVec m r hm0 v, ha_sign v, rfl⟩
  have hP_rank : lasRank (pKraw m r hm0) ≤ (r : ℕ∞) :=
    hierarchyRank_le_of_eq (lasSet (pKraw m r hm0)) (pKraw m r hm0).intHull (t := r)
      (by rw [hP_las, hP_int])
  have hQ_las_sub : lasSet (qKraw m r hm0) r ⊆ {(0 : Fin (n + 1) → ℝ)} :=
    lasSet_coneLift_subset_zero_of_indep_dist hr1 (pKraw m r hm0) (bchSignVec m r hm0)
      (cOpt n r : ℝ) ha_sign hbch.2.2 ha_mem w0 (kappa n (r + 1)) hcopt_lt_kap hw_norm hw_quad
  have hQ_las_eq : lasSet (qKraw m r hm0) r = (qKraw m r hm0).intHull :=
    Set.Subset.antisymm (hQ_int.symm ▸ hQ_las_sub) (intHull_subset_lasSet (qKraw m r hm0) r)
  have hQ_rank : lasRank (qKraw m r hm0) ≤ (r : ℕ∞) :=
    hierarchyRank_le_of_eq (lasSet (qKraw m r hm0)) (qKraw m r hm0).intHull (t := r) hQ_las_eq
  have hprot := lem_kraw_compress_b_proved (pKraw m r hm0) hn2 (hcstar_eq ▸ hcopt_ge1)
    (hcstar_eq ▸ hcopt_le_n1) hP_int hP_W0
  have hceil_pos : 1 ≤ Nat.ceil (kappa n (r + 1)) := by
    have := hcopt_ge1; simp only [cOpt] at this; omega
  have hadd1 : cStar n r + 1 = Nat.ceil (kappa n (r + 1)) := by
    rw [hcstar_eq, cOpt]; omega
  have hsand := lem_kraw_compress_a_sandwich_proved n r hn2 hr1 hrn
  have hsqrt_le : Nat.ceil (Real.sqrt ((r * (n - r + 1) : ℕ) : ℝ)) ≤ cStar n r + 1 := by
    rw [hadd1]; exact Nat.ceil_mono hsand.1
  exact ⟨hbch.1, hP_int, hQ_int, hP_W0, hP_rank, hQ_rank,
    hprot.1, hprot.2.2.2.2.1, hprot.2.2.2.2.2.1, hprot.2.1, hprot.2.2.1, hprot.2.2.2.1,
    hprot.2.2.2.2.2.2.1, hprot.2.2.2.2.2.2.2.2.2.2.1, hprot.2.2.2.2.2.2.2.2.2.2.2,
    hprot.2.2.2.2.2.2.2.1, hprot.2.2.2.2.2.2.2.2.1, hprot.2.2.2.2.2.2.2.2.2.1,
    hadd1, hsqrt_le⟩

/-! ## Section 3: Level-1 Sylvester--Hadamard Attainment (C16) -/

/-- Quadratic level-1 SOS identity for Sylvester--Hadamard `P_H(n)` evaluated on any moment vector
`y : Finset (Fin n) → ℝ` (used for both `P_H(n)` and `Q_H(n)` via `y₀`). -/
lemma hadamard_sos_identity (n : ℕ) (hn : 2 ≤ n) (y : Finset (Fin n) → ℝ) :
    let N := sylvesterSize n
    let R : ℝ := ((Nat.ceil (Real.sqrt (n : ℝ)) - 1 : ℕ) : ℝ)
    let vSign : Fin N → Bool → SubsetsLe n 1 → ℝ := fun k b A =>
      if A.val = ∅ then R
      else ∑ i : Fin n, if A.val = {i} then (if b then (1 : ℝ) else -1) * hadamardRow n k i else 0
    let uSign : Fin N → Bool → SubsetsLe n 1 → ℝ := fun k b I =>
      ∑ A : SubsetsLe n 1, spinCoeff A.val I.val * vSign k b A
    (∑ k : Fin N, ∑ b : Bool, ∑ I : SubsetsLe n 1, ∑ J : SubsetsLe n 1,
      uSign k b I *
        localizingMatrix 1 (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R) y I J *
        uSign k b J) =
    2 * R * (N : ℝ) * (R ^ 2 - (n : ℝ)) * y ∅ := by
  intro N R vSign uSign
  have hhad := lem_sylvester_hadamard_proved n hn
  have horth := hhad.2.2.2.2.2.2
  have hstep : ∀ (k : Fin N) (b : Bool),
      (∑ I : SubsetsLe n 1, ∑ J : SubsetsLe n 1,
        uSign k b I *
          localizingMatrix 1 (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R) y I J *
          uSign k b J) =
      R * (∑ A : SubsetsLe n 1, ∑ B : SubsetsLe n 1,
        vSign k b A * vSign k b B * spinMoment y (symmDiff A.val B.val)) -
      ∑ m : Fin n, ((if b then (1 : ℝ) else -1) * hadamardRow n k m) *
        (∑ A : SubsetsLe n 1, ∑ B : SubsetsLe n 1,
          vSign k b A * vSign k b B * spinMoment y (symmDiff (symmDiff A.val B.val) {m})) :=
    fun k b => localizingMatrix_spinHalfspace_spinBasis _ R y (vSign k b)
  simp_rw [hstep, Finset.sum_sub_distrib]
  -- Helper: split a sum over SubsetsLe n 1 into ∅ and singletons {i}
  let emptyIdx : SubsetsLe n 1 := ⟨∅, Nat.zero_le 1⟩
  let singIdx : Fin n → SubsetsLe n 1 := fun i => ⟨{i}, by simp⟩
  have hsum_le1 : ∀ F : SubsetsLe n 1 → ℝ,
      ∑ A : SubsetsLe n 1, F A = F emptyIdx + ∑ i : Fin n, F (singIdx i) := by
    intro F
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ emptyIdx)]
    congr 1
    symm
    refine Finset.sum_nbij singIdx ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
      intro heq
      have := congrArg Subtype.val heq
      exact Finset.singleton_ne_empty i this
    · intro i₁ _ i₂ _ hEq
      exact Finset.singleton_injective (congrArg Subtype.val hEq)
    · intro A hA
      have hne : A ≠ emptyIdx := (Finset.mem_erase.mp (Finset.mem_coe.mp hA)).1
      have hne_val : A.val ≠ ∅ := fun h => hne (Subtype.ext h)
      have hpos : 0 < A.val.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne_val)
      have hcard1 : A.val.card = 1 := le_antisymm A.property hpos
      rcases Finset.card_eq_one.mp hcard1 with ⟨i, hi⟩
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), Subtype.ext hi.symm⟩
    · intro _ _; rfl
  have hv_empty : ∀ k b, vSign k b emptyIdx = R := fun k b => by simp [vSign, emptyIdx]
  have hv_sing : ∀ k b i, vSign k b (singIdx i) = (if b then (1 : ℝ) else -1) * hadamardRow n k i := by
    intro k b i
    simp only [vSign, singIdx, Finset.singleton_ne_empty, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have : ({i} : Finset (Fin n)) ≠ {j} := fun h => hji (Finset.singleton_injective h).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hspin_empty : spinMoment y ∅ = y ∅ := by simp [spinMoment, spinCoeff]
  have hspin_bot : spinMoment y ⊥ = y ∅ := hspin_empty
  -- Evaluate Term 1
  have ht1 :
      (∑ k : Fin N, ∑ b : Bool,
        R * ∑ A : SubsetsLe n 1, ∑ B : SubsetsLe n 1,
          vSign k b A * vSign k b B * spinMoment y (symmDiff A.val B.val)) =
      2 * R ^ 3 * (N : ℝ) * y ∅ + 2 * R * (N : ℝ) * (n : ℝ) * y ∅ := by
    have hinner : ∀ k : Fin N,
        (∑ b : Bool, R * ∑ A : SubsetsLe n 1, ∑ B : SubsetsLe n 1,
          vSign k b A * vSign k b B * spinMoment y (symmDiff A.val B.val)) =
        2 * R ^ 3 * y ∅ + 2 * R * ∑ i : Fin n, ∑ j : Fin n,
          hadamardRow n k i * hadamardRow n k j * spinMoment y (symmDiff {i} {j}) := by
      intro k
      have hb : ∀ b : Bool,
          (∑ A : SubsetsLe n 1, ∑ B : SubsetsLe n 1,
            vSign k b A * vSign k b B * spinMoment y (symmDiff A.val B.val)) =
          R ^ 2 * y ∅ +
          (if b then (1 : ℝ) else -1) *
            (2 * R * ∑ i : Fin n, hadamardRow n k i * spinMoment y {i}) +
          ∑ i : Fin n, ∑ j : Fin n,
            hadamardRow n k i * hadamardRow n k j * spinMoment y (symmDiff {i} {j}) := by
        intro b
        rw [hsum_le1]
        simp_rw [hsum_le1, hv_empty, hv_sing]
        simp only [emptyIdx, singIdx, symmDiff_self, hspin_bot, ← Finset.bot_eq_empty,
          bot_symmDiff, symmDiff_bot]
        have hcross :
            (∑ i : Fin n, R * ((if b then (1 : ℝ) else -1) * hadamardRow n k i) * spinMoment y {i}) +
            (∑ i : Fin n, (if b then (1 : ℝ) else -1) * hadamardRow n k i * R * spinMoment y {i}) =
            (if b then (1 : ℝ) else -1) * (2 * R * ∑ i : Fin n, hadamardRow n k i * spinMoment y {i}) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hdiag :
            (∑ i : Fin n, ∑ j : Fin n,
              (if b then (1 : ℝ) else -1) * hadamardRow n k i *
                ((if b then (1 : ℝ) else -1) * hadamardRow n k j) * spinMoment y (symmDiff {i} {j})) =
            ∑ i : Fin n, ∑ j : Fin n,
              hadamardRow n k i * hadamardRow n k j * spinMoment y (symmDiff {i} {j}) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          cases b <;> simp <;> ring
        rw [Finset.sum_add_distrib, hdiag]
        have hR2 : R * R * y ⊥ = R ^ 2 * y ⊥ := by ring
        rw [hR2]
        linarith
      simp_rw [hb]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      ring
    simp_rw [hinner, Finset.sum_add_distrib]
    have hconst : (∑ _k : Fin N, 2 * R ^ 3 * y ∅) = 2 * R ^ 3 * (N : ℝ) * y ∅ := by
      simp [Finset.sum_const]; ring
    have hquad :
        (∑ k : Fin N, 2 * R * ∑ i : Fin n, ∑ j : Fin n,
          hadamardRow n k i * hadamardRow n k j * spinMoment y (symmDiff {i} {j})) =
        2 * R * (N : ℝ) * (n : ℝ) * y ∅ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      conv_lhs => arg 2; arg 2; ext i; rw [Finset.sum_comm]
      have hterm : ∀ i j : Fin n,
          (∑ k : Fin N, hadamardRow n k i * hadamardRow n k j * spinMoment y (symmDiff {i} {j})) =
          if i = j then (N : ℝ) * y ∅ else 0 := by
        intro i j
        rw [← Finset.sum_mul, horth i j]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, symmDiff_self, hspin_bot]; rfl
        · simp [hij]
      simp_rw [hterm]
      have hsum : (∑ i : Fin n, ∑ j : Fin n, if i = j then (N : ℝ) * y ∅ else 0) =
          (N : ℝ) * (n : ℝ) * y ∅ := by
        simp [Finset.sum_const]; ring
      rw [hsum]; ring
    rw [hconst, hquad]
  -- Evaluate Term 2
  have ht2 :
      (∑ k : Fin N, ∑ b : Bool, ∑ m : Fin n,
        ((if b then (1 : ℝ) else -1) * hadamardRow n k m) *
          (∑ A : SubsetsLe n 1, ∑ B : SubsetsLe n 1,
            vSign k b A * vSign k b B * spinMoment y (symmDiff (symmDiff A.val B.val) {m}))) =
      4 * R * (N : ℝ) * (n : ℝ) * y ∅ := by
    have hinner : ∀ (k : Fin N) (m : Fin n),
        (∑ b : Bool, ((if b then (1 : ℝ) else -1) * hadamardRow n k m) *
          (∑ A : SubsetsLe n 1, ∑ B : SubsetsLe n 1,
            vSign k b A * vSign k b B * spinMoment y (symmDiff (symmDiff A.val B.val) {m}))) =
        4 * R * ∑ i : Fin n, hadamardRow n k m * hadamardRow n k i * spinMoment y (symmDiff {i} {m}) := by
      intro k m
      have hb : ∀ b : Bool,
          (∑ A : SubsetsLe n 1, ∑ B : SubsetsLe n 1,
            vSign k b A * vSign k b B * spinMoment y (symmDiff (symmDiff A.val B.val) {m})) =
          R ^ 2 * spinMoment y {m} +
          (if b then (1 : ℝ) else -1) *
            (2 * R * ∑ i : Fin n, hadamardRow n k i * spinMoment y (symmDiff {i} {m})) +
          ∑ i : Fin n, ∑ j : Fin n,
            hadamardRow n k i * hadamardRow n k j *
              spinMoment y (symmDiff (symmDiff {i} {j}) {m}) := by
        intro b
        rw [hsum_le1]
        simp_rw [hsum_le1, hv_empty, hv_sing]
        simp only [emptyIdx, singIdx, symmDiff_self, ← Finset.bot_eq_empty,
          bot_symmDiff, symmDiff_bot]
        have hcross :
            (∑ i : Fin n, R * ((if b then (1 : ℝ) else -1) * hadamardRow n k i) *
              spinMoment y (symmDiff {i} {m})) +
            (∑ i : Fin n, (if b then (1 : ℝ) else -1) * hadamardRow n k i * R *
              spinMoment y (symmDiff {i} {m})) =
            (if b then (1 : ℝ) else -1) *
              (2 * R * ∑ i : Fin n, hadamardRow n k i * spinMoment y (symmDiff {i} {m})) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hdiag :
            (∑ i : Fin n, ∑ j : Fin n,
              (if b then (1 : ℝ) else -1) * hadamardRow n k i *
                ((if b then (1 : ℝ) else -1) * hadamardRow n k j) *
                spinMoment y (symmDiff (symmDiff {i} {j}) {m})) =
            ∑ i : Fin n, ∑ j : Fin n,
              hadamardRow n k i * hadamardRow n k j *
                spinMoment y (symmDiff (symmDiff {i} {j}) {m}) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          cases b <;> simp <;> ring
        rw [Finset.sum_add_distrib, hdiag]
        have hR2 : R * R * spinMoment y {m} = R ^ 2 * spinMoment y {m} := by ring
        rw [hR2]
        linarith
      simp_rw [hb]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      have hpull :
          4 * R * ∑ i : Fin n, hadamardRow n k m * hadamardRow n k i * spinMoment y (symmDiff {i} {m}) =
          2 * (hadamardRow n k m * (2 * R * ∑ i : Fin n, hadamardRow n k i * spinMoment y (symmDiff {i} {m}))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull]
      ring
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext m; rw [← Finset.mul_sum, Finset.sum_comm]
    have hterm : ∀ m i : Fin n,
        (∑ k : Fin N, hadamardRow n k m * hadamardRow n k i * spinMoment y (symmDiff {i} {m})) =
        if m = i then (N : ℝ) * y ∅ else 0 := by
      intro m i
      rw [← Finset.sum_mul, horth m i]
      by_cases hmi : m = i
      · subst hmi; simp only [↓reduceIte, symmDiff_self, hspin_bot]; rfl
      · simp [hmi]
    simp_rw [hterm]
    have hsum : (∑ m : Fin n, 4 * R * ∑ i : Fin n, if m = i then (N : ℝ) * y ∅ else 0) =
        4 * R * (N : ℝ) * (n : ℝ) * y ∅ := by
      simp [Finset.sum_const]; ring
    exact hsum
  rw [ht1, ht2]
  ring

/-- C16 (`thm_kraw_barrier_c`): Level-1 attainment on `≤ 4n - 4` facets (`± 2` integer
coefficients) via Sylvester--Hadamard `P_H(n)` and `Q_H(n)` for every `n ≥ 2`, including
`cStar n 1 = ⌈√n⌉ - 1` and `W₀(cStar n 1) ⊆ P_H(n)`. -/
theorem thm_kraw_barrier_c_proved (n : ℕ) (hn : 2 ≤ n) :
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
  set P := pHadamard n
  set Q := qHadamard n
  set N := sylvesterSize n
  set R_nat : ℕ := Nat.ceil (Real.sqrt (n : ℝ)) - 1
  set R : ℝ := (R_nat : ℝ)
  have hhad := lem_sylvester_hadamard_proved n hn
  have hbar := thm_kraw_barrier_a_proved n 1 hn (le_refl 1) (by omega)
  have hkap2 : kappa n 2 = Real.sqrt (n : ℝ) := (lem_kraw_compress_a_small_r_proved n).1 hn
  have hcstar1 : cStar n 1 = R_nat := by
    have h1 := hbar.2.2.2.1
    rw [show (1 : ℕ) + 1 = 2 from rfl, hkap2] at h1
    exact h1
  have hR_ge1 : 1 ≤ R_nat := by
    have h1 := hbar.2.2.1
    simp only [cOpt] at h1
    rw [show (1 : ℕ) + 1 = 2 from rfl, hkap2] at h1
    exact h1
  have hR_le_n1 : R_nat ≤ n - 1 := hcstar1 ▸ hbar.2.2.2.2.2.1
  have hR_lt_sqrt : R < Real.sqrt (n : ℝ) := by
    have hceil_pos : 1 ≤ Nat.ceil (Real.sqrt (n : ℝ)) := by omega
    have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))
    have hcast : R = (Nat.ceil (Real.sqrt (n : ℝ)) : ℝ) - 1 := by
      simp only [R, R_nat]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith
  have hR_sq_lt : R ^ 2 < (n : ℝ) := by
    have hRnn : 0 ≤ R := Nat.cast_nonneg _
    have h1 := sq_lt_sq' (by linarith) hR_lt_sqrt
    rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at h1
  have hQ_count : Q.nonBoxFacetCount < 5 * n := by
    simp only [Q, qHadamard, Relaxation01.coneLift, Relaxation01.nonBoxFacetCount,
      List.length_append, List.length_map, List.length_finRange]
    have hP_le : P.nonBoxFacetCount ≤ 4 * n - 4 := hhad.2.2.2.1
    simp only [P, Relaxation01.nonBoxFacetCount] at hP_le
    omega
  have hcoeffs : ∀ g ∈ P.ineqs, ∀ i : Fin n, g.a i = 2 ∨ g.a i = -2 := by
    intro g hg i
    simp only [P, pHadamard, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ⟨k, rfl | rfl⟩
    · simp only [spinHalfspace]
      rcases sylvesterEntry_sign k.val i.val with h | h <;> simp [hadamardRow, h]
    · simp only [spinHalfspace]
      rcases sylvesterEntry_sign k.val i.val with h | h <;> simp [hadamardRow, h]
  have hW0_P : W0 n (cStar n 1) ⊆ P.polytope := by
    rw [hcstar1]
    refine W0_subset_of_spinHalfspaces P rfl ?_
    intro g hg
    simp only [P, pHadamard, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ⟨k, rfl | rfl⟩
    · exact ⟨hadamardRow n k, fun i => sylvesterEntry_sign k.val i.val, rfl⟩
    · refine ⟨fun i => -hadamardRow n k i, fun i => ?_, rfl⟩
      simp only [hadamardRow]
      rcases sylvesterEntry_sign k.val i.val with h | h <;> simp [h]
  -- Helper: signed Hadamard halfspace membership in P.ineqs
  have hmem_P : ∀ (k : Fin N) (b : Bool),
      spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R ∈ P.ineqs := by
    intro k b
    simp only [P, pHadamard, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨k, ?_⟩
    cases b
    · right; congr 1; funext i; simp
    · left; congr 1; funext i; simp
  -- Level-1 Lasserre refutation on P_H(n)
  have hP_las1 : lasSet P 1 = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨y, hy0, _, _, hloc, _⟩
    let vSign : Fin N → Bool → SubsetsLe n 1 → ℝ := fun k b A =>
      if A.val = ∅ then R
      else ∑ i : Fin n, if A.val = {i} then (if b then (1 : ℝ) else -1) * hadamardRow n k i else 0
    let uSign : Fin N → Bool → SubsetsLe n 1 → ℝ := fun k b I =>
      ∑ A : SubsetsLe n 1, spinCoeff A.val I.val * vSign k b A
    have hnonneg : 0 ≤ ∑ k : Fin N, ∑ b : Bool, ∑ I : SubsetsLe n 1, ∑ J : SubsetsLe n 1,
        uSign k b I *
          localizingMatrix 1 (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R) y I J *
          uSign k b J := by
      refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun b _ => ?_
      have hpsd := hloc _ (List.mem_append_right _ (hmem_P k b))
      exact (posSemidef_iff_sum _).mp hpsd |>.2 (uSign k b)
    have hid := hadamard_sos_identity n hn y
    dsimp only at hid
    rw [hid, hy0, mul_one] at hnonneg
    have hR_pos : 0 < R := Nat.cast_pos.mpr hR_ge1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by have := hhad.1; omega)
    have hneg : 2 * R * (N : ℝ) * (R ^ 2 - (n : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  have hP_int : P.intHull = ∅ := by
    have hsub := intHull_subset_lasSet P 1
    rw [hP_las1] at hsub
    exact Set.subset_empty_iff.mp hsub
  have hQ_int : Q.intHull = {(0 : Fin (n + 1) → ℝ)} :=
    thm_cone_lift_int_hull_proved P hP_int
  -- Level-1 Lasserre refutation on Q_H(n)
  have hQ_las1 : lasSet Q 1 = Q.intHull := by
    refine Set.Subset.antisymm ?_ (intHull_subset_lasSet Q 1)
    rw [hQ_int]
    intro x hx
    rcases hx with ⟨y, hy0, hy1, hmom, hloc, heqs⟩
    let y0 : Finset (Fin n) → ℝ := fun S => y (insert 0 (S.map (Fin.succEmb n)))
    have hy0_empty : y0 ∅ = x 0 := by simp [y0, hy1 0]
    let liftIdx : SubsetsLe n 1 → SubsetsLe (n + 1) 1 := fun I =>
      if h : I.val.card < 1 then
        ⟨insert 0 (I.val.map (Fin.succEmb n)), by
          have h0 : (0 : Fin (n + 1)) ∉ I.val.map (Fin.succEmb n) := by simp
          rw [Finset.card_insert_of_notMem h0, Finset.card_map]; omega⟩
      else
        ⟨I.val.map (Fin.succEmb n), by rw [Finset.card_map]; exact I.property⟩
    let vSign : Fin N → Bool → SubsetsLe n 1 → ℝ := fun k b A =>
      if A.val = ∅ then R
      else ∑ i : Fin n, if A.val = {i} then (if b then (1 : ℝ) else -1) * hadamardRow n k i else 0
    let uSign : Fin N → Bool → SubsetsLe n 1 → ℝ := fun k b I =>
      ∑ A : SubsetsLe n 1, spinCoeff A.val I.val * vSign k b A
    have hnonneg : 0 ≤ ∑ k : Fin N, ∑ b : Bool, ∑ I : SubsetsLe n 1, ∑ J : SubsetsLe n 1,
        uSign k b I *
          localizingMatrix 1
            (AffineIneq.coneHomog (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R))
            y (liftIdx I) (liftIdx J) *
          uSign k b J := by
      refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun b _ => ?_
      have hmem : AffineIneq.coneHomog
          (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R) ∈ Q.allIneqs :=
        List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (hmem_P k b)))
      have hpsd := hloc _ hmem
      let U : SubsetsLe (n + 1) 1 → ℝ := fun S =>
        ∑ I : SubsetsLe n 1, if liftIdx I = S then uSign k b I else 0
      have hq := (posSemidef_iff_sum _).mp hpsd |>.2 U
      have hpull :
          (∑ S : SubsetsLe (n + 1) 1, ∑ T : SubsetsLe (n + 1) 1,
            U S * localizingMatrix 1
              (AffineIneq.coneHomog (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R))
              y S T * U T) =
          ∑ I : SubsetsLe n 1, ∑ J : SubsetsLe n 1,
            uSign k b I * localizingMatrix 1
              (AffineIneq.coneHomog (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R))
              y (liftIdx I) (liftIdx J) * uSign k b J := by
        simp only [U]
        conv_lhs =>
          arg 2; ext S; arg 2; ext T
          rw [Finset.sum_mul, Finset.sum_mul]
          arg 2; ext I; rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext T; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext S; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.sum_eq_single (liftIdx I)]
        · rw [Finset.sum_eq_single (liftIdx J)]
          · simp
          · intro T _ hT; simp [Ne.symm hT]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro S _ hS; refine Finset.sum_eq_zero fun T _ => by simp [Ne.symm hS]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    -- Replace coneHomog localizingMatrix with y0 localizingMatrix using b ∈ {true, false} odd cancellation at |I| = |J| = 1
    have heq_y0 :
        (∑ k : Fin N, ∑ b : Bool, ∑ I : SubsetsLe n 1, ∑ J : SubsetsLe n 1,
          uSign k b I *
            localizingMatrix 1
              (AffineIneq.coneHomog (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R))
              y (liftIdx I) (liftIdx J) *
            uSign k b J) =
        ∑ k : Fin N, ∑ b : Bool, ∑ I : SubsetsLe n 1, ∑ J : SubsetsLe n 1,
          uSign k b I *
            localizingMatrix 1
              (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R)
              y0 I J *
            uSign k b J := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcone_entry : ∀ (b : Bool) (I J : SubsetsLe n 1),
          localizingMatrix 1
            (AffineIneq.coneHomog (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R))
            y (liftIdx I) (liftIdx J) -
          localizingMatrix 1
            (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R)
            y0 I J =
          -∑ m : Fin n, (2 * ((if b then (1 : ℝ) else -1) * hadamardRow n k m)) *
            (y ((liftIdx I).val ∪ (liftIdx J).val ∪ {m.succ}) - y0 (I.val ∪ J.val ∪ {m})) := by
        intro b I J
        simp only [localizingMatrix, AffineIneq.coneHomog, spinHalfspace, zero_mul, zero_sub]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have h0_union : (liftIdx I).val ∪ (liftIdx J).val ∪ {0} =
            insert 0 ((I.val ∪ J.val).map (Fin.succEmb n)) := by
          rw [Finset.map_union]
          simp only [liftIdx]
          split_ifs <;>
            simp only [Finset.insert_union, Finset.union_insert, Finset.union_singleton, Finset.insert_idem]
        rw [h0_union]
        simp only [y0]
        have hsub_sum :
            (∑ m : Fin n, 2 * ((if b then (1 : ℝ) else -1) * hadamardRow n k m) *
              y ((liftIdx I).val ∪ (liftIdx J).val ∪ {m.succ})) -
            (∑ m : Fin n, 2 * ((if b then (1 : ℝ) else -1) * hadamardRow n k m) *
              y (insert 0 ((I.val ∪ J.val ∪ {m}).map (Fin.succEmb n)))) =
            ∑ m : Fin n, 2 * ((if b then (1 : ℝ) else -1) * hadamardRow n k m) *
              (y ((liftIdx I).val ∪ (liftIdx J).val ∪ {m.succ}) -
                y (insert 0 ((I.val ∪ J.val ∪ {m}).map (Fin.succEmb n)))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
        linarith
      suffices hdiff :
          (∑ b : Bool, ∑ I : SubsetsLe n 1, ∑ J : SubsetsLe n 1,
            ∑ m : Fin n, uSign k b I *
              ((2 * ((if b then (1 : ℝ) else -1) * hadamardRow n k m)) *
                (y ((liftIdx I).val ∪ (liftIdx J).val ∪ {m.succ}) - y0 (I.val ∪ J.val ∪ {m}))) *
              uSign k b J) = 0 by
        have hsub :
            (∑ b : Bool, ∑ I : SubsetsLe n 1, ∑ J : SubsetsLe n 1,
              uSign k b I * localizingMatrix 1
                (AffineIneq.coneHomog (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R))
                y (liftIdx I) (liftIdx J) * uSign k b J) -
            (∑ b : Bool, ∑ I : SubsetsLe n 1, ∑ J : SubsetsLe n 1,
              uSign k b I * localizingMatrix 1
                (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R)
                y0 I J * uSign k b J) =
            -(∑ b : Bool, ∑ I : SubsetsLe n 1, ∑ J : SubsetsLe n 1,
              ∑ m : Fin n, uSign k b I *
                ((2 * ((if b then (1 : ℝ) else -1) * hadamardRow n k m)) *
                  (y ((liftIdx I).val ∪ (liftIdx J).val ∪ {m.succ}) - y0 (I.val ∪ J.val ∪ {m}))) *
                uSign k b J) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [← Finset.sum_neg_distrib]
          generalize uSign k b I = xI
          generalize uSign k b J = xJ
          have he := hcone_entry b I J
          have h1 :
              xI * localizingMatrix 1
                (AffineIneq.coneHomog (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R))
                y (liftIdx I) (liftIdx J) * xJ -
              xI * localizingMatrix 1
                (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R)
                y0 I J * xJ =
              -(xI * (∑ m : Fin n, (2 * ((if b then (1 : ℝ) else -1) * hadamardRow n k m)) *
                (y ((liftIdx I).val ∪ (liftIdx J).val ∪ {m.succ}) - y0 (I.val ∪ J.val ∪ {m}))) * xJ) := by
            have : xI * (localizingMatrix 1
                (AffineIneq.coneHomog (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R))
                y (liftIdx I) (liftIdx J) -
              localizingMatrix 1
                (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R)
                y0 I J) * xJ =
              xI * localizingMatrix 1
                (AffineIneq.coneHomog (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R))
                y (liftIdx I) (liftIdx J) * xJ -
              xI * localizingMatrix 1
                (spinHalfspace (fun i => (if b then (1 : ℝ) else -1) * hadamardRow n k i) R)
                y0 I J * xJ := by ring
            rw [← this, he]; ring
          rw [h1, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        linarith
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext I; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext I; arg 2; ext J; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun m _ => ?_
      by_cases hlt : I.val.card < 1 ∨ J.val.card < 1
      · have hset : (liftIdx I).val ∪ (liftIdx J).val ∪ {m.succ} =
            insert 0 ((I.val ∪ J.val ∪ {m}).map (Fin.succEmb n)) := by
          rw [Finset.map_union, Finset.map_union, Finset.map_singleton]
          change (liftIdx I).val ∪ (liftIdx J).val ∪ {m.succ} =
            insert 0 (I.val.map (Fin.succEmb n) ∪ J.val.map (Fin.succEmb n) ∪ {m.succ})
          rcases hlt with hI | hJ
          · simp only [liftIdx, dif_pos hI]
            split_ifs <;> simp only [Finset.insert_union, Finset.union_insert, Finset.insert_idem]
          · simp only [liftIdx, dif_pos hJ]
            split_ifs <;> simp only [Finset.insert_union, Finset.union_insert, Finset.insert_idem]
        simp [y0, hset]
      · push Not at hlt
        have hI1 : I.val.card = 1 := le_antisymm I.property hlt.1
        have hJ1 : J.val.card = 1 := le_antisymm J.property hlt.2
        -- When |I| = 1, uSign k b I = 2 * vSign k b I is odd in b!
        have hu_odd : ∀ (S : SubsetsLe n 1), S.val.card = 1 →
            uSign k false S = -uSign k true S := by
          intro S hS1
          rcases Finset.card_eq_one.mp hS1 with ⟨s₀, hs₀⟩
          have hu_eq : ∀ b : Bool, uSign k b S = 2 * ((if b then (1 : ℝ) else -1) * hadamardRow n k s₀) := by
            intro b
            simp only [uSign]
            rw [Finset.sum_eq_single S]
            · simp only [spinCoeff, Finset.Subset.refl, ↓reduceIte, hS1, tsub_self, pow_zero,
                one_mul, pow_one, vSign, hs₀, Finset.singleton_ne_empty]
              rw [Finset.sum_eq_single s₀]
              · simp
              · intro j _ hjs
                have : ({s₀} : Finset (Fin n)) ≠ {j} := fun h => hjs (Finset.singleton_injective h).symm
                simp [this]
              · intro h; exact absurd (Finset.mem_univ s₀) h
            · intro A _ hAS
              have hnot : ¬ S.val ⊆ A.val := by
                intro hsub
                apply hAS
                apply Subtype.ext
                exact (Finset.eq_of_subset_of_card_le hsub (by have := A.property; omega)).symm
              simp [spinCoeff, hnot]
            · intro h; exact absurd (Finset.mem_univ S) h
          rw [hu_eq false, hu_eq true]
          simp
        rw [Fintype.sum_bool, hu_odd I hI1, hu_odd J hJ1]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
    rw [heq_y0] at hnonneg
    have hid := hadamard_sos_identity n hn y0
    dsimp only at hid
    rw [hid, hy0_empty] at hnonneg
    have hx_poly : x ∈ Q.polytope := by
      have h0 := lasSet_antitone Q (Nat.zero_le 1) ⟨y, hy0, hy1, hmom, hloc, heqs⟩
      exact (thm_las_zero_proved Q).1 ▸ h0
    have hx0_nn : 0 ≤ x 0 := (hx_poly.1 0).1
    have hR_pos : 0 < R := Nat.cast_pos.mpr hR_ge1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by have := hhad.1; omega)
    have hneg : 2 * R * (N : ℝ) * (R ^ 2 - (n : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have hx0_eq : x 0 = 0 := by nlinarith
    rw [Set.mem_singleton_iff]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hx0_eq]
    · have hlo : 0 ≤ x j.succ := (hx_poly.1 j.succ).1
      have hdom : 0 ≤ (AffineIneq.coneDom j).eval x :=
        hx_poly.2.1 _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange j)))
      rw [eval_coneDom, hx0_eq] at hdom
      simp only [Pi.zero_apply]
      linarith
  -- Las-rank = 1 for both P and Q (since 1/2 ∈ P and (1, 1/2) ∈ Q)
  have hP_las_rank : lasRank P = 1 := by
    apply le_antisymm
    · exact hierarchyRank_le_of_eq (lasSet P) P.intHull (t := 1) (by rw [hP_las1, hP_int])
    · apply le_hierarchyRank_of_antitone_ne (lasSet P) P.intHull (lasSet_antitone P) (intHull_subset_lasSet P) (k := 0)
      intro h0
      rw [(thm_las_zero_proved P).1, hP_int] at h0
      have hhalf : halfVec n ∈ P.polytope := hW0_P halfVec_mem_W0
      rw [h0] at hhalf
      exact hhalf
  have hQ_las_rank : lasRank Q = 1 := by
    apply le_antisymm
    · exact hierarchyRank_le_of_eq (lasSet Q) Q.intHull (t := 1) hQ_las1
    · apply le_hierarchyRank_of_antitone_ne (lasSet Q) Q.intHull (lasSet_antitone Q) (intHull_subset_lasSet Q) (k := 0)
      intro h0
      rw [(thm_las_zero_proved Q).1, hQ_int] at h0
      have hpt : Fin.cons (1 : ℝ) (halfVec n) ∈ Q.polytope :=
        cons_one_mem_coneLift_polytope P (hW0_P halfVec_mem_W0)
      rw [h0, Set.mem_singleton_iff] at hpt
      have h00 := congrFun hpt 0
      simp at h00
  -- Six-hierarchy lower bounds from Lemma 2.1(b) (C10)
  have hprot := lem_kraw_compress_b_proved P hn (hcstar1 ▸ hR_ge1) (hcstar1 ▸ hR_le_n1) hP_int hW0_P
  have hceil_eq : cStar n 1 + 1 = Nat.ceil (Real.sqrt (n : ℝ)) := by
    rw [hcstar1]; omega
  rw [hceil_eq] at hprot
  exact ⟨hhad.2.2.2.1, hQ_count, hcoeffs, hcstar1, hW0_P, hP_int, hQ_int,
    hP_las_rank, hQ_las_rank,
    hprot.1, hprot.2.1, hprot.2.2.1, hprot.2.2.2.1, hprot.2.2.2.2.1, hprot.2.2.2.2.2.1,
    hprot.2.2.2.2.2.2.1, hprot.2.2.2.2.2.2.2.1, hprot.2.2.2.2.2.2.2.2.1,
    hprot.2.2.2.2.2.2.2.2.2.1, hprot.2.2.2.2.2.2.2.2.2.2.1, hprot.2.2.2.2.2.2.2.2.2.2.2⟩

end Hierarchies.Proofs
