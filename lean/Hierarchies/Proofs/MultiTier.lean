-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Hierarchies.Proofs.ProductRank

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Multi-Tier Separations Across Five Rank Tiers (Section 3.2, Theorem 3.2)

Proves:
- `C22` (`step_lsplus_face_projection`): `N_+^{(t)}(P) ∩ {x_k = 1} ⊆ N_+^{(t)}(P ∩ {x_k = 1})`.
- `C23` (`thm_multi_tier_a`): Exact three-tier separation on `P_{n, q}` (`q ≥ 2`, `n ≥ 2q - 1`).
- `C24` (`thm_multi_tier_b`): Two-inequality cardinality-disjunction switch `Q^{card}_{n, 1}` (`n ≥ 2`).
- `C25` (`thm_multi_tier_c_of_qHadamard`): Simultaneous strict three-regime separation on
  `K_n = Q_H(⌈√n⌉) × FRAC(K_n)` (`n ≥ 16`), parameterized by the `Q_H` bounds of Theorem 2.2(c).
-/

open scoped BigOperators Matrix
open Hierarchies.Proofs.TrackBCommon Hierarchies.Proofs.ProductRank

noncomputable section

namespace Hierarchies.Proofs.MultiTier

/-! ### Part 1: Face-projection property for `N_+` (`C22`) -/

private lemma lsPlusClosure_face_projection_one {n : ℕ} (P : Set (Fin n → ℝ)) (k : Fin n) :
    lsPlusClosure P ∩ {x | x k = 1} ⊆ lsPlusClosure (P ∩ {x | x k = 1}) := by
  rintro x ⟨⟨hxP, Y, hY, hYpsd⟩, hxk⟩
  have hxk' : x k = 1 := hxk
  obtain ⟨hcube, hsymm, hY00, hdiag, hcol1, hcol0⟩ := hY
  -- Evaluate quadratic form on v = e_0 - e_k: vᵀ Y v = 1 - 2 x_k + x_k = 0
  let v : Option (Fin n) → ℝ := fun a =>
    if a = none then 1 else if a = some k then -1 else 0
  have hYv : ∀ a, Y.mulVec v a = Y a none - Y a (some k) := by
    intro a
    simp only [Matrix.mulVec, dotProduct, v, Fintype.sum_option, ite_true, mul_one]
    have hnone : ∀ i : Fin n, (some i : Option (Fin n)) ≠ none := fun _ => Option.some_ne_none _
    simp only [hnone, ite_false, Option.some.injEq, mul_ite, mul_neg_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hquad0 : v ⬝ᵥ Y.mulVec v = 0 := by
    simp only [dotProduct, v, Fintype.sum_option, hYv, ite_true, one_mul]
    have hnone : ∀ i : Fin n, (some i : Option (Fin n)) ≠ none := fun _ => Option.some_ne_none _
    simp only [hnone, ite_false, Option.some.injEq, ite_mul, neg_one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hY00, (hdiag k).1, (hdiag k).2,
      (hsymm.apply (some k) none).symm, hxk']
    ring
  have hzero := psd_mulVec_eq_zero_of_quad_eq_zero hYpsd hquad0
  have hcol_k : ∀ i : Fin n, Y (some k) (some i) = x i := by
    intro i
    have h0 := congr_fun hzero (some i)
    rw [hYv] at h0
    simp only [Pi.zero_apply] at h0
    have h1 : Y (some i) none = x i := by
      rw [hsymm.apply none (some i)]; exact (hdiag i).1
    have h2 : Y (some k) (some i) = Y (some i) (some k) := hsymm.apply (some i) (some k)
    linarith
  refine ⟨⟨hxP, hxk'⟩, Y, ⟨hcube, hsymm, hY00, hdiag, ?_, ?_⟩, hYpsd⟩
  · intro i
    obtain ⟨y, hyP, hy⟩ := hcol1 i
    by_cases hxi : x i = 0
    · refine ⟨x, ⟨hxP, hxk'⟩, fun j => by rw [hy j, hxi]; ring⟩
    · have hyk : y k = 1 := by
        have h := hy k
        rw [hcol_k i] at h
        have hmul : x i * (y k - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h1
        · exact absurd h0 hxi
        · linarith
      exact ⟨y, ⟨hyP, hyk⟩, hy⟩
  · intro i
    obtain ⟨z, hzP, hz⟩ := hcol0 i
    by_cases hxi : x i = 1
    · refine ⟨x, ⟨hxP, hxk'⟩, fun j => by rw [hz j, hxi]; ring⟩
    · have hzk : z k = 1 := by
        have h := hz k
        have hk0 : Y (some k) none = 1 := by
          rw [← hsymm.apply (some k) none, (hdiag k).1, hxk']
        rw [hk0, hcol_k i] at h
        have hne : 1 - x i ≠ 0 := sub_ne_zero.mpr (Ne.symm hxi)
        have hmul : (1 - x i) * (z k - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h1
        · exact absurd h0 hne
        · linarith
      exact ⟨z, ⟨hzP, hzk⟩, hz⟩

/-- Complete proof of Claim `C22` (`step_lsplus_face_projection`). -/
theorem step_lsplus_face_projection {n : ℕ} (P : Set (Fin n → ℝ)) (k : Fin n) (t : ℕ) :
    iterClosure lsPlusClosure t P ∩ {x | x k = 1} ⊆
      iterClosure lsPlusClosure t (P ∩ {x | x k = 1}) := by
  induction t with
  | zero => exact subset_rfl
  | succ t ih =>
    exact (lsPlusClosure_face_projection_one (iterClosure lsPlusClosure t P) k).trans
      (lsPlusClosure_mono ih)

/-! ### Part 2: General dimension upper bound (`bccRank, lsPlusRank, splitRank ≤ n`) -/

/-- `splitClosure A ⊆ bccClosure A` whenever `A ⊆ unitCube n`. -/
lemma splitClosure_subset_bccClosure {n : ℕ} {A : Set (Fin n → ℝ)} (hA : A ⊆ unitCube n) :
    splitClosure A ⊆ bccClosure A := by
  intro x ⟨hxA, hxSC⟩
  refine ⟨hxA, ?_⟩
  simp only [Set.mem_iInter] at hxSC ⊢
  intro i
  let π : Fin n → ℤ := fun j => if j = i then 1 else 0
  have hπ : π ≠ 0 := fun h0 => by
    have := congr_fun h0 i; simp [π] at this
  have hmem := hxSC π hπ 0
  refine convexHull_mono ?_ hmem
  intro y ⟨hyA, hyd⟩
  have hdot : ∑ j : Fin n, (π j : ℝ) * y j = y i := by
    simp [π]
  simp only [splitDisj, Set.mem_ofPred_eq, hdot, Int.cast_zero, zero_add] at hyd
  have hy01 := hA hyA i
  rcases hyd with h0 | h1
  · exact Or.inl ⟨hyA, le_antisymm h0 hy01.1⟩
  · exact Or.inr ⟨hyA, le_antisymm hy01.2 h1⟩

/-- After `k` rounds of `BCC`, every point lies in the convex hull of points of `P` whose
first `k` coordinates are binary. -/
private lemma iterClosure_bcc_subset_partial_int {n : ℕ} (P : Relaxation01 n) :
    ∀ k ≤ n, iterClosure bccClosure k P.polytope ⊆
      convexHull ℝ {y ∈ P.polytope | ∀ i : Fin n, i.val < k → y i = 0 ∨ y i = 1} := by
  intro k hk
  induction k with
  | zero =>
    intro x hx
    exact subset_convexHull ℝ _ ⟨hx, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro x hx
    let ik : Fin n := ⟨k, hk⟩
    have hx_bcc : x ∈ convexHull ℝ
        ((iterClosure bccClosure k P.polytope ∩ {y | y ik = 0}) ∪
         (iterClosure bccClosure k P.polytope ∩ {y | y ik = 1})) :=
      Set.mem_iInter.mp hx.2 ik
    have hih := ih (Nat.le_of_succ_le hk)
    set S_k := {y ∈ P.polytope | ∀ i : Fin n, i.val < k → y i = 0 ∨ y i = 1}
    set S_k1 := {y ∈ P.polytope | ∀ i : Fin n, i.val < k + 1 → y i = 0 ∨ y i = 1}
    -- Key: convexHull S_k ∩ {y | y ik = b} ⊆ convexHull (S_k ∩ {y | y ik = b}) because 0 ≤ y ik ≤ 1 on S_k!
    have hface : ∀ (b : ℝ), (b = 0 ∨ b = 1) →
        convexHull ℝ S_k ∩ {y | y ik = b} ⊆ convexHull ℝ S_k1 := by
      intro b hb y ⟨hyC, hyb⟩
      have hyb' : y ik = b := hyb
      rw [convexHull_eq] at hyC ⊢
      obtain ⟨ι, s, w, z, hw0, hw1, hz, hcm⟩ := hyC
      have hzk_eq : ∀ j ∈ s, 0 < w j → z j ik = b := by
        intro j hj hwj
        have hcm_k := congr_fun hcm ik
        simp only [Finset.centerMass, hw1, inv_one, one_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, one_mul] at hcm_k
        have hzb : ∀ l ∈ s, 0 ≤ z l ik ∧ z l ik ≤ 1 := fun l hl => (hz l hl).1.1 ik
        rcases hb with rfl | rfl
        · have h0 : ∑ l ∈ s, w l * z l ik = 0 := by linarith
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun l hl => mul_nonneg (hw0 l hl) (hzb l hl).1).mp h0
          have hj0 := hall j hj
          rcases mul_eq_zero.mp hj0 with hw0' | hz0
          · linarith
          · exact hz0
        · have h0 : ∑ l ∈ s, w l * (1 - z l ik) = 0 := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw1]; linarith
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun l hl =>
            mul_nonneg (hw0 l hl) (by linarith [(hzb l hl).2])).mp h0
          have hj0 := hall j hj
          rcases mul_eq_zero.mp hj0 with hw0' | hz0
          · linarith
          · linarith
      let sPos := s.filter fun j => 0 < w j
      have hw1_pos : ∑ j ∈ sPos, w j = 1 := by
        rw [← hw1]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
        simp only [sPos, Finset.mem_filter, hj, true_and, not_lt] at hnot
        exact le_antisymm hnot (hw0 j hj)
      refine ⟨ι, sPos, w, z, fun j hj => hw0 j (Finset.mem_filter.mp hj).1, hw1_pos, ?_, ?_⟩
      · intro j hj
        obtain ⟨hjs, hwj⟩ := Finset.mem_filter.mp hj
        refine ⟨(hz j hjs).1, fun i hi => ?_⟩
        by_cases hik : i.val < k
        · exact (hz j hjs).2 i hik
        · have hi_eq : i = ik := Fin.ext (by simp only [ik]; omega)
          rw [hi_eq, hzk_eq j hjs hwj]; exact hb
      · rw [← hcm]
        ext i
        simp only [Finset.centerMass, hw1, hw1_pos, inv_one, one_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, one_mul]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
        simp only [sPos, Finset.mem_filter, hj, true_and, not_lt] at hnot
        rw [le_antisymm hnot (hw0 j hj), zero_mul]
    refine convexHull_min ?_ (convex_convexHull ℝ S_k1) hx_bcc
    rintro y (⟨hyk, hy0⟩ | ⟨hyk, hy1⟩)
    · exact hface 0 (Or.inl rfl) ⟨hih hyk, hy0⟩
    · exact hface 1 (Or.inr rfl) ⟨hih hyk, hy1⟩

lemma bccRank_le_dim {n : ℕ} (P : Relaxation01 n) : bccRank P ≤ (n : ℕ∞) := by
  apply hierarchyRank_le_of_eq
  apply Set.Subset.antisymm _ (intHull_subset_bccClosure P n)
  have h := iterClosure_bcc_subset_partial_int P n le_rfl
  refine h.trans (convexHull_mono fun y ⟨hyP, hybin⟩ => ⟨hyP, fun i => hybin i i.isLt⟩)

lemma lsPlusRank_le_dim {n : ℕ} (P : Relaxation01 n) : lsPlusRank P ≤ (n : ℕ∞) :=
  (lsPlusRank_le_lsRank P).trans ((lsRank_le_bccRank P).trans (bccRank_le_dim P))

lemma splitRank_le_dim {n : ℕ} (P : Relaxation01 n) : splitRank P ≤ (n : ℕ∞) := by
  have hsub : ∀ t, iterClosure splitClosure t P.polytope ⊆ iterClosure bccClosure t P.polytope := by
    intro t
    induction t with
    | zero => exact subset_rfl
    | succ t ih =>
      have hcube : iterClosure splitClosure t P.polytope ⊆ unitCube n := fun x hx =>
        (iterClosure_antitone (fun _ => Set.inter_subset_left) P.polytope (Nat.zero_le t) hx).1
      exact (splitClosure_subset_bccClosure hcube).trans (bccClosure_mono ih)
  exact (hierarchyRank_le_hierarchyRank_of_subset hsub (intHull_subset_splitClosure P)).trans
    (bccRank_le_dim P)

/-! ### Part 3: Three-tier separation on `P_{n, q}` (`C23`, `thm_multi_tier_a`) -/

lemma pUnifIndep_intHull_eq (n q : ℕ) (hq : 2 ≤ q) (hn : q ≤ n) :
    (pUnifIndep n q).intHull =
      {x : Fin n → ℝ | x ∈ unitCube n ∧ ∑ i, x i ≤ ((q - 1 : ℕ) : ℝ)} := by
  classical
  unfold Relaxation01.intHull Relaxation01.intPoints
  rw [← convexHull_binary_card_le n (q - 1)]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Relaxation01.polytope, pUnifIndep,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  constructor
  · intro ⟨⟨_, hineq⟩, hbin⟩
    refine ⟨hbin, ?_⟩
    set S : Finset (Fin n) := Finset.univ.filter fun i => x i = 1
    have hsum : ∑ i : Fin n, x i = (S.card : ℝ) := by
      calc ∑ i : Fin n, x i
          = ∑ i : Fin n, if x i = 1 then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun i _ => by rcases hbin i with h | h <;> simp [h]
        _ = (S.card : ℝ) := by simp [S, Finset.sum_boole]
    rw [hsum]
    suffices hle : S.card ≤ q - 1 by exact_mod_cast hle
    by_contra hgt
    push Not at hgt
    have hqS : q ≤ S.card := by omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hqS
    have hg := hineq { d := ((q - 1 : ℕ) : ℝ), a := fun i => if i ∈ T then 1 else 0 } (by
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨T, hTcard, rfl⟩)
    simp only [AffineIneq.eval] at hg
    have hsumT : ∑ i : Fin n, (if i ∈ T then (1 : ℝ) else 0) * x i = (q : ℝ) := by
      calc ∑ i : Fin n, (if i ∈ T then (1 : ℝ) else 0) * x i
          = ∑ i ∈ T, x i := by
            have h1 : ∀ i : Fin n, (if i ∈ T then (1 : ℝ) else 0) * x i = if i ∈ T then x i else 0 :=
              fun i => by split_ifs <;> ring
            simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ _i ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp (hTS hi)).2
        _ = (q : ℝ) := by simp [hTcard]
    rw [hsumT, Nat.cast_sub (by omega : 1 ≤ q)] at hg
    push_cast at hg
    linarith
  · intro ⟨hbin, hsum⟩
    refine ⟨⟨fun i => by rcases hbin i with h | h <;> simp [h], fun g hg => ?_⟩, hbin⟩
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hg
    obtain ⟨T, _, rfl⟩ := hg
    simp only [AffineIneq.eval]
    have hle : ∑ i : Fin n, (if i ∈ T then (1 : ℝ) else 0) * x i ≤ ∑ i : Fin n, x i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases hbin i with h | h <;> split_ifs <;> simp [h]
    linarith

/-- Dropping coordinate `k` maps `N_+^{(t)}(A)` into `N_+^{(t)}(drop k '' A)`. -/
private lemma lsPlus_drop_coord {m : ℕ} (k : Fin (m + 1)) (A : Set (Fin (m + 1) → ℝ)) :
    ∀ t : ℕ, (fun y : Fin (m + 1) → ℝ => fun j : Fin m => y (k.succAbove j)) ''
        iterClosure lsPlusClosure t A ⊆
      iterClosure lsPlusClosure t
        ((fun y : Fin (m + 1) → ℝ => fun j : Fin m => y (k.succAbove j)) '' A) := by
  let drop : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun y j => y (k.succAbove j)
  intro t
  induction t with
  | zero => exact subset_rfl
  | succ t ih =>
    rintro _ ⟨x, ⟨hx_t, Y, hY, hYpsd⟩, rfl⟩
    let emb : Option (Fin m) → Option (Fin (m + 1)) := Option.map k.succAbove
    let Y' : Matrix (Option (Fin m)) (Option (Fin m)) ℝ := Y.submatrix emb emb
    refine ⟨ih ⟨x, hx_t, rfl⟩, Y', ⟨fun j => hY.1 (k.succAbove j), ?_, hY.2.2.1,
      fun j => hY.2.2.2.1 (k.succAbove j), ?_, ?_⟩, hYpsd.submatrix emb⟩
    · ext a b; exact congr_fun (congr_fun hY.2.1 (emb a)) (emb b)
    · intro j
      obtain ⟨y, hy_t, hy⟩ := hY.2.2.2.2.1 (k.succAbove j)
      exact ⟨drop y, ih ⟨y, hy_t, rfl⟩, fun i => hy (k.succAbove i)⟩
    · intro j
      obtain ⟨z, hz_t, hz⟩ := hY.2.2.2.2.2 (k.succAbove j)
      exact ⟨drop z, ih ⟨z, hz_t, rfl⟩, fun i => hz (k.succAbove i)⟩

/-- Upper bound: for all `q ≥ 2` and all `n : ℕ`, every `x ∈ N_+^{(q-1)}(P_{n,q})` satisfies
`∑ x_i ≤ q - 1`. -/
private lemma pUnifIndep_lsPlus_sum_le :
    ∀ q : ℕ, 2 ≤ q → ∀ n : ℕ, ∀ x ∈ iterClosure lsPlusClosure (q - 1) (pUnifIndep n q).polytope,
      ∑ i : Fin n, x i ≤ ((q - 1 : ℕ) : ℝ) := by
  intro q
  induction q with
  | zero => intro hq; omega
  | succ q ih =>
    intro hq n x hx
    have hq1 : 1 ≤ q := by omega
    -- Extract LS_+ matrix Y for x ∈ N_+^{(q)}(P_{n, q+1}) = lsPlusClosure (N_+^{(q-1)}(P_{n, q+1}))
    have hsub_eq : q + 1 - 1 = (q - 1) + 1 := by omega
    rw [hsub_eq] at hx
    obtain ⟨_, Y, hY, hYpsd⟩ := hx
    obtain ⟨hcube, hsymm, hY00, hdiag, hcol1, _⟩ := hY
    -- Key row bound: for every k : Fin n, ∑ i, Y (some k) (some i) ≤ q * x k
    have hrow_le : ∀ k : Fin n, ∑ i : Fin n, Y (some k) (some i) ≤ (q : ℝ) * x k := by
      intro k
      obtain ⟨y, hy_prev, hy⟩ := hcol1 k
      have hsym_col : ∀ i : Fin n, Y (some k) (some i) = x k * y i := fun i => by
        rw [hsymm.apply (some i) (some k)]; exact hy i
      simp_rw [hsym_col, ← Finset.mul_sum]
      by_cases hxk : x k = 0
      · simp [hxk]
      · have hxk_pos : 0 < x k := lt_of_le_of_ne (hcube k).1 (Ne.symm hxk)
        have hyk : y k = 1 := by
          have h := hy k
          rw [(hdiag k).2] at h
          have hmul : x k * (y k - 1) = 0 := by linarith
          rcases mul_eq_zero.mp hmul with h0 | h1
          · exact absurd h0 hxk
          · linarith
        -- By face projection, y ∈ N_+^{(q-1)}(P_{n, q+1} ∩ {w | w k = 1})
        have hy_face : y ∈ iterClosure lsPlusClosure (q - 1)
            ((pUnifIndep n (q + 1)).polytope ∩ {w | w k = 1}) :=
          step_lsplus_face_projection (pUnifIndep n (q + 1)).polytope k (q - 1) ⟨hy_prev, hyk⟩
        suffices hy_sum : ∑ i : Fin n, y i ≤ (q : ℝ) by
          exact (mul_le_mul_of_nonneg_left hy_sum (le_of_lt hxk_pos)).trans_eq (mul_comm _ _)
        by_cases hq_eq1 : q = 1
        · -- Base case q + 1 = 2: y ∈ P_{n, 2} with y k = 1 forces y i = 0 for all i ≠ k!
          subst hq_eq1
          simp only [Nat.sub_self, iterClosure] at hy_face
          have hy_zero : ∀ i : Fin n, i ≠ k → y i = 0 := by
            intro i hik
            have hTcard : ({k, i} : Finset (Fin n)).card = 2 := Finset.card_pair hik.symm
            have hg := hy_face.1.2.1 { d := ((2 - 1 : ℕ) : ℝ), a := fun j => if j ∈ ({k, i} : Finset (Fin n)) then 1 else 0 } (by
              simp only [pUnifIndep, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard,
                Finset.subset_univ, true_and]
              exact ⟨{k, i}, hTcard, rfl⟩)
            simp only [AffineIneq.eval] at hg
            have hsum2 : ∑ j : Fin n, (if j ∈ ({k, i} : Finset (Fin n)) then (1 : ℝ) else 0) * y j = y k + y i := by
              have h1 : ∀ j : Fin n, (if j ∈ ({k, i} : Finset (Fin n)) then (1 : ℝ) else 0) * y j =
                  if j ∈ ({k, i} : Finset (Fin n)) then y j else 0 := fun j => by split_ifs <;> ring
              simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hik.symm]
            rw [hsum2, hyk] at hg
            have hyi_nn : 0 ≤ y i := (hy_face.1.1 i).1
            norm_num at hg; linarith
          rw [Finset.sum_eq_single k (fun i _ hik => hy_zero i hik) (fun h => absurd (Finset.mem_univ k) h), hyk]
          simp
        · -- Inductive step q ≥ 2: drop coordinate k (note n ≥ 1 since k : Fin n)
          have hq2 : 2 ≤ q := by omega
          cases n with
          | zero => exact Fin.elim0 k
          | succ m =>
            let drop : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun w j => w (k.succAbove j)
            have hdrop_mem : drop y ∈ iterClosure lsPlusClosure (q - 1) (pUnifIndep m q).polytope := by
              have h1 := lsPlus_drop_coord k ((pUnifIndep (m + 1) (q + 1)).polytope ∩ {w | w k = 1}) (q - 1)
                ⟨y, hy_face, rfl⟩
              refine iterClosure_mono (fun _ _ h => lsPlusClosure_mono h) ?_ (q - 1) h1
              rintro _ ⟨w, ⟨hwP, hwk⟩, rfl⟩
              refine ⟨fun j => hwP.1 (k.succAbove j), fun g hg => ?_, by simp [pUnifIndep]⟩
              simp only [pUnifIndep, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard,
                Finset.subset_univ, true_and] at hg
              obtain ⟨T, hTcard, rfl⟩ := hg
              let T' : Finset (Fin (m + 1)) := insert k (T.map (Fin.succAboveEmb k))
              have hk_not : k ∉ T.map (Fin.succAboveEmb k) := by
                simp only [Finset.mem_map, Fin.succAboveEmb_apply]
                rintro ⟨j, _, hj⟩
                exact Fin.succAbove_ne k j hj
              have hT'card : T'.card = q + 1 := by
                rw [Finset.card_insert_of_notMem hk_not, Finset.card_map, hTcard]
              have hg' := hwP.2.1 { d := ((q + 1 - 1 : ℕ) : ℝ), a := fun i => if i ∈ T' then 1 else 0 } (by
                simp only [pUnifIndep, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard,
                  Finset.subset_univ, true_and]
                exact ⟨T', hT'card, rfl⟩)
              simp only [AffineIneq.eval] at hg' ⊢
              have hsumT : ∑ j : Fin m, (if j ∈ T then (1 : ℝ) else 0) * drop w j = ∑ j ∈ T, w (k.succAbove j) := by
                have h1 : ∀ j : Fin m, (if j ∈ T then (1 : ℝ) else 0) * drop w j =
                    if j ∈ T then w (k.succAbove j) else 0 := fun j => by split_ifs <;> simp [drop]
                simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
              have hsumT' : ∑ i : Fin (m + 1), (if i ∈ T' then (1 : ℝ) else 0) * w i =
                  w k + ∑ j ∈ T, w (k.succAbove j) := by
                have h1 : ∀ i : Fin (m + 1), (if i ∈ T' then (1 : ℝ) else 0) * w i =
                    if i ∈ T' then w i else 0 := fun i => by split_ifs <;> ring
                simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
                rw [Finset.sum_insert hk_not, Finset.sum_map]
                rfl
              rw [hsumT', hwk] at hg'
              rw [hsumT]
              rw [Nat.cast_sub (by omega : 1 ≤ q)]
              push_cast at hg' ⊢
              linarith
            have hih_res := ih hq2 m (drop y) hdrop_mem
            rw [Fin.sum_univ_succAbove _ k, hyk]
            rw [Nat.cast_sub (by omega : 1 ≤ q)] at hih_res
            push_cast at hih_res
            linarith
    -- Evaluate Y on v = (∑ x_i, -1, ..., -1): 0 ≤ -(∑ x_i)² + q (∑ x_i)
    set Sx : ℝ := ∑ i : Fin n, x i
    let v : Option (Fin n) → ℝ := fun a => match a with | none => Sx | some _ => -1
    have hq_nn : 0 ≤ v ⬝ᵥ Y.mulVec v := by
      simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hYpsd).2 v
    have hq_val : v ⬝ᵥ Y.mulVec v = -Sx ^ 2 + ∑ k : Fin n, ∑ i : Fin n, Y (some k) (some i) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, v, hY00]
      have h1 : ∑ i : Fin n, Y none (some i) * (-1 : ℝ) = -Sx := by
        simp_rw [fun i => (hdiag i).1, mul_neg_one, Finset.sum_neg_distrib]; rfl
      have h2 : ∀ k : Fin n, Y (some k) none = x k := fun k => by
        rw [hsymm.apply none (some k)]; exact (hdiag k).1
      rw [h1]
      have h3 : ∑ k : Fin n, (-1 : ℝ) * (Y (some k) none * Sx + ∑ i : Fin n, Y (some k) (some i) * (-1 : ℝ)) =
          -Sx ^ 2 + ∑ k : Fin n, ∑ i : Fin n, Y (some k) (some i) := by
        have hterm : ∀ k : Fin n, (-1 : ℝ) * (Y (some k) none * Sx + ∑ i : Fin n, Y (some k) (some i) * (-1 : ℝ)) =
            -(x k * Sx) + ∑ i : Fin n, Y (some k) (some i) := fun k => by
          rw [h2 k]
          simp only [mul_neg_one, Finset.sum_neg_distrib]
          ring
        rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.sum_mul, sq]
      rw [h3]; ring
    have hsum_Y : ∑ k : Fin n, ∑ i : Fin n, Y (some k) (some i) ≤ (q : ℝ) * Sx := by
      calc ∑ k : Fin n, ∑ i : Fin n, Y (some k) (some i)
          ≤ ∑ k : Fin n, (q : ℝ) * x k := Finset.sum_le_sum fun k _ => hrow_le k
        _ = (q : ℝ) * Sx := by rw [← Finset.mul_sum]
    have hSx_nn : 0 ≤ Sx := Finset.sum_nonneg fun i _ => (hcube i).1
    have hquad_le : Sx * (Sx - (q : ℝ)) ≤ 0 := by nlinarith
    have hres : Sx ≤ (q : ℝ) := by nlinarith
    simpa using hres

/-- Lower bound: `q - 1 ≤ lsPlusRank (pUnifIndep n q)` via local layers `V_t`. -/
private lemma pUnifIndep_lsPlusRank_ge (n q : ℕ) (hq : 2 ≤ q) (hn : 2 * q - 1 ≤ n) :
    ((q - 1 : ℕ) : ℕ∞) ≤ lsPlusRank (pUnifIndep n q) := by
  classical
  let V : ℕ → Set (Fin n → ℝ) := fun t =>
    {w | (∀ i : Fin n, w i = 0 ∨ w i = (1 : ℝ) / 2 ∨ w i = 1) ∧
         (Finset.univ.filter fun i : Fin n => w i = 1).card ≤ q - 2 - t}
  have hV_sub : ∀ t ≤ q - 2, V t ⊆ iterClosure lsPlusClosure t (pUnifIndep n q).polytope := by
    intro t ht
    induction t with
    | zero =>
      intro w ⟨hw, hones⟩
      refine ⟨fun i => by rcases hw i with h | h | h <;> constructor <;> linarith, fun g hg => ?_, by simp [pUnifIndep]⟩
      simp only [pUnifIndep, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hg
      obtain ⟨T, hTcard, rfl⟩ := hg
      simp only [AffineIneq.eval]
      set O := Finset.univ.filter fun i : Fin n => w i = 1
      have hsum : ∑ i : Fin n, (if i ∈ T then (1 : ℝ) else 0) * w i ≤
          ((T ∩ O).card : ℝ) + ((1 : ℝ) / 2) * ((T.card - (T ∩ O).card : ℕ) : ℝ) := by
        have h1 : ∑ i : Fin n, (if i ∈ T then (1 : ℝ) else 0) * w i = ∑ i ∈ T, w i := by
          have ha : ∀ i : Fin n, (if i ∈ T then (1 : ℝ) else 0) * w i = if i ∈ T then w i else 0 :=
            fun i => by split_ifs <;> ring
          simp_rw [ha, Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1]
        have h2 : ∑ i ∈ T, w i ≤ ∑ i ∈ T, if i ∈ O then (1 : ℝ) else (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases hw i with h0 | h12 | h1
          · have hnot : i ∉ O := by simp [O]; linarith
            simp [h0, hnot]
          · have hnot : i ∉ O := by simp [O]; linarith
            simp [h12, hnot]
          · have hin : i ∈ O := by simp [O, h1]
            simp [h1, hin]
        have h3 : ∑ i ∈ T, (if i ∈ O then (1 : ℝ) else (1 / 2 : ℝ)) =
            ((T ∩ O).card : ℝ) + ((1 : ℝ) / 2) * ((T.card - (T ∩ O).card : ℕ) : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not T (fun i => i ∈ O)]
          have hA : ∑ i ∈ T.filter (fun i => i ∈ O), (if i ∈ O then (1 : ℝ) else 1 / 2) =
              ((T ∩ O).card : ℝ) := by
            rw [Finset.filter_mem_eq_inter]
            have : ∀ i ∈ T ∩ O, (if i ∈ O then (1 : ℝ) else 1 / 2) = 1 := fun i hi =>
              if_pos (Finset.mem_inter.mp hi).2
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hB : ∑ i ∈ T.filter (fun i => i ∉ O), (if i ∈ O then (1 : ℝ) else 1 / 2) =
              ((1 : ℝ) / 2) * ((T.card - (T ∩ O).card : ℕ) : ℝ) := by
            have : ∀ i ∈ T.filter (fun i => i ∉ O), (if i ∈ O then (1 : ℝ) else 1 / 2) = 1 / 2 :=
              fun i hi => if_neg (Finset.mem_filter.mp hi).2
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
            have hc : (T.filter fun i => i ∉ O).card = T.card - (T ∩ O).card := by
              have htot := Finset.card_filter_add_card_filter_not (s := T) (p := fun i => i ∈ O)
              rw [Finset.filter_mem_eq_inter] at htot; omega
            rw [hc]; ring
          rw [hA, hB]
        linarith
      have hTO_le : (T ∩ O).card ≤ q - 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by simpa [O] using hones)
      have hTO_leT : (T ∩ O).card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
      rw [Nat.cast_sub hTO_leT, hTcard] at hsum
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      have hTO_R : ((T ∩ O).card : ℝ) ≤ (q : ℝ) - 2 := by
        have h : ((T ∩ O).card : ℝ) ≤ ((q - 2 : ℕ) : ℝ) := by exact_mod_cast hTO_le
        rw [Nat.cast_sub hq] at h; push_cast at h; exact h
      push_cast at hsum ⊢
      linarith
    | succ t ih =>
      intro w hw
      have hmono : V (t + 1) ⊆ V t := fun u ⟨hu, hc⟩ => ⟨hu, hc.trans (by omega)⟩
      have hwt : w ∈ iterClosure lsPlusClosure t (pUnifIndep n q).polytope := ih (by omega) (hmono hw)
      have hcube : w ∈ unitCube n := fun i => by rcases hw.1 i with h | h | h <;> constructor <;> linarith
      let v0 : Option (Fin n) → ℝ := fun a => match a with | none => 1 | some i => w i
      let diagD : Option (Fin n) → ℝ := fun a => match a with | none => 0 | some i => w i * (1 - w i)
      let Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ := Matrix.vecMulVec v0 v0 + Matrix.diagonal diagD
      have hY_apply : ∀ a b, Y a b = v0 a * v0 b + Matrix.diagonal diagD a b := fun _ _ => rfl
      have hYpsd : Y.PosSemidef := by
        have h1 : (Matrix.vecMulVec v0 v0).PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨by ext a b; rw [Matrix.conjTranspose_apply]; simp [Matrix.vecMulVec_apply, mul_comm], fun u => ?_⟩
          have hq' : star u ⬝ᵥ (Matrix.vecMulVec v0 v0).mulVec u = (∑ a, u a * v0 a) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.vecMulVec_apply, sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          rw [hq']; exact sq_nonneg _
        have h2 : (Matrix.diagonal diagD).PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro a; cases a with
          | none => simp [diagD]
          | some i => simp only [diagD]; exact mul_nonneg (hcube i).1 (by linarith [(hcube i).2])
        exact h1.add h2
      have hYsymm : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hYpsd.1
      refine ⟨hwt, Y, ⟨hcube, hYsymm, by rw [hY_apply]; simp [v0, diagD],
        fun i => ⟨by rw [hY_apply]; simp [v0, diagD],
          by rw [hY_apply]; simp only [v0, diagD, Matrix.diagonal_apply_eq]; ring⟩,
        ?_, ?_⟩, hYpsd⟩
      · intro i
        rcases hw.1 i with h0 | h12 | h1
        · refine ⟨w, hwt, fun j => by rw [hY_apply]; by_cases hji : j = i <;> simp [v0, diagD, h0, hji]⟩
        · let wP := Function.update w i 1
          have hwP : wP ∈ V t := by
            refine ⟨fun j => ?_, ?_⟩
            · by_cases hj : j = i
              · rw [hj]; right; right; simp [wP]
              · simp only [wP, Function.update_of_ne hj]; exact hw.1 j
            · have hsub : (Finset.univ.filter fun j => wP j = 1) ⊆ insert i (Finset.univ.filter fun j => w j = 1) := by
                intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
                by_cases hji : j = i
                · left; exact hji
                · right; simpa [wP, Function.update_of_ne hji] using hj
              calc (Finset.univ.filter fun j => wP j = 1).card
                  ≤ (insert i (Finset.univ.filter fun j => w j = 1)).card := Finset.card_le_card hsub
                _ ≤ (Finset.univ.filter fun j => w j = 1).card + 1 := Finset.card_insert_le _ _
                _ ≤ q - 2 - t := by have := hw.2; omega
          refine ⟨wP, ih (by omega) hwP, fun j => ?_⟩
          rw [hY_apply]
          by_cases hji : j = i
          · rw [hji]; simp only [v0, diagD, wP, Matrix.diagonal_apply_eq, Function.update_self, h12]; ring
          · simp only [v0, diagD, wP, Matrix.diagonal_apply_ne _ (show (some j : Option (Fin n)) ≠ some i from fun h => hji (Option.some.inj h)),
              Function.update_of_ne hji, h12, add_zero]; ring
        · refine ⟨w, hwt, fun j => by rw [hY_apply]; by_cases hji : j = i <;> simp [v0, diagD, h1, hji]⟩
      · intro i
        rcases hw.1 i with h0 | h12 | h1
        · refine ⟨w, hwt, fun j => by rw [hY_apply, hY_apply]; by_cases hji : j = i <;> simp [v0, diagD, h0, hji]⟩
        · let wM := Function.update w i 0
          have hwM : wM ∈ V t := by
            refine ⟨fun j => ?_, ?_⟩
            · by_cases hj : j = i
              · rw [hj]; left; simp [wM]
              · simp only [wM, Function.update_of_ne hj]; exact hw.1 j
            · have hsub : (Finset.univ.filter fun j => wM j = 1) ⊆ (Finset.univ.filter fun j => w j = 1) := by
                intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                by_cases hji : j = i
                · rw [hji] at hj; simp [wM] at hj
                · simpa [wM, Function.update_of_ne hji] using hj
              exact (Finset.card_le_card hsub).trans (hw.2.trans (by omega))
          refine ⟨wM, ih (by omega) hwM, fun j => ?_⟩
          rw [hY_apply, hY_apply]
          by_cases hji : j = i
          · rw [hji]; simp only [v0, diagD, wM, Matrix.diagonal_apply_eq,
              Matrix.diagonal_apply_ne _ (Option.some_ne_none i), Function.update_self, h12]; ring
          · simp only [v0, diagD, wM,
              Matrix.diagonal_apply_ne _ (Option.some_ne_none j),
              Matrix.diagonal_apply_ne _ (show (some j : Option (Fin n)) ≠ some i from fun h => hji (Option.some.inj h)),
              Function.update_of_ne hji, h12, add_zero]; ring
        · refine ⟨w, hwt, fun j => by rw [hY_apply, hY_apply]; by_cases hji : j = i <;> simp [v0, diagD, h1, hji]⟩
  have hhalf_mem : halfVec n ∈ V (q - 2) := by
    refine ⟨fun _ => Or.inr (Or.inl rfl), ?_⟩
    have hemp : (Finset.univ.filter fun i : Fin n => halfVec n i = 1) = ∅ := by
      ext i; simp [halfVec]
    simp [hemp]
  have hhalf_not : halfVec n ∉ (pUnifIndep n q).intHull := by
    rw [pUnifIndep_intHull_eq n q hq (by omega)]
    intro ⟨_, hsum⟩
    simp only [halfVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hnR : (2 * (q : ℝ) - 1) ≤ (n : ℝ) := by
      have : ((2 * q - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * q)] at this; push_cast at this; exact this
    rw [Nat.cast_sub (by omega : 1 ≤ q)] at hsum; push_cast at hsum
    linarith
  have h := le_hierarchyRank_of_mem_not_mem
    (H := fun t => iterClosure lsPlusClosure t (pUnifIndep n q).polytope)
    (target := (pUnifIndep n q).intHull)
    (iterClosure_antitone (fun _ _ h => h.1) _)
    (hV_sub (q - 2) le_rfl hhalf_mem) hhalf_not
  have heq : q - 2 + 1 = q - 1 := by omega
  rw [heq] at h; exact h

/-- Split lower bound: `⌈log₂(n / q)⌉ ≤ splitRank (pUnifIndep n q)`. -/
private lemma pUnifIndep_splitRank_ge (n q : ℕ) (hq : 2 ≤ q) (hn : 2 * q - 1 ≤ n) :
    (Nat.ceil (Real.logb 2 ((n : ℝ) / (q : ℝ))) : ℕ∞) ≤ splitRank (pUnifIndep n q) := by
  classical
  let α : ℕ → ℝ := fun t => (((q - 1 : ℕ) : ℝ) / (q : ℝ)) * (2 : ℝ)⁻¹ ^ t
  let Vint : Set (Fin n → ℝ) := {x | x ∈ binaryCube n ∧ ∑ i : Fin n, x i ≤ ((q - 1 : ℕ) : ℝ)}
  let Q : ℕ → Set (Fin n → ℝ) := fun t =>
    convexHull ℝ (Vint ∪ {w | ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ α t})
  have hα_pos : ∀ t, 0 < α t := fun t => by
    have hq1 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
    have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
    positivity
  have hα_le1 : ∀ t, α t ≤ 1 := fun t => by
    have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
    have h1 : ((q - 1 : ℕ) : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq0).mpr (by exact_mod_cast Nat.sub_le q 1)
    have h2 : (2 : ℝ)⁻¹ ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    show (((q - 1 : ℕ) : ℝ) / (q : ℝ)) * (2 : ℝ)⁻¹ ^ t ≤ 1
    have h1nn : 0 ≤ ((q - 1 : ℕ) : ℝ) / (q : ℝ) := by positivity
    have h2nn : 0 ≤ (2 : ℝ)⁻¹ ^ t := by positivity
    nlinarith
  have hQ0 : Q 0 ⊆ (pUnifIndep n q).polytope := by
    apply convexHull_min _ (polytope_convex _)
    rintro x (hxV | hxB)
    · refine ⟨fun i => by rcases hxV.1 i with h | h <;> simp [h], fun g hg => ?_, by simp [pUnifIndep]⟩
      simp only [pUnifIndep, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hg
      obtain ⟨T, _, rfl⟩ := hg
      simp only [AffineIneq.eval]
      have hle : ∑ i : Fin n, (if i ∈ T then (1 : ℝ) else 0) * x i ≤ ∑ i : Fin n, x i :=
        Finset.sum_le_sum fun i _ => by rcases hxV.1 i with h | h <;> split_ifs <;> simp [h]
      linarith [hxV.2]
    · refine ⟨fun i => ⟨(hxB i).1, (hxB i).2.trans (hα_le1 0)⟩, fun g hg => ?_, by simp [pUnifIndep]⟩
      simp only [pUnifIndep, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hg
      obtain ⟨T, hTcard, rfl⟩ := hg
      simp only [AffineIneq.eval]
      have hle : ∑ i : Fin n, (if i ∈ T then (1 : ℝ) else 0) * x i ≤ (q : ℝ) * α 0 := by
        calc ∑ i : Fin n, (if i ∈ T then (1 : ℝ) else 0) * x i
            = ∑ i ∈ T, x i := by
              have h1 : ∀ i : Fin n, (if i ∈ T then (1 : ℝ) else 0) * x i = if i ∈ T then x i else 0 :=
                fun i => by split_ifs <;> ring
              simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
          _ ≤ ∑ _i ∈ T, α 0 := Finset.sum_le_sum fun i _ => (hxB i).2
          _ = (q : ℝ) * α 0 := by rw [Finset.sum_const, nsmul_eq_mul, hTcard]
      have hqα : (q : ℝ) * α 0 = ((q - 1 : ℕ) : ℝ) := by
        simp only [α, pow_zero, mul_one]; field_simp
      linarith
  -- Step: Q (t + 1) ⊆ splitClosure (Q t)
  have hQ_step : ∀ t, Q (t + 1) ⊆ splitClosure (Q t) := by
    intro t
    have hconv_sc : Convex ℝ (splitClosure (Q t)) :=
      (convex_convexHull ℝ _).inter
        (convex_iInter fun π => convex_iInter fun _ => convex_iInter fun π₀ =>
          convex_convexHull ℝ (Q t ∩ splitDisj π π₀))
    have hbox_sub : ∀ w, (∀ i, 0 ≤ w i ∧ w i ≤ α t) → w ∈ Q t := fun w hw =>
      subset_convexHull ℝ _ (Or.inr hw)
    have h0_mem : (0 : Fin n → ℝ) ∈ Q t := hbox_sub 0 (fun _ => ⟨le_rfl, le_of_lt (hα_pos t)⟩)
    have hα_half : 2 * α (t + 1) = α t := by simp only [α, pow_succ]; ring
    apply convexHull_min _ hconv_sc
    rintro w (hwV | hwB)
    · -- Binary vertex: already in Q t ∩ splitDisj π π₀
      have hwQt : w ∈ Q t := subset_convexHull ℝ _ (Or.inl hwV)
      refine ⟨hwQt, ?_⟩
      simp only [Set.mem_iInter]
      intro π _ π₀
      apply subset_convexHull ℝ
      refine ⟨hwQt, ?_⟩
      let sInt : ℤ := ∑ i : Fin n, if w i = 1 then π i else 0
      have hcast : (sInt : ℝ) = ∑ i : Fin n, (π i : ℝ) * w i := by
        simp only [sInt, Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by rcases hwV.1 i with h | h <;> simp [h]
      simp only [splitDisj, Set.mem_ofPred_eq, ← hcast]
      rcases le_or_gt sInt π₀ with hle | hgt
      · left; exact_mod_cast hle
      · right; have hge : π₀ + 1 ≤ sInt := by omega
        have hgeR : ((π₀ + 1 : ℤ) : ℝ) ≤ (sInt : ℝ) := by exact_mod_cast hge
        push_cast at hgeR; exact hgeR
    · -- Box point w ∈ [0, α (t + 1)]^n
      have hwQt : w ∈ Q t := hbox_sub w fun i => ⟨(hwB i).1, by linarith [(hwB i).2, hα_pos (t + 1), hα_half]⟩
      refine ⟨hwQt, ?_⟩
      simp only [Set.mem_iInter]
      -- Helper for the π₀ = 0 case (used directly for π₀ = 0 and via -π for π₀ = -1)
      have hcase0 : ∀ (π : Fin n → ℤ),
          0 < ∑ i : Fin n, (π i : ℝ) * w i →
          ∑ i : Fin n, (π i : ℝ) * w i < 1 →
          w ∈ convexHull ℝ (Q t ∩ splitDisj π 0) := by
        intro π hpos hlt1
        set Sp : Finset (Fin n) := Finset.univ.filter fun i => 1 ≤ π i
        let wP : Fin n → ℝ := fun i => if i ∈ Sp then w i else 0
        let wM : Fin n → ℝ := fun i => if i ∈ Sp then 0 else w i
        set θ : ℝ := ∑ i ∈ Sp, w i
        have hsum_pos : 0 < ∑ i ∈ Sp, (π i : ℝ) * w i := by
          have hle_tot : ∑ i : Fin n, (π i : ℝ) * w i ≤ ∑ i ∈ Sp, (π i : ℝ) * w i := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ Sp),
              Finset.filter_mem_eq_inter, Finset.univ_inter]
            have hnp : ∑ i ∈ Finset.univ.filter (fun i => i ∉ Sp), (π i : ℝ) * w i ≤ 0 := by
              refine Finset.sum_nonpos fun i hi => ?_
              have hle0 : π i ≤ 0 := by
                have := (Finset.mem_filter.mp hi).2
                simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
                omega
              exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle0) (hwB i).1
            linarith
          linarith
        have hθ_pos : 0 < θ := by
          by_contra hle0
          push Not at hle0
          have hθ0 : θ = 0 := le_antisymm hle0 (Finset.sum_nonneg fun i _ => (hwB i).1)
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hwB i).1).mp hθ0
          have h0 : ∑ i ∈ Sp, (π i : ℝ) * w i = 0 := Finset.sum_eq_zero fun i hi => by rw [hall i hi, mul_zero]
          linarith
        have hwM_dot : ∑ i : Fin n, (π i : ℝ) * wM i ≤ 0 := by
          refine Finset.sum_nonpos fun i _ => ?_
          by_cases hi : i ∈ Sp
          · simp [wM, hi]
          · simp only [wM, hi, ite_false]
            have hle0 : π i ≤ 0 := by simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi; omega
            exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle0) (hwB i).1
        have hwP_dot : θ ≤ ∑ i : Fin n, (π i : ℝ) * wP i := by
          have h1 : ∑ i : Fin n, (π i : ℝ) * wP i = ∑ i ∈ Sp, (π i : ℝ) * w i := by
            have ha : ∀ i : Fin n, (π i : ℝ) * wP i = if i ∈ Sp then (π i : ℝ) * w i else 0 :=
              fun i => by simp only [wP]; split_ifs <;> ring
            simp_rw [ha, Finset.sum_ite_mem, Finset.univ_inter]
          rw [h1]
          refine Finset.sum_le_sum fun i hi => ?_
          have h1i : (1 : ℝ) ≤ (π i : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hi).2
          nlinarith [(hwB i).1]
        by_cases hθ_le : θ ≤ 1 / 2
        · -- w = θ • pP + (1 - θ) • pM
          let pP : Fin n → ℝ := Sp.centerMass (fun i => w i / θ) (fun i => Pi.single i (1 : ℝ))
          let pM : Fin n → ℝ := (1 - θ)⁻¹ • wM
          have hpP_mem : pP ∈ Q t ∩ splitDisj π 0 := by
            have hsumw : ∑ i ∈ Sp, w i / θ = 1 := by
              rw [← Finset.sum_div, div_self (ne_of_gt hθ_pos)]
            refine ⟨?_, ?_⟩
            · refine (convex_convexHull ℝ _).centerMass_mem
                (fun i _ => div_nonneg (hwB i).1 (le_of_lt hθ_pos))
                (by rw [hsumw]; norm_num) (fun i _ => subset_convexHull ℝ _ (Or.inl ?_))
              refine ⟨fun j => by by_cases hj : j = i <;> simp [Pi.single_apply, hj], ?_⟩
              rw [Finset.sum_eq_single i (fun j _ hji => Pi.single_eq_of_ne hji _) (fun h => absurd (Finset.mem_univ i) h),
                Pi.single_eq_same]
              exact_mod_cast (show 1 ≤ q - 1 by omega)
            · simp only [splitDisj, Set.mem_ofPred_eq, Int.cast_zero, zero_add]
              right
              have hdot : ∑ j : Fin n, (π j : ℝ) * pP j = (∑ i ∈ Sp, (π i : ℝ) * w i) / θ := by
                have hpPj : ∀ j : Fin n, pP j = if j ∈ Sp then w j / θ else 0 := by
                  intro j
                  simp only [pP, Finset.centerMass, hsumw, inv_one, one_smul, Finset.sum_apply,
                    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
                  by_cases hj : j ∈ Sp
                  · rw [if_pos hj, Finset.sum_eq_single j]
                    · simp
                    · intro i _ hij; simp [Ne.symm hij]
                    · intro h; exact absurd hj h
                  · rw [if_neg hj]
                    refine Finset.sum_eq_zero fun i hi => by
                      have hne : j ≠ i := fun h => hj (h ▸ hi)
                      simp [hne]
                simp_rw [hpPj]
                have h1 : ∀ j : Fin n, (π j : ℝ) * (if j ∈ Sp then w j / θ else 0) =
                    if j ∈ Sp then (π j : ℝ) * w j / θ else 0 := fun j => by split_ifs <;> ring
                simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
              rw [hdot, one_le_div hθ_pos]
              have h1 : ∑ i : Fin n, (π i : ℝ) * wP i = ∑ i ∈ Sp, (π i : ℝ) * w i := by
                have ha : ∀ i : Fin n, (π i : ℝ) * wP i = if i ∈ Sp then (π i : ℝ) * w i else 0 :=
                  fun i => by simp only [wP]; split_ifs <;> ring
                simp_rw [ha, Finset.sum_ite_mem, Finset.univ_inter]
              linarith
          have hpM_mem : pM ∈ Q t ∩ splitDisj π 0 := by
            have h1mθ : 1 / 2 ≤ 1 - θ := by linarith
            have hinv_le : (1 - θ)⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
            refine ⟨hbox_sub pM fun i => ?_, ?_⟩
            · simp only [pM, Pi.smul_apply, smul_eq_mul]
              by_cases hi : i ∈ Sp
              · simp [wM, hi, le_of_lt (hα_pos t)]
              · simp only [wM, hi, ite_false]
                exact ⟨mul_nonneg (inv_nonneg.mpr (by linarith)) (hwB i).1, by nlinarith [(hwB i).1, (hwB i).2, hα_half]⟩
            · simp only [splitDisj, Set.mem_ofPred_eq, Int.cast_zero]
              left
              have hdot : ∑ i : Fin n, (π i : ℝ) * pM i = (1 - θ)⁻¹ * ∑ i : Fin n, (π i : ℝ) * wM i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp only [pM, Pi.smul_apply, smul_eq_mul]; ring
              rw [hdot]
              exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by linarith)) hwM_dot
          have hcomb : w = θ • pP + (1 - θ) • pM := by
            have hsumw : ∑ i ∈ Sp, w i / θ = 1 := by rw [← Finset.sum_div, div_self (ne_of_gt hθ_pos)]
            ext j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pM]
            have hpPj : pP j = if j ∈ Sp then w j / θ else 0 := by
              simp only [pP, Finset.centerMass, hsumw, inv_one, one_smul, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul, Pi.single_apply]
              by_cases hj : j ∈ Sp
              · rw [if_pos hj, Finset.sum_eq_single j]
                · simp
                · intro i _ hij; simp [Ne.symm hij]
                · intro h; exact absurd hj h
              · rw [if_neg hj]
                refine Finset.sum_eq_zero fun i hi => by
                  have hne : j ≠ i := fun h => hj (h ▸ hi)
                  simp [hne]
            rw [hpPj]
            have h1mθ_ne : 1 - θ ≠ 0 := by linarith
            have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
            by_cases hj : j ∈ Sp <;> simp [wM, hj] <;> field_simp
          rw [hcomb]
          exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hpP_mem) (subset_convexHull ℝ _ hpM_mem)
            (le_of_lt hθ_pos) (by linarith) (by ring)
        · -- θ > 1/2: average 2 • wP and 2 • wM
          push Not at hθ_le
          have h2wP : (2 : ℝ) • wP ∈ Q t ∩ splitDisj π 0 := by
            refine ⟨hbox_sub _ fun i => ?_, ?_⟩
            · simp only [Pi.smul_apply, smul_eq_mul, wP]; split_ifs
              · exact ⟨by linarith [(hwB i).1], by linarith [(hwB i).2, hα_half]⟩
              · exact ⟨by norm_num, by linarith [hα_pos t]⟩
            · simp only [splitDisj, Set.mem_ofPred_eq, Int.cast_zero, zero_add]
              right
              have hdot : ∑ i : Fin n, (π i : ℝ) * ((2 : ℝ) • wP) i = 2 * ∑ i : Fin n, (π i : ℝ) * wP i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
              rw [hdot]; linarith
          have h2wM : (2 : ℝ) • wM ∈ Q t ∩ splitDisj π 0 := by
            refine ⟨hbox_sub _ fun i => ?_, ?_⟩
            · simp only [Pi.smul_apply, smul_eq_mul, wM]; split_ifs
              · exact ⟨by norm_num, by linarith [hα_pos t]⟩
              · exact ⟨by linarith [(hwB i).1], by linarith [(hwB i).2, hα_half]⟩
            · simp only [splitDisj, Set.mem_ofPred_eq, Int.cast_zero]
              left
              have hdot : ∑ i : Fin n, (π i : ℝ) * ((2 : ℝ) • wM) i = 2 * ∑ i : Fin n, (π i : ℝ) * wM i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
              rw [hdot]; linarith
          have hcomb : w = ((1 : ℝ) / 2) • ((2 : ℝ) • wP) + ((1 : ℝ) / 2) • ((2 : ℝ) • wM) := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, wP, wM]; split_ifs <;> ring
          rw [hcomb]
          exact convex_convexHull ℝ _ (subset_convexHull ℝ _ h2wP) (subset_convexHull ℝ _ h2wM)
            (by norm_num) (by norm_num) (by norm_num)
      intro π _ π₀
      by_cases hin : w ∈ splitDisj π π₀
      · exact subset_convexHull ℝ _ ⟨hwQt, hin⟩
      · simp only [splitDisj, Set.mem_ofPred_eq, not_or, not_le] at hin
        by_cases h0 : π₀ = 0
        · subst h0; exact hcase0 π (by simpa using hin.1) (by simpa using hin.2)
        · by_cases hm1 : π₀ = -1
          · subst hm1
            have hneg := hcase0 (-π) (by simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]; push_cast at hin; linarith [hin.2])
              (by simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]; push_cast at hin; linarith [hin.1])
            have hdisj_eq : splitDisj (-π) 0 = splitDisj π (-1) := by
              ext y
              simp only [splitDisj, Set.mem_ofPred_eq, Pi.neg_apply, Int.cast_neg, neg_mul,
                Finset.sum_neg_distrib, Int.cast_zero, zero_add, Int.cast_neg, Int.cast_one]
              constructor <;> rintro (h | h)
              · right; linarith
              · left; linarith
              · right; linarith
              · left; linarith
            rwa [hdisj_eq] at hneg
          · -- Either π₀ ≥ 1 or π₀ ≤ -2: 0 and 2 • w average to w on opposite sides!
            have h2w_Qt : (2 : ℝ) • w ∈ Q t := hbox_sub _ fun i =>
              ⟨by simp only [Pi.smul_apply, smul_eq_mul]; linarith [(hwB i).1],
               by simp only [Pi.smul_apply, smul_eq_mul]; linarith [(hwB i).2, hα_half]⟩
            have h0_d : (0 : Fin n → ℝ) ∈ splitDisj π π₀ := by
              simp only [splitDisj, Set.mem_ofPred_eq, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
              rcases (show 1 ≤ π₀ ∨ π₀ ≤ -2 by omega) with h1 | h2
              · left; exact_mod_cast (show (0 : ℤ) ≤ π₀ by omega)
              · right; have : π₀ + 1 ≤ 0 := by omega
                have hR : ((π₀ + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast this
                push_cast at hR; exact hR
            have h2w_d : (2 : ℝ) • w ∈ splitDisj π π₀ := by
              have hdot : ∑ i : Fin n, (π i : ℝ) * ((2 : ℝ) • w) i = 2 * ∑ i : Fin n, (π i : ℝ) * w i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
              simp only [splitDisj, Set.mem_ofPred_eq, hdot]
              rcases (show 1 ≤ π₀ ∨ π₀ ≤ -2 by omega) with h1 | h2
              · right
                have h1R : (1 : ℝ) ≤ (π₀ : ℝ) := by exact_mod_cast h1
                linarith [hin.1]
              · left
                have h2R : (π₀ : ℝ) ≤ -2 := by exact_mod_cast h2
                linarith [hin.2]
            have hcomb : w = ((1 : ℝ) / 2) • (0 : Fin n → ℝ) + ((1 : ℝ) / 2) • ((2 : ℝ) • w) := by
              ext i; simp
            rw [hcomb]
            exact convex_convexHull ℝ (Q t ∩ splitDisj π π₀)
              (subset_convexHull ℝ (Q t ∩ splitDisj π π₀) ⟨h0_mem, h0_d⟩)
              (subset_convexHull ℝ (Q t ∩ splitDisj π π₀) ⟨h2w_Qt, h2w_d⟩)
              (by norm_num) (by norm_num) (by norm_num)
  have hQ_iter : ∀ t, Q t ⊆ iterClosure splitClosure t (pUnifIndep n q).polytope := by
    intro t
    induction t with
    | zero => exact hQ0
    | succ t ih => exact (hQ_step t).trans (splitClosure_mono ih)
  -- At t = ⌈log₂(n / q)⌉ - 1, (fun _ => α t) ∈ Q t \ intHull!
  set L : ℕ := Nat.ceil (Real.logb 2 ((n : ℝ) / (q : ℝ)))
  have hnq_gt1 : (1 : ℝ) < (n : ℝ) / (q : ℝ) := by
    rw [one_lt_div (by positivity : (0 : ℝ) < (q : ℝ))]
    exact_mod_cast (show q < n by omega)
  have hL_pos : 1 ≤ L := by
    have hlog_pos : 0 < Real.logb 2 ((n : ℝ) / (q : ℝ)) := Real.logb_pos (by norm_num) hnq_gt1
    exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hlog_pos))
  set t := L - 1
  have h2t_lt : (2 : ℝ) ^ t < (n : ℝ) / (q : ℝ) := by
    have ht_lt_log : (t : ℝ) < Real.logb 2 ((n : ℝ) / (q : ℝ)) := by
      have hceil_lt := Nat.ceil_lt_add_one (le_of_lt (Real.logb_pos (by norm_num : (1 : ℝ) < 2) hnq_gt1))
      have htR : (t : ℝ) = (L : ℝ) - 1 := by simp only [t]; rw [Nat.cast_sub hL_pos]; simp
      linarith
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ht_lt_log
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at hpow
    exact hpow
  have hpt_mem : (fun _ : Fin n => α t) ∈ Q t :=
    subset_convexHull ℝ _ (Or.inr fun _ => ⟨le_of_lt (hα_pos t), le_rfl⟩)
  have hpt_not : (fun _ : Fin n => α t) ∉ (pUnifIndep n q).intHull := by
    rw [pUnifIndep_intHull_eq n q hq (by omega)]
    intro ⟨_, hsum⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, α] at hsum
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hgt : ((q - 1 : ℕ) : ℝ) < (n : ℝ) * (((q - 1 : ℕ) : ℝ) / (q : ℝ) * (2 : ℝ)⁻¹ ^ t) := by
      have hrew : (n : ℝ) * (((q - 1 : ℕ) : ℝ) / (q : ℝ) * (2 : ℝ)⁻¹ ^ t) =
          ((q - 1 : ℕ) : ℝ) * (((n : ℝ) / (q : ℝ)) / (2 : ℝ) ^ t) := by
        rw [inv_pow]; ring
      rw [hrew]
      have hratio : 1 < ((n : ℝ) / (q : ℝ)) / (2 : ℝ) ^ t := (one_lt_div h2t_pos).mpr h2t_lt
      nlinarith
    linarith
  have h := le_hierarchyRank_of_mem_not_mem
    (H := fun t => iterClosure splitClosure t (pUnifIndep n q).polytope)
    (target := (pUnifIndep n q).intHull)
    (iterClosure_antitone (fun _ => Set.inter_subset_left) _)
    (hQ_iter t hpt_mem) hpt_not
  have heq : t + 1 = L := Nat.sub_add_cancel hL_pos
  rw [heq] at h; exact h

/-- CG upper bound: `cgRank (pUnifIndep n q) ≤ (q - 1) * ⌈log₂((n - 1) / (q - 1))⌉`. -/
private def cgSize (q : ℕ) : ℕ → ℕ
  | 0 => q
  | t + 1 => cgSize q t + (cgSize q t - 1) / (q - 1)

private lemma cgSize_ge_q (q : ℕ) (hq : 2 ≤ q) : ∀ t, q ≤ cgSize q t
  | 0 => le_rfl
  | t + 1 => (cgSize_ge_q q hq t).trans (Nat.le_add_right _ _)

private lemma cgSize_mono (q : ℕ) : ∀ {s t}, s ≤ t → cgSize q s ≤ cgSize q t := by
  intro s t hst
  induction hst with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

private lemma cgSize_doubling (q : ℕ) (hq : 2 ≤ q) :
    ∀ k : ℕ, (q - 1) * 2 ^ k + 1 ≤ cgSize q ((q - 1) * k) := by
  intro k
  induction k with
  | zero => simp [cgSize]; omega
  | succ k ih =>
    have hstep : ∀ j ≤ q - 1, (q - 1) * 2 ^ k + j * 2 ^ k + 1 ≤ cgSize q ((q - 1) * k + j) := by
      intro j _
      induction j with
      | zero => simpa using ih
      | succ j ihj =>
        have hprev := ihj (by omega)
        have hdiv : 2 ^ k ≤ (cgSize q ((q - 1) * k + j) - 1) / (q - 1) := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < q - 1)]
          have : (q - 1) * 2 ^ k ≤ cgSize q ((q - 1) * k + j) - 1 := by omega
          linarith
        have hsucc : cgSize q ((q - 1) * k + (j + 1)) =
            cgSize q ((q - 1) * k + j) + (cgSize q ((q - 1) * k + j) - 1) / (q - 1) := rfl
        rw [hsucc]
        calc (q - 1) * 2 ^ k + (j + 1) * 2 ^ k + 1
            = ((q - 1) * 2 ^ k + j * 2 ^ k + 1) + 2 ^ k := by ring
          _ ≤ cgSize q ((q - 1) * k + j) + (cgSize q ((q - 1) * k + j) - 1) / (q - 1) :=
              Nat.add_le_add hprev hdiv
    have h := hstep (q - 1) le_rfl
    have heq : (q - 1) * (k + 1) = (q - 1) * k + (q - 1) := by ring
    rw [heq]
    calc (q - 1) * 2 ^ (k + 1) + 1 = (q - 1) * 2 ^ k + (q - 1) * 2 ^ k + 1 := by rw [pow_succ]; ring
      _ ≤ cgSize q ((q - 1) * k + (q - 1)) := h

private lemma pUnifIndep_cg_round (n q : ℕ) (hq : 2 ≤ q) :
    ∀ t : ℕ, ∀ S : Finset (Fin n), S.card ≤ cgSize q t →
      ∀ x ∈ iterClosure cgClosure t (pUnifIndep n q).polytope,
        ∑ i ∈ S, x i ≤ ((q - 1 : ℕ) : ℝ) := by
  classical
  intro t
  induction t with
  | zero =>
    intro S hSc x hx
    have hcube := hx.1
    by_cases hSq : S.card ≤ q - 1
    · calc ∑ i ∈ S, x i ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hcube i).2
        _ = (S.card : ℝ) := by simp
        _ ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hSq
    · have hSeq : S.card = q := by simp only [cgSize] at hSc; omega
      have hg := hx.2.1 { d := ((q - 1 : ℕ) : ℝ), a := fun i => if i ∈ S then 1 else 0 } (by
        simp only [pUnifIndep, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        exact ⟨S, hSeq, rfl⟩)
      simp only [AffineIneq.eval] at hg
      have h1 : ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) * x i = ∑ i ∈ S, x i := by
        have ha : ∀ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) * x i = if i ∈ S then x i else 0 :=
          fun i => by split_ifs <;> ring
        simp_rw [ha, Finset.sum_ite_mem, Finset.univ_inter]
      linarith
  | succ t ih =>
    intro S hSc x hx
    set s := cgSize q t
    have hsq : q ≤ s := cgSize_ge_q q hq t
    by_cases hSs : S.card ≤ s
    · exact ih S hSs x hx.1
    · -- s < S.card ≤ s + (s - 1) / (q - 1): average over all s-subsets of S!
      have hs_lt : s < S.card := by omega
      have hS_bound : S.card * (q - 1) < s * q := by
        have hdiv : (s - 1) / (q - 1) * (q - 1) ≤ s - 1 := Nat.div_mul_le_self (s - 1) (q - 1)
        have hSc' : S.card ≤ s + (s - 1) / (q - 1) := hSc
        have hmul : S.card * (q - 1) ≤ (s + (s - 1) / (q - 1)) * (q - 1) := Nat.mul_le_mul_right _ hSc'
        have hexp : (s + (s - 1) / (q - 1)) * (q - 1) = s * (q - 1) + (s - 1) / (q - 1) * (q - 1) := by ring
        have hsq1 : s * (q - 1) + s = s * q := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]
        omega
      let cS : Fin n → ℤ := fun i => if i ∈ S then 1 else 0
      have hbound : ∀ y ∈ iterClosure cgClosure t (pUnifIndep n q).polytope,
          ∑ i : Fin n, (cS i : ℝ) * y i ≤
            ((S.card * (q - 1) : ℕ) : ℝ) / (s : ℝ) := by
        intro y hy
        -- Sum ∑_{i ∈ T} y i ≤ q - 1 over all T ∈ S.powersetCard s
        have hsum_sub : ∑ T ∈ S.powersetCard s, ∑ i ∈ T, y i ≤
            ((S.card.choose s : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) := by
          calc ∑ T ∈ S.powersetCard s, ∑ i ∈ T, y i
              ≤ ∑ _T ∈ S.powersetCard s, ((q - 1 : ℕ) : ℝ) :=
                Finset.sum_le_sum fun T hT => ih T (le_of_eq (Finset.mem_powersetCard.mp hT).2) y hy
            _ = ((S.card.choose s : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
        -- Double counting: each i ∈ S appears in (S.card - 1).choose (s - 1) subsets T ∈ S.powersetCard s
        have hdouble : ∑ T ∈ S.powersetCard s, ∑ i ∈ T, y i =
            (((S.card - 1).choose (s - 1) : ℕ) : ℝ) * ∑ i ∈ S, y i := by
          have h1 : ∑ T ∈ S.powersetCard s, ∑ i ∈ T, y i =
              ∑ i ∈ S, (((S.powersetCard s).filter fun T => i ∈ T).card : ℝ) * y i := by
            trans ∑ T ∈ S.powersetCard s, ∑ i ∈ S, if i ∈ T then y i else 0
            · refine Finset.sum_congr rfl fun T hT => ?_
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hT).1]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [h1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          congr 1
          have hbij : ((S.powersetCard s).filter fun T => i ∈ T).card =
              ((S.erase i).powersetCard (s - 1)).card := by
            refine Finset.card_bij (fun T _ => T.erase i) ?_ ?_ ?_
            · intro T hT
              obtain ⟨hTpc, hiT⟩ := Finset.mem_filter.mp hT
              obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hTpc
              exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i hTS,
                by rw [Finset.card_erase_of_mem hiT, hTc]⟩
            · intro T₁ h1 T₂ h2 heq
              rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2,
                ← Finset.insert_erase (Finset.mem_filter.mp h2).2, heq]
            · intro R hR
              obtain ⟨hRS, hRc⟩ := Finset.mem_powersetCard.mp hR
              have hiR : i ∉ R := fun h => (Finset.mem_erase.mp (hRS h)).1 rfl
              refine ⟨insert i R, ?_, Finset.erase_insert hiR⟩
              rw [Finset.mem_filter, Finset.mem_powersetCard]
              exact ⟨⟨Finset.insert_subset hi (hRS.trans (Finset.erase_subset i S)),
                by rw [Finset.card_insert_of_notMem hiR, hRc]; omega⟩, Finset.mem_insert_self i R⟩
          rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hi]
        -- Identity: S.card * (S.card - 1).choose (s - 1) = s * S.card.choose s
        have habsorb : (S.card : ℝ) * (((S.card - 1).choose (s - 1) : ℕ) : ℝ) =
            (s : ℝ) * (S.card.choose s : ℝ) := by
          have hnat : S.card * (S.card - 1).choose (s - 1) = s * S.card.choose s := by
            have h := Nat.add_one_mul_choose_eq (S.card - 1) (s - 1)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ S.card), Nat.sub_add_cancel (by omega : 1 ≤ s)] at h
            linarith
          exact_mod_cast hnat
        have hch_pos : (0 : ℝ) < (((S.card - 1).choose (s - 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : s - 1 ≤ S.card - 1)
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
        have hsum1 : ∑ i : Fin n, (cS i : ℝ) * y i = ∑ i ∈ S, y i := by
          have ha : ∀ i : Fin n, (cS i : ℝ) * y i = if i ∈ S then y i else 0 :=
            fun i => by by_cases hi : i ∈ S <;> simp [cS, hi]
          simp_rw [ha, Finset.sum_ite_mem, Finset.univ_inter]
        rw [hsum1, le_div_iff₀ hs_pos]
        rw [hdouble] at hsum_sub
        have hmul : (((S.card - 1).choose (s - 1) : ℕ) : ℝ) * ((∑ i ∈ S, y i) * (s : ℝ)) ≤
            (((S.card - 1).choose (s - 1) : ℕ) : ℝ) * ((S.card * (q - 1) : ℕ) : ℝ) := by
          calc (((S.card - 1).choose (s - 1) : ℕ) : ℝ) * ((∑ i ∈ S, y i) * (s : ℝ))
              = (s : ℝ) * ((((S.card - 1).choose (s - 1) : ℕ) : ℝ) * ∑ i ∈ S, y i) := by ring
            _ ≤ (s : ℝ) * ((S.card.choose s : ℝ) * ((q - 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_sub (le_of_lt hs_pos)
            _ = ((s : ℝ) * (S.card.choose s : ℝ)) * ((q - 1 : ℕ) : ℝ) := by ring
            _ = ((S.card : ℝ) * (((S.card - 1).choose (s - 1) : ℕ) : ℝ)) * ((q - 1 : ℕ) : ℝ) := by
                rw [habsorb]
            _ = (((S.card - 1).choose (s - 1) : ℕ) : ℝ) * ((S.card * (q - 1) : ℕ) : ℝ) := by
                push_cast; ring
        exact le_of_mul_le_mul_left hmul hch_pos
      have hround := hx.2 cS (((S.card * (q - 1) : ℕ) : ℝ) / (s : ℝ)) hbound
      have hfl : ⌊((S.card * (q - 1) : ℕ) : ℝ) / (s : ℝ)⌋ ≤ ((q - 1 : ℕ) : ℤ) := by
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
        have hlt : ((S.card * (q - 1) : ℕ) : ℝ) / (s : ℝ) < (q : ℝ) := by
          rw [div_lt_iff₀ hs_pos]
          have : ((S.card * (q - 1) : ℕ) : ℝ) < (s : ℝ) * (q : ℝ) := by exact_mod_cast hS_bound
          linarith
        have hltZ : ⌊((S.card * (q - 1) : ℕ) : ℝ) / (s : ℝ)⌋ < (q : ℤ) :=
          Int.floor_lt.mpr (by exact_mod_cast hlt)
        omega
      have hsum1 : ∑ i : Fin n, (cS i : ℝ) * x i = ∑ i ∈ S, x i := by
        have ha : ∀ i : Fin n, (cS i : ℝ) * x i = if i ∈ S then x i else 0 :=
          fun i => by by_cases hi : i ∈ S <;> simp [cS, hi]
        simp_rw [ha, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum1] at hround
      have hflR : (⌊((S.card * (q - 1) : ℕ) : ℝ) / (s : ℝ)⌋ : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
        exact_mod_cast hfl
      linarith

private lemma pUnifIndep_cgRank_le (n q : ℕ) (hq : 2 ≤ q) (hn : 2 * q - 1 ≤ n) :
    cgRank (pUnifIndep n q) ≤
      (((q - 1) * Nat.ceil (Real.logb 2 (((n - 1 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ))) : ℕ) : ℕ∞) := by
  set k := Nat.ceil (Real.logb 2 (((n - 1 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ)))
  have h2k_ge : ((n - 1 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    have hlog_le : Real.logb 2 (((n - 1 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ) := by
      have h1 : 0 < n - 1 := by omega
      have h2 : 0 < q - 1 := by omega
      positivity
    rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast] at hpow
    exact hpow
  have hn_le_cg : n ≤ cgSize q ((q - 1) * k) := by
    have h1 : (n - 1 : ℕ) ≤ (q - 1) * 2 ^ k := by
      have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
      have hmul : ((n - 1 : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ k :=
        ((div_le_iff₀ hq1_pos).mp h2k_ge).trans_eq (mul_comm _ _)
      exact_mod_cast hmul
    have h2 := cgSize_doubling q hq k
    omega
  apply hierarchyRank_le_of_eq
  apply Set.Subset.antisymm _ (intHull_subset_cgClosure _ _)
  intro x hx
  rw [pUnifIndep_intHull_eq n q hq (by omega)]
  refine ⟨(iterClosure_antitone (fun _ => Set.inter_subset_left) _ (Nat.zero_le _) hx).1, ?_⟩
  exact pUnifIndep_cg_round n q hq ((q - 1) * k) Finset.univ (by simpa using hn_le_cg) x hx

/-- SA lower bound: `n - q ≤ saRank (pUnifIndep n q)`. -/
private lemma pUnifIndep_saRank_ge (n q : ℕ) (hq : 2 ≤ q) (hn : 2 * q - 1 ≤ n) :
    ((n - q : ℕ) : ℕ∞) ≤ saRank (pUnifIndep n q) := by
  classical
  set t := n - q - 1
  set r := q - 1
  set M := n - 1
  have hr_le_M : r ≤ M := by omega
  have hM_pos : 0 < M := by omega
  let y : Finset (Fin n) → ℝ := fun A =>
    if A.card ≤ r then (r.choose A.card : ℝ) / (M.choose A.card : ℝ) else 0
  -- Key: for any subset U ⊆ Fin n with |U| ≤ M and any injection e : U ↪ Fin M,
  -- y A = (M.choose r)⁻¹ * ∑_{X ∈ powersetCard r (Fin M)} 1[A.map e ⊆ X] for every A ⊆ U!
  have hy_local : ∀ (U : Finset (Fin n)) (hUM : U.card ≤ M),
      ∃ e : Fin n → Fin M, Set.InjOn e (U : Set (Fin n)) ∧
        ∀ A : Finset (Fin n), A ⊆ U →
          y A = ((M.choose r : ℝ)⁻¹) *
            ∑ X ∈ Finset.powersetCard r (Finset.univ : Finset (Fin M)),
              if A.image e ⊆ X then (1 : ℝ) else 0 := by
    intro U hUM
    -- Embed U into Fin M
    let eU : U ≃ Fin U.card := Fintype.equivFinOfCardEq (by simp)
    let e : Fin n → Fin M := fun i =>
      if hi : i ∈ U then ⟨(eU ⟨i, hi⟩).val, lt_of_lt_of_le (eU ⟨i, hi⟩).isLt hUM⟩
      else ⟨0, hM_pos⟩
    have he_inj : Set.InjOn e (U : Set (Fin n)) := by
      intro a ha b hb hab
      have ha' : a ∈ U := ha
      have hb' : b ∈ U := hb
      simp only [e, ha', hb', dite_true, Fin.mk.injEq] at hab
      have h1 : eU ⟨a, ha'⟩ = eU ⟨b, hb'⟩ := Fin.ext hab
      exact congr_arg Subtype.val (eU.injective h1)
    refine ⟨e, he_inj, fun A hAU => ?_⟩
    have hcard_img : (A.image e).card = A.card := Finset.card_image_of_injOn (he_inj.mono hAU)
    rw [Finset.sum_boole]
    by_cases hAr : A.card ≤ r
    · simp only [y, hAr, ite_true]
      -- Count |{X ∈ powersetCard r (Fin M) : A.image e ⊆ X}| = (M - A.card).choose (r - A.card)
      have hcount : ((Finset.powersetCard r (Finset.univ : Finset (Fin M))).filter
          fun X => A.image e ⊆ X).card = (M - A.card).choose (r - A.card) := by
        have hbij : ((Finset.powersetCard r (Finset.univ : Finset (Fin M))).filter
            fun X => A.image e ⊆ X).card =
            (((Finset.univ : Finset (Fin M)) \ A.image e).powersetCard (r - A.card)).card := by
          refine Finset.card_bij (fun X _ => X \ A.image e) ?_ ?_ ?_
          · intro X hX
            obtain ⟨hXpc, hAX⟩ := Finset.mem_filter.mp hX
            have hXc : X.card = r := (Finset.mem_powersetCard.mp hXpc).2
            exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl,
              by rw [Finset.card_sdiff_of_subset hAX, hXc, hcard_img]⟩
          · intro X₁ h1 X₂ h2 heq
            rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h1).2,
              ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h2).2, heq]
          · intro R hR
            obtain ⟨hRsub, hRc⟩ := Finset.mem_powersetCard.mp hR
            have hdisj : Disjoint R (A.image e) := Finset.disjoint_left.mpr fun x hx =>
              (Finset.mem_sdiff.mp (hRsub hx)).2
            refine ⟨R ∪ A.image e, ?_, Finset.union_sdiff_cancel_right hdisj⟩
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hRc, hcard_img]; omega⟩,
              Finset.subset_union_right⟩
        rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hcard_img]
      rw [hcount]
      -- Binomial identity: r.choose a * M.choose r = M.choose a * (M - a).choose (r - a)
      have hbin : r.choose A.card * M.choose r = M.choose A.card * (M - A.card).choose (r - A.card) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial hAr
        have h2 := Nat.choose_mul_factorial_mul_factorial hr_le_M
        have h3 := Nat.choose_mul_factorial_mul_factorial (hAr.trans hr_le_M)
        have hsub : M - A.card - (r - A.card) = M - r := by omega
        have h4 := Nat.choose_mul_factorial_mul_factorial (show r - A.card ≤ M - A.card by omega)
        rw [hsub] at h4
        have hpos : 0 < A.card.factorial * (r - A.card).factorial * (M - r).factorial * (M - A.card).factorial := by
          positivity
        apply Nat.eq_of_mul_eq_mul_right hpos
        calc r.choose A.card * M.choose r *
              (A.card.factorial * (r - A.card).factorial * (M - r).factorial * (M - A.card).factorial)
            = (r.choose A.card * A.card.factorial * (r - A.card).factorial) *
              (M.choose r * (M - r).factorial) * (M - A.card).factorial := by ring
          _ = r.factorial * (M.choose r * (M - r).factorial) * (M - A.card).factorial := by rw [h1]
          _ = (M.choose r * r.factorial * (M - r).factorial) * (M - A.card).factorial := by ring
          _ = M.factorial * (M - A.card).factorial := by rw [h2]
          _ = (M.choose A.card * A.card.factorial * (M - A.card).factorial) * (M - A.card).factorial := by rw [h3]
          _ = M.choose A.card * (M - A.card).factorial * (A.card.factorial * (M - A.card).factorial) := by ring
          _ = M.choose A.card * ((M - A.card).choose (r - A.card) * (r - A.card).factorial * (M - r).factorial) *
              (A.card.factorial * (M - A.card).factorial) := by rw [h4]
          _ = M.choose A.card * (M - A.card).choose (r - A.card) *
              (A.card.factorial * (r - A.card).factorial * (M - r).factorial * (M - A.card).factorial) := by ring
      have hMr_pos : (0 : ℝ) < (M.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr_le_M
      have hMa_pos : (0 : ℝ) < (M.choose A.card : ℝ) := by exact_mod_cast Nat.choose_pos (hAr.trans hr_le_M)
      have hMr_ne : (M.choose r : ℝ) ≠ 0 := ne_of_gt hMr_pos
      have hMa_ne : (M.choose A.card : ℝ) ≠ 0 := ne_of_gt hMa_pos
      field_simp
      exact_mod_cast hbin
    · simp only [y, hAr, ite_false]
      have hemp : ((Finset.powersetCard r (Finset.univ : Finset (Fin M))).filter
          fun X => A.image e ⊆ X) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro X hX hAX
        have hXc : X.card = r := (Finset.mem_powersetCard.mp hX).2
        have hle := Finset.card_le_card hAX
        rw [hcard_img, hXc] at hle; omega
      simp [hemp]
  have hy_sa : (fun i : Fin n => y {i}) ∈ saSet (pUnifIndep n q) t := by
    refine ⟨y, by simp [y], fun _ => rfl, ?_, by simp [pUnifIndep]⟩
    intro g hg I J hdisj hcard
    -- Support of g has size ≤ q (for facet g_T) or 1 (for box ineq)
    have hU_exists : ∃ U : Finset (Fin n), I ∪ J ⊆ U ∧ U.card ≤ M ∧
        (∀ s : Fin n, g.a s ≠ 0 → s ∈ U) ∧
        (∀ (e : Fin n → Fin M), Set.InjOn e (U : Set (Fin n)) →
          ∀ X ∈ Finset.powersetCard r (Finset.univ : Finset (Fin M)),
            0 ≤ g.eval (fun i => if e i ∈ X then 1 else 0)) := by
      simp only [Relaxation01.allIneqs, List.mem_append] at hg
      rcases hg with hbox | hineq
      · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false] at hbox
        obtain ⟨i₀, rfl | rfl⟩ := hbox
        · refine ⟨I ∪ J ∪ {i₀}, Finset.subset_union_left, ?_, fun s hs => ?_, fun e _ X _ => ?_⟩
          · have h1 := Finset.card_union_le (I ∪ J) {i₀}
            have h2 := Finset.card_union_le I J
            simp only [Finset.card_singleton] at h1; omega
          · simp only [AffineIneq.boxLower] at hs
            have : s = i₀ := by by_contra hne; simp [hne] at hs
            subst this; simp
          · simp only [AffineIneq.eval, AffineIneq.boxLower]
            rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ i₀) h)]
            by_cases h : e i₀ ∈ X <;> simp [h]
        · refine ⟨I ∪ J ∪ {i₀}, Finset.subset_union_left, ?_, fun s hs => ?_, fun e _ X _ => ?_⟩
          · have h1 := Finset.card_union_le (I ∪ J) {i₀}
            have h2 := Finset.card_union_le I J
            simp only [Finset.card_singleton] at h1; omega
          · simp only [AffineIneq.boxUpper] at hs
            have : s = i₀ := by by_contra hne; simp [hne] at hs
            subst this; simp
          · simp only [AffineIneq.eval, AffineIneq.boxUpper]
            rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ i₀) h)]
            by_cases h : e i₀ ∈ X <;> simp [h]
      · simp only [pUnifIndep, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard,
          Finset.subset_univ, true_and] at hineq
        obtain ⟨T, hTcard, rfl⟩ := hineq
        refine ⟨I ∪ J ∪ T, Finset.subset_union_left, ?_, fun s hs => ?_, fun e he_inj X hX => ?_⟩
        · have h1 := Finset.card_union_le (I ∪ J) T
          have h2 := Finset.card_union_le I J; omega
        · have : s ∈ T := by by_contra hnot; simp [hnot] at hs
          exact Finset.mem_union_right _ this
        · simp only [AffineIneq.eval]
          have hXc : X.card = r := (Finset.mem_powersetCard.mp hX).2
          have hsum_le : ∑ s : Fin n, (if s ∈ T then (1 : ℝ) else 0) * (if e s ∈ X then (1 : ℝ) else 0) ≤
              (r : ℝ) := by
            have h1 : ∑ s : Fin n, (if s ∈ T then (1 : ℝ) else 0) * (if e s ∈ X then (1 : ℝ) else 0) =
                ((T.filter fun s => e s ∈ X).card : ℝ) := by
              have ha : ∀ s : Fin n, (if s ∈ T then (1 : ℝ) else 0) * (if e s ∈ X then (1 : ℝ) else 0) =
                  if s ∈ T ∧ e s ∈ X then (1 : ℝ) else 0 := fun s => by
                by_cases h1 : s ∈ T <;> by_cases h2 : e s ∈ X <;> simp [h1, h2]
              simp_rw [ha, Finset.sum_boole]
              congr 2; ext s; simp
            rw [h1]
            have hcard_le : (T.filter fun s => e s ∈ X).card ≤ X.card := by
              have himg : ((T.filter fun s => e s ∈ X).image e) ⊆ X := by
                intro x hx; simp only [Finset.mem_image, Finset.mem_filter] at hx
                obtain ⟨s, ⟨_, hsX⟩, rfl⟩ := hx; exact hsX
              have hinjT : Set.InjOn e (T.filter fun s => e s ∈ X : Set (Fin n)) :=
                he_inj.mono (fun s hs => Finset.mem_union_right _ (Finset.mem_filter.mp hs).1)
              rw [← Finset.card_image_of_injOn hinjT]
              exact Finset.card_le_card himg
            rw [hXc] at hcard_le
            exact_mod_cast hcard_le
          linarith
    obtain ⟨U, hIJU, hUM, hsupp, hpoint⟩ := hU_exists
    obtain ⟨e, he_inj, he_mom⟩ := hy_local U hUM
    -- Rewrite saExpr g y I J as expectation over X ∈ powersetCard r (Fin M)
    have hsa_eq : saExpr g y I J = ((M.choose r : ℝ)⁻¹) *
        ∑ X ∈ Finset.powersetCard r (Finset.univ : Finset (Fin M)),
          (if I.image e ⊆ X then (1 : ℝ) else 0) *
          (∏ j ∈ J, (1 - if e j ∈ X then (1 : ℝ) else 0)) *
          g.eval (fun i => if e i ∈ X then 1 else 0) := by
      have hinner : ∀ K ∈ J.powerset,
          g.d * y (I ∪ K) - ∑ s : Fin n, g.a s * y (I ∪ K ∪ {s}) =
            ((M.choose r : ℝ)⁻¹) *
              ∑ X ∈ Finset.powersetCard r (Finset.univ : Finset (Fin M)),
                (if I.image e ⊆ X then (1 : ℝ) else 0) *
                (∏ j ∈ K, if e j ∈ X then (1 : ℝ) else 0) *
                g.eval (fun i => if e i ∈ X then 1 else 0) := by
        intro K hK
        have hIKU : I ∪ K ⊆ U := Finset.union_subset (Finset.subset_union_left.trans hIJU)
          ((Finset.mem_powerset.mp hK).trans (Finset.subset_union_right.trans hIJU))
        rw [he_mom (I ∪ K) hIKU]
        have hsum_s : ∑ s : Fin n, g.a s * y (I ∪ K ∪ {s}) =
            ((M.choose r : ℝ)⁻¹) * ∑ X ∈ Finset.powersetCard r (Finset.univ : Finset (Fin M)),
              (∑ s : Fin n, g.a s * (if e s ∈ X then (1 : ℝ) else 0)) *
                (if (I ∪ K).image e ⊆ X then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          trans ∑ s : Fin n, ∑ X ∈ Finset.powersetCard r (Finset.univ : Finset (Fin M)),
              ((M.choose r : ℝ)⁻¹) * (g.a s * (if e s ∈ X then (1 : ℝ) else 0)) *
                (if (I ∪ K).image e ⊆ X then (1 : ℝ) else 0)
          · refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hsa : g.a s = 0
            · simp [hsa]
            · have hsU : I ∪ K ∪ {s} ⊆ U := Finset.union_subset hIKU (Finset.singleton_subset_iff.mpr (hsupp s hsa))
              rw [he_mom (I ∪ K ∪ {s}) hsU, ← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun X _ => ?_
              simp only [Finset.image_union, Finset.image_singleton, Finset.union_subset_iff,
                Finset.singleton_subset_iff]
              by_cases h1 : (I ∪ K).image e ⊆ X <;> by_cases h2 : e s ∈ X <;> simp [h1, h2] <;> ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun X _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
        rw [hsum_s, ← mul_assoc, mul_comm g.d _, mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun X _ => ?_
        have hprodK : (if K.image e ⊆ X then (1 : ℝ) else 0) = ∏ j ∈ K, if e j ∈ X then (1 : ℝ) else 0 := by
          by_cases hKX : K.image e ⊆ X
          · rw [if_pos hKX]; symm; exact Finset.prod_eq_one fun j hj => if_pos (hKX (Finset.mem_image_of_mem e hj))
          · rw [if_neg hKX]
            obtain ⟨x, hximg, hxX⟩ := Finset.not_subset.mp hKX
            obtain ⟨j₀, hj₀K, rfl⟩ := Finset.mem_image.mp hximg
            symm; exact Finset.prod_eq_zero hj₀K (if_neg hxX)
        simp only [AffineIneq.eval, Finset.image_union, Finset.union_subset_iff, ← hprodK]
        by_cases h1 : I.image e ⊆ X <;> by_cases h2 : K.image e ⊆ X <;> simp [h1, h2] <;> ring
      unfold saExpr
      calc ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * (g.d * y (I ∪ K) - ∑ s, g.a s * y (I ∪ K ∪ {s}))
          = ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * (((M.choose r : ℝ)⁻¹) *
              ∑ X ∈ Finset.powersetCard r (Finset.univ : Finset (Fin M)),
                (if I.image e ⊆ X then (1 : ℝ) else 0) *
                (∏ j ∈ K, if e j ∈ X then (1 : ℝ) else 0) *
                g.eval (fun i => if e i ∈ X then 1 else 0)) :=
            Finset.sum_congr rfl fun K hK => by rw [hinner K hK]
        _ = ((M.choose r : ℝ)⁻¹) * ∑ X ∈ Finset.powersetCard r (Finset.univ : Finset (Fin M)),
              (if I.image e ⊆ X then (1 : ℝ) else 0) *
              (∏ j ∈ J, (1 - if e j ∈ X then (1 : ℝ) else 0)) *
              g.eval (fun i => if e i ∈ X then 1 else 0) := by
            rw [Finset.mul_sum]
            trans ∑ K ∈ J.powerset, ∑ X ∈ Finset.powersetCard r (Finset.univ : Finset (Fin M)),
                ((M.choose r : ℝ)⁻¹) *
                  ((if I.image e ⊆ X then (1 : ℝ) else 0) *
                   ((-1 : ℝ) ^ K.card * ∏ j ∈ K, if e j ∈ X then (1 : ℝ) else 0) *
                   g.eval (fun i => if e i ∈ X then 1 else 0))
            · refine Finset.sum_congr rfl fun K _ => ?_
              rw [← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun X _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun X _ => ?_
              have hprod : ∏ j ∈ J, (1 - if e j ∈ X then (1 : ℝ) else 0) =
                  ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * ∏ j ∈ K, if e j ∈ X then (1 : ℝ) else 0 := by
                have h1 := Finset.prod_add (fun j => -(if e j ∈ X then (1 : ℝ) else 0)) (fun _ : Fin n => (1 : ℝ)) J
                have hsub : ∏ j ∈ J, (1 - if e j ∈ X then (1 : ℝ) else 0) =
                    ∏ j ∈ J, (-(if e j ∈ X then (1 : ℝ) else 0) + 1) :=
                  Finset.prod_congr rfl fun j _ => by ring
                rw [hsub, h1]
                refine Finset.sum_congr rfl fun K _ => by simp [Finset.prod_neg]
              rw [hprod, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [hsa_eq]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun X hX => ?_)
    have h1 : 0 ≤ (if I.image e ⊆ X then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h2 : 0 ≤ ∏ j ∈ J, (1 - if e j ∈ X then (1 : ℝ) else 0) :=
      Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg h1 h2) (hpoint e he_inj X hX)
  have hy_not : (fun i : Fin n => y {i}) ∉ (pUnifIndep n q).intHull := by
    rw [pUnifIndep_intHull_eq n q hq (by omega)]
    intro ⟨_, hsum⟩
    have hr1 : 1 ≤ r := by omega
    simp only [y, Finset.card_singleton, hr1, ite_true, Nat.choose_one_right, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hMn : (M : ℝ) < (n : ℝ) := by exact_mod_cast (show M < n by omega)
    have hgt : (r : ℝ) < (n : ℝ) * ((r : ℝ) / (M : ℝ)) := by
      rw [mul_div_assoc', lt_div_iff₀ hM_posR]; nlinarith
    linarith
  have h := le_hierarchyRank_of_mem_not_mem
    (H := fun t => saSet (pUnifIndep n q) t) (target := (pUnifIndep n q).intHull)
    (saSet_antitone _) hy_sa hy_not
  have heq : t + 1 = n - q := by omega
  rw [heq] at h; exact h

/-- Exact CG lower bound for `q = 2` (`fracClique n = pUnifIndep n 2`):
`⌈log₂(n - 1)⌉ ≤ cgRank (pUnifIndep n 2)` for every `n ≥ 3`, via `D(s) := conv({0, e_i} ∪ [0, 1/s]^n)`
with `D(2s - 1) ⊆ CG(D(s))` (`s_t = 2^t + 1`). -/
private lemma fracClique_cgRank_ge (n : ℕ) (hn : 3 ≤ n) :
    (Nat.ceil (Real.logb 2 ((n - 1 : ℕ) : ℝ)) : ℕ∞) ≤ cgRank (pUnifIndep n 2) := by
  classical
  let basisSet : Set (Fin n → ℝ) := {0} ∪ Set.range (fun i : Fin n => Pi.single i (1 : ℝ))
  let boxS : ℕ → Set (Fin n → ℝ) := fun s => {x : Fin n → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1 / (s : ℝ)}
  let D : ℕ → Set (Fin n → ℝ) := fun s => convexHull ℝ (basisSet ∪ boxS s)
  have hcg_conv : ∀ A : Set (Fin n → ℝ), Convex ℝ A → Convex ℝ (cgClosure A) := by
    intro A hA x hx y hy a b ha hb hab
    refine ⟨hA hx.1 hy.1 ha hb hab, fun c b₀ hb₀ => ?_⟩
    have hx' := hx.2 c b₀ hb₀
    have hy' := hy.2 c b₀ hb₀
    have hsum : ∑ i : Fin n, (c i : ℝ) * (a • x + b • y) i =
        a * ∑ i : Fin n, (c i : ℝ) * x i + b * ∑ i : Fin n, (c i : ℝ) * y i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    have ha1 := mul_le_mul_of_nonneg_left hx' ha
    have hb1 := mul_le_mul_of_nonneg_left hy' hb
    have h1 : a * (⌊b₀⌋ : ℝ) + b * (⌊b₀⌋ : ℝ) = (⌊b₀⌋ : ℝ) := by rw [← add_mul, hab, one_mul]
    linarith
  have hD0 : D 2 ⊆ (pUnifIndep n 2).polytope := by
    refine convexHull_min ?_ (polytope_convex _)
    rintro x ((rfl | ⟨i₀, rfl⟩) | hbox)
    · refine ⟨fun i => by simp, fun g hg => ?_, by simp [pUnifIndep]⟩
      simp only [pUnifIndep, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard] at hg
      obtain ⟨T, _, rfl⟩ := hg
      simp [AffineIneq.eval]
    · refine ⟨fun i => by by_cases h : i = i₀ <;> simp [h], fun g hg => ?_, by simp [pUnifIndep]⟩
      simp only [pUnifIndep, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard] at hg
      obtain ⟨T, _, rfl⟩ := hg
      simp only [AffineIneq.eval, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hiT : i₀ ∈ T <;> simp [hiT]
    · refine ⟨fun i => ⟨(hbox i).1, (hbox i).2.trans (by norm_num)⟩, fun g hg => ?_, by simp [pUnifIndep]⟩
      simp only [pUnifIndep, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard] at hg
      obtain ⟨T, ⟨_, hTc⟩, rfl⟩ := hg
      simp only [AffineIneq.eval, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      have hle : ∑ i ∈ T, x i ≤ (T.card : ℝ) * (1 / ((2 : ℕ) : ℝ)) :=
        (Finset.sum_le_sum fun i _ => (hbox i).2).trans (by simp)
      rw [hTc] at hle
      norm_num at hle ⊢
      linarith
  have hD_step : ∀ s : ℕ, 2 ≤ s → D (2 * s - 1) ⊆ cgClosure (D s) := by
    intro s hs
    refine convexHull_min ?_ (hcg_conv (D s) (convex_convexHull ℝ _))
    rintro x (hbas | hbox)
    · -- x ∈ basisSet is an integer vector in D s
      have hxD : x ∈ D s := subset_convexHull ℝ _ (Or.inl hbas)
      refine ⟨hxD, fun c b hb => ?_⟩
      have hxb : ∑ i : Fin n, (c i : ℝ) * x i ≤ b := hb x hxD
      rcases hbas with rfl | ⟨i₀, rfl⟩
      · have h0b : (0 : ℝ) ≤ b := by simpa using hxb
        have hfl : (0 : ℤ) ≤ ⌊b⌋ := Int.floor_nonneg.mpr h0b
        have hflR : (0 : ℝ) ≤ (⌊b⌋ : ℝ) := by exact_mod_cast hfl
        simpa using hflR
      · have hcb : (c i₀ : ℝ) ≤ b := by
          simpa [Pi.single_apply, mul_ite, Finset.sum_ite_eq'] using hxb
        have hfl : c i₀ ≤ ⌊b⌋ := Int.le_floor.mpr hcb
        have hflR : (c i₀ : ℝ) ≤ (⌊b⌋ : ℝ) := by exact_mod_cast hfl
        simpa [Pi.single_apply, mul_ite, Finset.sum_ite_eq'] using hflR
    · -- x ∈ boxS (2s - 1)
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      have h2s_pos : (0 : ℝ) < ((2 * s - 1 : ℕ) : ℝ) := by
        have : 1 ≤ 2 * s - 1 := by omega
        positivity
      have hinv_le : 1 / ((2 * s - 1 : ℕ) : ℝ) ≤ 1 / (s : ℝ) :=
        one_div_le_one_div_of_le hs_pos (by exact_mod_cast (show s ≤ 2 * s - 1 by omega))
      have hxD : x ∈ D s := subset_convexHull ℝ _ (Or.inr fun i => ⟨(hbox i).1, (hbox i).2.trans hinv_le⟩)
      refine ⟨hxD, fun c b hb => ?_⟩
      set Ppos := Finset.univ.filter fun i : Fin n => (0 : ℤ) < c i
      set Spos : ℤ := ∑ i ∈ Ppos, c i
      have hSpos_nn : 0 ≤ Spos := Finset.sum_nonneg fun i hi => le_of_lt (Finset.mem_filter.mp hi).2
      have hcx_le : ∑ i : Fin n, (c i : ℝ) * x i ≤ (Spos : ℝ) / ((2 * s - 1 : ℕ) : ℝ) := by
        calc ∑ i : Fin n, (c i : ℝ) * x i
            ≤ ∑ i : Fin n, if i ∈ Ppos then (c i : ℝ) * (1 / ((2 * s - 1 : ℕ) : ℝ)) else 0 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hi : i ∈ Ppos
              · simp only [hi, ite_true]
                have hci : (0 : ℝ) ≤ (c i : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_filter.mp hi).2
                exact mul_le_mul_of_nonneg_left (hbox i).2 hci
              · simp only [hi, ite_false]
                have hci : c i ≤ 0 := by
                  simp only [Ppos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
                  exact hi
                have hciR : (c i : ℝ) ≤ 0 := by exact_mod_cast hci
                exact mul_nonpos_of_nonpos_of_nonneg hciR (hbox i).1
          _ = (Spos : ℝ) / ((2 * s - 1 : ℕ) : ℝ) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, div_eq_mul_inv]
              simp only [Spos, Int.cast_sum, one_div]
              ring
      by_cases hS0 : Spos = 0
      · have h0D : (0 : Fin n → ℝ) ∈ D s := subset_convexHull ℝ _ (Or.inl (Or.inl rfl))
        have h0b : (0 : ℝ) ≤ b := by simpa using hb 0 h0D
        have hflR : (0 : ℝ) ≤ (⌊b⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0b
        rw [hS0, Int.cast_zero, zero_div] at hcx_le
        linarith
      · have hS1 : 1 ≤ Spos := by omega
        have hPne : Ppos.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have : Spos = 0 := by simp [Spos, hemp]
          omega
        obtain ⟨i₀, hi₀⟩ := hPne
        have hci₀ : (1 : ℤ) ≤ c i₀ := by have := (Finset.mem_filter.mp hi₀).2; omega
        have heD : Pi.single i₀ (1 : ℝ) ∈ D s := subset_convexHull ℝ _ (Or.inl (Or.inr ⟨i₀, rfl⟩))
        have h1b : (1 : ℝ) ≤ b := by
          have := hb _ heD
          simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true] at this
          have h1R : (1 : ℝ) ≤ (c i₀ : ℝ) := by exact_mod_cast hci₀
          linarith
        have hm1 : (1 : ℤ) ≤ ⌊b⌋ := Int.le_floor.mpr (by simpa using h1b)
        -- Evaluate on v_pos = (1/s) on Ppos, 0 outside
        let vpos : Fin n → ℝ := fun i => if i ∈ Ppos then 1 / (s : ℝ) else 0
        have hvD : vpos ∈ D s := subset_convexHull ℝ _ (Or.inr fun i => by
          by_cases hi : i ∈ Ppos <;> simp only [vpos, hi, ite_true, ite_false]
          · exact ⟨by positivity, le_rfl⟩
          · exact ⟨le_rfl, by positivity⟩)
        have hvb : (Spos : ℝ) / (s : ℝ) ≤ b := by
          have h := hb vpos hvD
          have heq : ∑ i : Fin n, (c i : ℝ) * vpos i = (Spos : ℝ) / (s : ℝ) := by
            have h1 : ∀ i : Fin n, (c i : ℝ) * vpos i =
                if i ∈ Ppos then (c i : ℝ) * (1 / (s : ℝ)) else 0 := fun i => by
              by_cases hi : i ∈ Ppos <;> simp [vpos, hi]
            simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, div_eq_mul_inv]
            simp only [Spos, Int.cast_sum, one_div]
            ring
          rwa [heq] at h
        have hlt_b : b < (⌊b⌋ : ℝ) + 1 := Int.lt_floor_add_one b
        have hlt_S : (Spos : ℝ) < (s : ℝ) * ((⌊b⌋ : ℝ) + 1) := by
          have : (Spos : ℝ) / (s : ℝ) < (⌊b⌋ : ℝ) + 1 := lt_of_le_of_lt hvb hlt_b
          rwa [div_lt_iff₀ hs_pos, mul_comm] at this
        have hlt_SZ : Spos < (s : ℤ) * (⌊b⌋ + 1) := by
          have : ((Spos : ℤ) : ℝ) < (((s : ℤ) * (⌊b⌋ + 1) : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        -- Integer arithmetic: Spos ≤ s*(m+1) - 1 ≤ (2s - 1)*m since (s - 1)*(m - 1) ≥ 0
        have hSZ_le : Spos ≤ ((2 * s - 1 : ℕ) : ℤ) * ⌊b⌋ := by
          have h2sZ : ((2 * s - 1 : ℕ) : ℤ) = 2 * (s : ℤ) - 1 := by omega
          rw [h2sZ]
          nlinarith
        have hSR_le : (Spos : ℝ) ≤ ((2 * s - 1 : ℕ) : ℝ) * (⌊b⌋ : ℝ) := by exact_mod_cast hSZ_le
        have hdiv_le : (Spos : ℝ) / ((2 * s - 1 : ℕ) : ℝ) ≤ (⌊b⌋ : ℝ) := by
          rw [div_le_iff₀ h2s_pos, mul_comm]; exact hSR_le
        exact hcx_le.trans hdiv_le
  -- Induction: D (2^t + 1) ⊆ iterClosure cgClosure t (pUnifIndep n 2).polytope
  have hD_iter : ∀ t : ℕ, D (2 ^ t + 1) ⊆ iterClosure cgClosure t (pUnifIndep n 2).polytope := by
    intro t
    induction t with
    | zero => exact hD0
    | succ t ih =>
      have hstep_s : 2 * (2 ^ t + 1) - 1 = 2 ^ (t + 1) + 1 := by
        have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
        rw [pow_succ]; omega
      have hge2 : 2 ≤ 2 ^ t + 1 := by
        have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
        omega
      rw [← hstep_s]
      exact (hD_step (2 ^ t + 1) hge2).trans (cgClosure_mono ih)
  set L : ℕ := Nat.ceil (Real.logb 2 ((n - 1 : ℕ) : ℝ))
  have hnm1_ge2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((n - 1 : ℕ) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hnm1_ge2
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have hle : Real.logb 2 ((n - 1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at hle
    linarith
  have hLm1_lt : ((L - 1 : ℕ) : ℝ) < Real.logb 2 ((n - 1 : ℕ) : ℝ) := by
    by_contra hge
    push Not at hge
    have hle : L ≤ L - 1 := Nat.ceil_le.mpr hge
    omega
  have hpow_lt : ((2 ^ (L - 1) : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have h1 := (Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)).mp hLm1_lt
    simpa [Real.rpow_natCast] using h1
  have hpow_ltN : 2 ^ (L - 1) < n - 1 := by exact_mod_cast hpow_lt
  have hs_lt_n : 2 ^ (L - 1) + 1 < n := by omega
  let xstar : Fin n → ℝ := fun _ => 1 / ((2 ^ (L - 1) + 1 : ℕ) : ℝ)
  have hxstar_mem : xstar ∈ iterClosure cgClosure (L - 1) (pUnifIndep n 2).polytope :=
    hD_iter (L - 1) (subset_convexHull ℝ _ (Or.inr fun _ => ⟨by positivity, le_rfl⟩))
  have hxstar_not : xstar ∉ (pUnifIndep n 2).intHull := by
    rw [pUnifIndep_intHull_eq n 2 le_rfl (by omega)]
    intro ⟨_, hsum⟩
    simp only [xstar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hs_pos : (0 : ℝ) < ((2 ^ (L - 1) + 1 : ℕ) : ℝ) := by positivity
    have hs_lt_R : ((2 ^ (L - 1) + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hs_lt_n
    have hgt : (1 : ℝ) < (n : ℝ) * (1 / ((2 ^ (L - 1) + 1 : ℕ) : ℝ)) := by
      rw [mul_one_div, one_lt_div hs_pos]; exact hs_lt_R
    have h21 : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h21] at hsum
    linarith
  have h := le_hierarchyRank_of_mem_not_mem
    (H := fun t => iterClosure cgClosure t (pUnifIndep n 2).polytope)
    (target := (pUnifIndep n 2).intHull)
    (iterClosure_antitone (fun _ => Set.inter_subset_left) _)
    hxstar_mem hxstar_not
  rw [Nat.sub_add_cancel hL1] at h
  exact h

/-- Complete proof of Claim `C23` (`thm_multi_tier_a`). -/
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
  intro P
  have hint := pUnifIndep_intHull_eq n q hq (by omega)
  have hlsp_le : lsPlusRank P ≤ ((q - 1 : ℕ) : ℕ∞) := by
    apply hierarchyRank_le_of_eq
    apply Set.Subset.antisymm _ (intHull_subset_lsPlusClosure P (q - 1))
    intro x hx
    rw [hint]
    exact ⟨(iterClosure_antitone (fun _ _ h => h.1) P.polytope (Nat.zero_le _) hx).1,
           pUnifIndep_lsPlus_sum_le q hq n x hx⟩
  have hlsp_ge := pUnifIndep_lsPlusRank_ge n q hq hn
  have hcg_le := pUnifIndep_cgRank_le n q hq hn
  have hcg_q2 : q = 2 → cgRank P = (Nat.ceil (Real.logb 2 ((n - 1 : ℕ) : ℝ)) : ℕ∞) := by
    intro hq2
    subst hq2
    have hle : cgRank (pUnifIndep n 2) ≤ (Nat.ceil (Real.logb 2 ((n - 1 : ℕ) : ℝ)) : ℕ∞) := by
      simpa using hcg_le
    exact le_antisymm hle (fracClique_cgRank_ge n (by omega))
  have hsa_ge := pUnifIndep_saRank_ge n q hq hn
  have hls_ge := hsa_ge.trans (saRank_le_lsRank P)
  have hbcc_ge := hls_ge.trans (lsRank_le_bccRank P)
  exact ⟨hint, lasRank_le_lsPlusRank P, le_antisymm hlsp_le hlsp_ge,
         pUnifIndep_splitRank_ge n q hq hn, splitRank_le_cgRank P,
         hcg_le, hcg_q2, hsa_ge, hls_ge, hbcc_ge⟩

/-! ### Part 4: Two-inequality cardinality-disjunction switch `Q^{card}_{n, 1}` (`C24`, `thm_multi_tier_b`) -/

lemma qCardSwitch_intHull_eq (n : ℕ) :
    (qCardSwitch n).intHull =
      {x : Fin (n + 1) → ℝ | x ∈ unitCube (n + 1) ∧ ∑ i : Fin n, x i.succ ≤ 1} := by
  set T : Set (Fin (n + 1) → ℝ) := {x | x ∈ unitCube (n + 1) ∧ ∑ i : Fin n, x i.succ ≤ 1}
  have hTconv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ⟨by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [(hx.1 i).1, (hy.1 i).1],
      by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [(hx.1 i).2, (hy.1 i).2]⟩, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]
  have hpts : (qCardSwitch n).intPoints = {x | x ∈ binaryCube (n + 1) ∧ ∑ i : Fin n, x i.succ ≤ 1} := by
    ext x
    simp only [Relaxation01.intPoints, Relaxation01.polytope, qCardSwitch, Set.mem_inter_iff,
      Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, IsEmpty.forall_iff, implies_true,
      and_true]
    constructor
    · intro ⟨⟨_, hineq⟩, hbin⟩
      refine ⟨hbin, ?_⟩
      have h1 := hineq _ (Or.inl rfl)
      have h2 := hineq _ (Or.inr rfl)
      simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul] at h1 h2
      rcases hbin 0 with h0 | h0 <;> rw [h0] at h1 h2 <;> linarith
    · intro ⟨hbin, hsum⟩
      refine ⟨⟨fun i => by rcases hbin i with h | h <;> simp [h], ?_⟩, hbin⟩
      rintro g (rfl | rfl)
      · simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
        have hx0 : 0 ≤ x 0 := by rcases hbin 0 with h | h <;> simp [h]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      · simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
        have hx0 : x 0 ≤ 1 := by rcases hbin 0 with h | h <;> simp [h]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
  unfold Relaxation01.intHull
  rw [hpts]
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ hTconv
    rintro x ⟨hbin, hsum⟩
    exact ⟨fun i => by rcases hbin i with h | h <;> simp [h], hsum⟩
  intro x ⟨hcube, hsum⟩
  -- x = (1 - x 0) • Fin.cons 0 x' + x 0 • Fin.cons 1 x', where x' ∈ convexHull {z ∈ binaryCube n | ∑ z ≤ 1}
  let x' : Fin n → ℝ := fun i => x i.succ
  have hx'_mem : x' ∈ convexHull ℝ {z : Fin n → ℝ | z ∈ binaryCube n ∧ ∑ i : Fin n, z i ≤ ((1 : ℕ) : ℝ)} := by
    rw [convexHull_binary_card_le n 1]
    exact ⟨fun i => hcube i.succ, by simpa using hsum⟩
  have hlift : ∀ b : ℝ, (b = 0 ∨ b = 1) →
      Fin.cons b x' ∈ convexHull ℝ {z : Fin (n + 1) → ℝ | z ∈ binaryCube (n + 1) ∧ ∑ i : Fin n, z i.succ ≤ 1} := by
    intro b hb
    let fAff : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n + 1) → ℝ) :=
      { toFun := fun u => Fin.cons b u
        linear := { toFun := fun u => Fin.cons 0 u,
                    map_add' := fun u v => by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp,
                    map_smul' := fun c u => by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp }
        map_vadd' := fun p v => by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp }
    have himg : fAff x' ∈ fAff '' convexHull ℝ {z : Fin n → ℝ | z ∈ binaryCube n ∧ ∑ i : Fin n, z i ≤ ((1 : ℕ) : ℝ)} :=
      ⟨x', hx'_mem, rfl⟩
    rw [AffineMap.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨z, ⟨hzbin, hzsum⟩, rfl⟩
    refine ⟨fun i => Fin.cases hb hzbin i, ?_⟩
    simpa [fAff] using hzsum
  have hcomb : x = (1 - x 0) • Fin.cons 0 x' + (x 0) • Fin.cons 1 x' := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp [Pi.add_apply, Pi.smul_apply]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ, x']; ring
  rw [hcomb]
  exact convex_convexHull ℝ _ (hlift 0 (Or.inl rfl)) (hlift 1 (Or.inr rfl))
    (by linarith [(hcube 0).2]) (hcube 0).1 (by ring)

/-- Complete proof of Claim `C24` (`thm_multi_tier_b`). -/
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
  classical
  intro Q
  have hcnt : Q.nonBoxFacetCount = 2 := rfl
  have hint := qCardSwitch_intHull_eq n
  -- Point (1/2, 1, ..., 1) ∈ Q.polytope \ Q.intHull gives rank ≥ 1 for all hierarchies!
  let xstar : Fin (n + 1) → ℝ := Fin.cons ((1 : ℝ) / 2) (fun _ => 1)
  have hxstar_poly : xstar ∈ Q.polytope := by
    refine ⟨fun i => Fin.cases (by simp [xstar]; norm_num) (fun _ => by simp [xstar]) i,
      ?_, by simp [Q, qCardSwitch]⟩
    intro g hg
    simp only [Q, qCardSwitch, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, xstar]
      ring_nf; norm_num
    · simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, xstar]
      ring_nf; norm_num
  have hxstar_not : xstar ∉ Q.intHull := by
    rw [hint]
    intro ⟨_, hsum⟩
    simp only [xstar, Fin.cons_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsum
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  -- Rank ≥ 1 for lasSet (hence for all 7 hierarchies via monotonicity!)
  have hxstar_las0 : xstar ∈ lasSet Q 0 := by
    -- Explicit product moments y A := ∏ i ∈ A, xstar i
    let y : Finset (Fin (n + 1)) → ℝ := fun A => ∏ i ∈ A, xstar i
    have h01 : ∀ i, 0 ≤ xstar i ∧ xstar i ≤ 1 := hxstar_poly.1
    refine ⟨y, by simp [y], fun i => by simp [y], ?_, ?_, by simp [Q, qCardSwitch]⟩
    · -- M_1(y) = v vᵀ + diag(0, x_i(1 - x_i)) ⪰ 0
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext I J; simp [momentMatrix, Finset.union_comm], fun v => ?_⟩
      -- Every nonempty I : SubsetsLe (n+1) 1 is a singleton {i}
      let p : Option (Fin (n + 1)) → ℝ := fun a => match a with | none => 1 | some i => xstar i
      have hentry : ∀ I J : SubsetsLe (n + 1) 1, momentMatrix (n + 1) 0 y I J =
          y I.val * y J.val + ∑ i : Fin (n + 1), if I.val = {i} ∧ J.val = {i} then xstar i * (1 - xstar i) else 0 := by
        intro I J
        have hI : I.val = ∅ ∨ ∃ i, I.val = {i} := by
          have := I.property
          by_cases h0 : I.val.card = 0
          · left; exact Finset.card_eq_zero.mp h0
          · right; exact Finset.card_eq_one.mp (by omega)
        have hJ : J.val = ∅ ∨ ∃ j, J.val = {j} := by
          have := J.property
          by_cases h0 : J.val.card = 0
          · left; exact Finset.card_eq_zero.mp h0
          · right; exact Finset.card_eq_one.mp (by omega)
        rcases hI with hI0 | ⟨i, hIi⟩ <;> rcases hJ with hJ0 | ⟨j, hJj⟩
        · simp [momentMatrix, y, hI0, hJ0, (Finset.empty_ne_singleton _)]
        · simp [momentMatrix, y, hI0, hJj, (Finset.empty_ne_singleton _)]
        · simp [momentMatrix, y, hIi, hJ0, (Finset.empty_ne_singleton _)]
        · by_cases hij : i = j
          · subst hij
            simp only [momentMatrix, y, hIi, hJj, Finset.union_idempotent, Finset.prod_singleton,
              and_self, Finset.singleton_inj]
            rw [Finset.sum_eq_single i]
            · simp; ring
            · intro a _ hai; simp [Ne.symm hai]
            · intro h; exact absurd (Finset.mem_univ i) h
          · simp only [momentMatrix, y, hIi, hJj, Finset.prod_singleton]
            have hpair : ({i} : Finset (Fin (n + 1))) ∪ {j} = {i, j} := rfl
            rw [hpair, Finset.prod_pair hij]
            have h0 : ∑ a : Fin (n + 1), (if ({i} : Finset _) = {a} ∧ ({j} : Finset _) = {a} then xstar a * (1 - xstar a) else 0) = 0 := by
              refine Finset.sum_eq_zero fun a _ => ?_
              simp only [Finset.singleton_inj]
              have : ¬ (i = a ∧ j = a) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
              simp [this]
            rw [h0, add_zero]
      have hquad : star v ⬝ᵥ (momentMatrix (n + 1) 0 y).mulVec v =
          (∑ I : SubsetsLe (n + 1) 1, v I * y I.val) ^ 2 +
          ∑ i : Fin (n + 1), xstar i * (1 - xstar i) * (v ⟨{i}, by simp⟩) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, hentry, add_mul, Finset.sum_add_distrib,
          mul_add]
        congr 1
        · rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by ring
        · trans ∑ I : SubsetsLe (n + 1) 1, ∑ J : SubsetsLe (n + 1) 1, ∑ i : Fin (n + 1),
              if I.val = {i} ∧ J.val = {i} then xstar i * (1 - xstar i) * (v I * v J) else 0
          · refine Finset.sum_congr rfl fun I _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          · trans ∑ i : Fin (n + 1), ∑ I : SubsetsLe (n + 1) 1, ∑ J : SubsetsLe (n + 1) 1,
                if I.val = {i} ∧ J.val = {i} then xstar i * (1 - xstar i) * (v I * v J) else 0
            · trans ∑ I : SubsetsLe (n + 1) 1, ∑ i : Fin (n + 1), ∑ J : SubsetsLe (n + 1) 1,
                  if I.val = {i} ∧ J.val = {i} then xstar i * (1 - xstar i) * (v I * v J) else 0
              · exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
              · rw [Finset.sum_comm]
            · refine Finset.sum_congr rfl fun i _ => ?_
              let si : SubsetsLe (n + 1) 1 := ⟨{i}, by simp⟩
              rw [Finset.sum_eq_single si]
              · rw [Finset.sum_eq_single si]
                · simp [si, sq]
                · intro J _ hJ; simp [show J.val ≠ {i} from fun h => hJ (Subtype.ext h)]
                · intro h; exact absurd (Finset.mem_univ si) h
              · intro I _ hI
                refine Finset.sum_eq_zero fun J _ => by simp [show I.val ≠ {i} from fun h => hI (Subtype.ext h)]
              · intro h; exact absurd (Finset.mem_univ si) h
      rw [hquad]
      exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (h01 i).1 (by linarith [(h01 i).2])) (sq_nonneg _))
    · intro g hg
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext I J; simp [localizingMatrix, Finset.union_comm], fun v => ?_⟩
      let z0 : SubsetsLe (n + 1) 0 := ⟨∅, le_rfl⟩
      have huniq : ∀ I : SubsetsLe (n + 1) 0, I = z0 := fun I => Subtype.ext (Finset.card_eq_zero.mp (Nat.le_zero.mp I.property))
      have hq : star v ⬝ᵥ (localizingMatrix 0 g y).mulVec v = g.eval xstar * (v z0) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, star_trivial]
        rw [Finset.sum_eq_single z0 (fun I _ hI => absurd (huniq I) hI) (fun h => absurd (Finset.mem_univ z0) h)]
        rw [Finset.sum_eq_single z0 (fun J _ hJ => absurd (huniq J) hJ) (fun h => absurd (Finset.mem_univ z0) h)]
        simp only [localizingMatrix, z0, Finset.union_empty, y, Finset.prod_empty, Finset.empty_union,
          Finset.prod_singleton, AffineIneq.eval]
        ring
      rw [hq]
      refine mul_nonneg ?_ (sq_nonneg _)
      simp only [Relaxation01.allIneqs, List.mem_append] at hg
      rcases hg with hbox | hineq
      · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false] at hbox
        obtain ⟨i, rfl | rfl⟩ := hbox
        · simp [AffineIneq.eval, AffineIneq.boxLower, (h01 i).1]
        · simp [AffineIneq.eval, AffineIneq.boxUpper]; linarith [(h01 i).2]
      · exact hxstar_poly.2.1 g hineq
  have hlas_ge1 : (1 : ℕ∞) ≤ lasRank Q :=
    le_hierarchyRank_of_mem_not_mem (H := fun t => lasSet Q t) (target := Q.intHull)
      (lasSet_antitone Q) hxstar_las0 hxstar_not
  have hsc_ge1 : (1 : ℕ∞) ≤ splitRank Q :=
    le_hierarchyRank_of_mem_not_mem (H := fun t => iterClosure splitClosure t Q.polytope) (target := Q.intHull)
      (iterClosure_antitone (fun _ => Set.inter_subset_left) _)
      hxstar_poly hxstar_not
  have hsa_ge1 : (1 : ℕ∞) ≤ saRank Q := by
    have hxstar_sa0 : xstar ∈ saSet Q 0 :=
      ⟨fun A => ∏ i ∈ A, xstar i, by simp, fun i => by simp, fun g hg I J _ hcard => by
        have hI : I = ∅ := Finset.card_eq_zero.mp (by omega)
        have hJ : J = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hI; subst hJ
        simp only [saExpr, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
          one_mul, Finset.empty_union, Finset.prod_empty, mul_one, Finset.prod_singleton]
        change 0 ≤ g.eval xstar
        simp only [Relaxation01.allIneqs, List.mem_append] at hg
        rcases hg with hbox | hineq
        · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
            List.mem_cons, List.not_mem_nil, or_false] at hbox
          obtain ⟨i, rfl | rfl⟩ := hbox
          · simp [AffineIneq.eval, AffineIneq.boxLower, (hxstar_poly.1 i).1]
          · simp [AffineIneq.eval, AffineIneq.boxUpper]; linarith [(hxstar_poly.1 i).2]
        · exact hxstar_poly.2.1 g hineq, by simp [Q, qCardSwitch]⟩
    exact le_hierarchyRank_of_mem_not_mem (H := fun t => saSet Q t) (target := Q.intHull)
      (saSet_antitone Q) hxstar_sa0 hxstar_not
  -- BCC ≤ 1 (and Split ≤ 1): branching on x 0 ∈ {0, 1} forces ∑ x_i ≤ 1!
  have hbcc_le1 : bccRank Q ≤ 1 := by
    apply hierarchyRank_le_of_eq
    apply Set.Subset.antisymm _ (intHull_subset_bccClosure Q 1)
    intro x hx
    have h0 := Set.mem_iInter.mp hx.2 0
    have hconv_int : Convex ℝ Q.intHull := convex_convexHull ℝ _
    refine convexHull_min ?_ hconv_int h0
    rintro y (⟨hyQ, hy0⟩ | ⟨hyQ, hy1⟩)
    · have hy0' : y 0 = 0 := hy0
      rw [hint]; refine ⟨hyQ.1, ?_⟩
      have h1 := hyQ.2.1 { d := 1, a := Fin.cons (-2 * (n : ℝ)) (fun _ => 1) } (by simp [Q, qCardSwitch])
      simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, hy0'] at h1
      linarith
    · have hy1' : y 0 = 1 := hy1
      rw [hint]; refine ⟨hyQ.1, ?_⟩
      have h2 := hyQ.2.1 { d := 1 + 2 * (n : ℝ), a := Fin.cons (2 * (n : ℝ)) (fun _ => 1) } (by simp [Q, qCardSwitch])
      simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, hy1'] at h2
      linarith
  have hsc_le1 : splitRank Q ≤ 1 := by
    apply hierarchyRank_le_of_eq
    apply Set.Subset.antisymm _ (intHull_subset_splitClosure Q 1)
    have hsub := splitClosure_subset_bccClosure (fun x (hx : x ∈ Q.polytope) => hx.1)
    intro x hx
    have hx_bcc := hsub hx
    have h0 := Set.mem_iInter.mp hx_bcc.2 0
    refine convexHull_min ?_ (convex_convexHull ℝ _) h0
    rintro y (⟨hyQ, hy0⟩ | ⟨hyQ, hy1⟩)
    · have hy0' : y 0 = 0 := hy0
      change y ∈ Q.intHull; rw [hint]; refine ⟨hyQ.1, ?_⟩
      have h1 := hyQ.2.1 { d := 1, a := Fin.cons (-2 * (n : ℝ)) (fun _ => 1) } (by simp [Q, qCardSwitch])
      simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, hy0'] at h1
      linarith
    · have hy1' : y 0 = 1 := hy1
      change y ∈ Q.intHull; rw [hint]; refine ⟨hyQ.1, ?_⟩
      have h2 := hyQ.2.1 { d := 1 + 2 * (n : ℝ), a := Fin.cons (2 * (n : ℝ)) (fun _ => 1) } (by simp [Q, qCardSwitch])
      simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, hy1'] at h2
      linarith
  have hls_le1 : lsRank Q ≤ 1 := (lsRank_le_bccRank Q).trans hbcc_le1
  have hlsp_le1 : lsPlusRank Q ≤ 1 := (lsPlusRank_le_lsRank Q).trans hls_le1
  have hsa_le1 : saRank Q ≤ 1 := (saRank_le_lsRank Q).trans hls_le1
  have hlas_le1 : lasRank Q ≤ 1 := (lasRank_le_lsPlusRank Q).trans hlsp_le1
  -- CG lower bound: ⌈log₂ n⌉ ≤ cgRank Q via P_t = conv({0,1} × Δ_n ∪ {1/2} × [0, 2^{-t}]^n)
  have hcg_ge : (Nat.ceil (Real.logb 2 (n : ℝ)) : ℕ∞) ≤ cgRank Q := by
    let Pset : ℕ → Set (Fin (n + 1) → ℝ) := fun t =>
      convexHull ℝ ({x | (x 0 = 0 ∨ x 0 = 1) ∧ (∀ i : Fin n, 0 ≤ x i.succ) ∧ ∑ i : Fin n, x i.succ ≤ 1} ∪
                    {x | x 0 = (1 : ℝ) / 2 ∧ ∀ i : Fin n, 0 ≤ x i.succ ∧ x i.succ ≤ (2 : ℝ)⁻¹ ^ t})
    have hP0 : Pset 0 ⊆ Q.polytope := by
      apply convexHull_min _ (polytope_convex Q)
      rintro x (⟨hx0, hxnn, hsum⟩ | ⟨hx0, hxb⟩)
      · refine ⟨fun i => Fin.cases (by rcases hx0 with h | h <;> simp [h])
          (fun j => ⟨hxnn j, by
            have hle : x j.succ ≤ ∑ i : Fin n, x i.succ := Finset.single_le_sum (fun i _ => hxnn i) (Finset.mem_univ j)
            linarith⟩) i, ?_, by simp [Q, qCardSwitch]⟩
        intro g hg
        simp only [Q, qCardSwitch, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          rcases hx0 with h | h <;> rw [h] <;> linarith
        · simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          rcases hx0 with h | h <;> rw [h] <;> linarith
      · refine ⟨fun i => Fin.cases (by rw [hx0]; constructor <;> norm_num)
          (fun j => by simpa using hxb j) i, ?_, by simp [Q, qCardSwitch]⟩
        intro g hg
        simp only [Q, qCardSwitch, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, hx0]
          have hsum : ∑ i : Fin n, x i.succ ≤ (n : ℝ) := by
            calc ∑ i : Fin n, x i.succ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by simpa using (hxb i).2
              _ = (n : ℝ) := by simp
          linarith
        · simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, hx0]
          have hsum : ∑ i : Fin n, x i.succ ≤ (n : ℝ) := by
            calc ∑ i : Fin n, x i.succ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by simpa using (hxb i).2
              _ = (n : ℝ) := by simp
          linarith
    have hP_step : ∀ t, Pset (t + 1) ⊆ cgClosure (Pset t) := by
      intro t
      have hconv_cg : Convex ℝ (cgClosure (Pset t)) := by
        intro u hu v hv a b ha hb hab
        refine ⟨convex_convexHull ℝ _ hu.1 hv.1 ha hb hab, fun c B hB => ?_⟩
        have h1 := hu.2 c B hB; have h2 := hv.2 c B hB
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hlin : ∑ i, (c i : ℝ) * (a * u i + b * v i) =
            a * (∑ i, (c i : ℝ) * u i) + b * (∑ i, (c i : ℝ) * v i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hlin]
        have ha1 : a * (∑ i, (c i : ℝ) * u i) ≤ a * (⌊B⌋ : ℝ) := mul_le_mul_of_nonneg_left h1 ha
        have hb1 : b * (∑ i, (c i : ℝ) * v i) ≤ b * (⌊B⌋ : ℝ) := mul_le_mul_of_nonneg_left h2 hb
        have hsum1 : a * (⌊B⌋ : ℝ) + b * (⌊B⌋ : ℝ) = (⌊B⌋ : ℝ) := by rw [← add_mul, hab, one_mul]
        linarith
      apply convexHull_min _ hconv_cg
      rintro x (hx1 | hx2)
      · -- Point in {0,1} × Δ_n: convex combination of binary vertices, so CG-invariant!
        have hxPt : x ∈ Pset t := subset_convexHull ℝ _ (Or.inl hx1)
        refine ⟨hxPt, fun c B hB => ?_⟩
        -- Since x ∈ conv(binary points of {0,1} × Δ_n), evaluate c on those vertices!
        let x' : Fin n → ℝ := fun i => x i.succ
        have hx' : x' ∈ convexHull ℝ {z : Fin n → ℝ | z ∈ binaryCube n ∧ ∑ i : Fin n, z i ≤ ((1 : ℕ) : ℝ)} := by
          rw [convexHull_binary_card_le n 1]
          refine ⟨fun i => ⟨hx1.2.1 i, ?_⟩, by simpa using hx1.2.2⟩
          have hle : x i.succ ≤ ∑ j : Fin n, x j.succ := Finset.single_le_sum (fun j _ => hx1.2.1 j) (Finset.mem_univ i)
          linarith [hx1.2.2]
        rw [convexHull_eq] at hx'
        obtain ⟨ι, s, w, z, hw0, hw1, hz, hcm⟩ := hx'
        have hx_eq : ∑ i : Fin (n + 1), (c i : ℝ) * x i =
            ∑ k ∈ s, w k * (∑ i : Fin (n + 1), (c i : ℝ) * (Fin.cons (x 0) (z k) : Fin (n + 1) → ℝ) i) := by
          simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have h1 : ∑ i : Fin n, (c i.succ : ℝ) * x i.succ =
              ∑ k ∈ s, w k * ∑ i : Fin n, (c i.succ : ℝ) * z k i := by
            have hxi : ∀ i : Fin n, x i.succ = ∑ k ∈ s, w k * z k i := fun i => by
              have h := congr_fun hcm i
              simpa [Finset.centerMass, hw1, x'] using h.symm
            simp_rw [hxi, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
          rw [h1]
          have h0 : (c 0 : ℝ) * x 0 = ∑ k ∈ s, w k * ((c 0 : ℝ) * x 0) := by
            rw [← Finset.sum_mul, hw1, one_mul]
          conv_lhs => rw [h0]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hx_eq]
        calc ∑ k ∈ s, w k * ∑ i : Fin (n + 1), (c i : ℝ) * (Fin.cons (x 0) (z k) : Fin (n + 1) → ℝ) i
            ≤ ∑ k ∈ s, w k * (⌊B⌋ : ℝ) := by
              refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hw0 k hk)
              have hzk_mem : (Fin.cons (x 0) (z k) : Fin (n + 1) → ℝ) ∈ Pset t :=
                subset_convexHull ℝ _ (Or.inl ⟨hx1.1,
                  fun i => by rcases (hz k hk).1 i with h | h <;> simp [h], by simpa using (hz k hk).2⟩)
              have hleB := hB _ hzk_mem
              let sInt : ℤ := ∑ i : Fin (n + 1), if (Fin.cons (x 0) (z k) : Fin (n + 1) → ℝ) i = 1 then c i else 0
              have hcast : (sInt : ℝ) = ∑ i : Fin (n + 1), (c i : ℝ) * (Fin.cons (x 0) (z k) : Fin (n + 1) → ℝ) i := by
                simp only [sInt, Int.cast_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hbi : (Fin.cons (x 0) (z k) : Fin (n + 1) → ℝ) i = 0 ∨
                    (Fin.cons (x 0) (z k) : Fin (n + 1) → ℝ) i = 1 :=
                  Fin.cases hx1.1 (hz k hk).1 i
                rcases hbi with h | h <;> simp [h]
              rw [← hcast] at hleB ⊢
              exact_mod_cast Int.le_floor.mpr hleB
          _ = (⌊B⌋ : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]
      · -- Point x = (1/2, x') with x' ∈ [0, 2^{-(t+1)}]^n: 3-case CG bound on P_t!
        have hxPt : x ∈ Pset t := subset_convexHull ℝ _ (Or.inr ⟨hx2.1, fun i =>
          ⟨(hx2.2 i).1, (hx2.2 i).2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ t))⟩⟩)
        refine ⟨hxPt, fun c B hB => ?_⟩
        let a0 : ℤ := c 0
        set Spos : Finset (Fin n) := Finset.univ.filter fun i => 0 < c i.succ
        let Apos : ℤ := ∑ i ∈ Spos, c i.succ
        have hApos_nn : 0 ≤ Apos := Finset.sum_nonneg fun i hi => le_of_lt (Finset.mem_filter.mp hi).2
        -- Test point 1: y_box = (1/2, 2^{-t} on Spos, 0 elsewhere) ∈ Pset t
        let yBox : Fin (n + 1) → ℝ := Fin.cons ((1 : ℝ) / 2) (fun i => if i ∈ Spos then (2 : ℝ)⁻¹ ^ t else 0)
        have hyBox_mem : yBox ∈ Pset t := subset_convexHull ℝ _ (Or.inr ⟨rfl, fun i => by
          by_cases hi : i ∈ Spos <;> simp only [yBox, Fin.cons_succ, hi, ite_true, ite_false]
          · exact ⟨by positivity, le_rfl⟩
          · exact ⟨le_rfl, by positivity⟩⟩)
        have hB_box : (1 / 2 : ℝ) * (a0 : ℝ) + (2 : ℝ)⁻¹ ^ t * (Apos : ℝ) ≤ B := by
          have h := hB yBox hyBox_mem
          simp only [Fin.sum_univ_succ, yBox, Fin.cons_zero, Fin.cons_succ, a0] at h
          have hs : ∑ i : Fin n, (c i.succ : ℝ) * (if i ∈ Spos then (2 : ℝ)⁻¹ ^ t else 0) =
              (2 : ℝ)⁻¹ ^ t * (Apos : ℝ) := by
            simp only [Apos, Int.cast_sum, Finset.mul_sum]
            have h1 : ∀ i : Fin n, (c i.succ : ℝ) * (if i ∈ Spos then (2 : ℝ)⁻¹ ^ t else 0) =
                if i ∈ Spos then (2 : ℝ)⁻¹ ^ t * (c i.succ : ℝ) else 0 := fun i => by split_ifs <;> ring
            simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
          linarith
        -- Value at x is ≤ (1/2) a0 + 2^{-(t+1)} Apos
        have hx_le : ∑ i : Fin (n + 1), (c i : ℝ) * x i ≤ (1 / 2 : ℝ) * (a0 : ℝ) + (2 : ℝ)⁻¹ ^ (t + 1) * (Apos : ℝ) := by
          rw [Fin.sum_univ_succ, hx2.1]
          have hs : ∑ i : Fin n, (c i.succ : ℝ) * x i.succ ≤ (2 : ℝ)⁻¹ ^ (t + 1) * (Apos : ℝ) := by
            calc ∑ i : Fin n, (c i.succ : ℝ) * x i.succ
                ≤ ∑ i : Fin n, if i ∈ Spos then (c i.succ : ℝ) * (2 : ℝ)⁻¹ ^ (t + 1) else 0 := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  by_cases hi : i ∈ Spos
                  · rw [if_pos hi]
                    have hcpos : (0 : ℝ) < (c i.succ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hi).2
                    exact mul_le_mul_of_nonneg_left (hx2.2 i).2 (le_of_lt hcpos)
                  · rw [if_neg hi]
                    have hcle : c i.succ ≤ 0 := by simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi; exact hi
                    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hcle) (hx2.2 i).1
              _ = (2 : ℝ)⁻¹ ^ (t + 1) * (Apos : ℝ) := by
                  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, mul_comm]
                  simp [Apos]
          linarith
        -- Test integer points (b, 0) and (b, e_i) for b ∈ {0, 1}
        have hB_int0 : (max 0 a0 : ℝ) ≤ (⌊B⌋ : ℝ) := by
          have h0 := hB (Fin.cons 0 (fun _ => 0)) (subset_convexHull ℝ _ (Or.inl ⟨Or.inl rfl, fun _ => le_rfl, by simp⟩))
          have h1 := hB (Fin.cons 1 (fun _ => 0)) (subset_convexHull ℝ _ (Or.inl ⟨Or.inr rfl, fun _ => le_rfl, by simp⟩))
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero,
            add_zero, mul_one] at h0 h1
          have hmax : ((max 0 a0 : ℤ) : ℝ) ≤ B := by
            rw [Int.cast_max, Int.cast_zero]; exact max_le h0 h1
          have hfl : max 0 a0 ≤ ⌊B⌋ := Int.le_floor.mpr hmax
          have hflR : ((max 0 a0 : ℤ) : ℝ) ≤ (⌊B⌋ : ℝ) := by exact_mod_cast hfl
          rwa [Int.cast_max, Int.cast_zero] at hflR
        -- Case split on 2^{-t} Apos ≥ 2 vs 0 < 2^{-t} Apos < 2 vs Apos = 0
        by_cases hA0 : Apos = 0
        · simp only [hA0, Int.cast_zero, mul_zero, add_zero] at hx_le
          have hhalf : (1 / 2 : ℝ) * (a0 : ℝ) ≤ max (0 : ℝ) (a0 : ℝ) := by
            rcases le_or_gt (a0 : ℝ) 0 with h | h
            · linarith [le_max_left (0 : ℝ) (a0 : ℝ)]
            · linarith [le_max_right (0 : ℝ) (a0 : ℝ)]
          linarith
        · by_cases hbig : 2 ≤ (2 : ℝ)⁻¹ ^ t * (Apos : ℝ)
          · have hdrop : (2 : ℝ)⁻¹ ^ (t + 1) * (Apos : ℝ) = (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ t * (Apos : ℝ)) := by
              rw [pow_succ]; ring
            have hfl_lt : B < (⌊B⌋ : ℝ) + 1 := Int.lt_floor_add_one B
            linarith
          · push Not at hbig
            -- Since Apos > 0, Spos is nonempty; pick i* ∈ Spos (c i*.succ ≥ 1)
            have hSp_ne : Spos.Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              exact hA0 (by simp [Apos, hemp])
            obtain ⟨i₀, hi₀⟩ := hSp_ne
            have hci₀ : (1 : ℝ) ≤ (c i₀.succ : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hi₀).2
            have hB_int1 : max (0 : ℝ) (a0 : ℝ) + (c i₀.succ : ℝ) ≤ (⌊B⌋ : ℝ) := by
              have h0 := hB (Fin.cons 0 (Pi.single i₀ 1)) (subset_convexHull ℝ _ (Or.inl ⟨Or.inl rfl,
                fun i => by by_cases h : i = i₀ <;> simp [Pi.single_apply, h],
                by simp [Finset.sum_pi_single]⟩))
              have h1 := hB (Fin.cons 1 (Pi.single i₀ 1)) (subset_convexHull ℝ _ (Or.inl ⟨Or.inr rfl,
                fun i => by by_cases h : i = i₀ <;> simp [Pi.single_apply, h],
                by simp [Finset.sum_pi_single]⟩))
              simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add,
                mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
                Pi.single_apply] at h0 h1
              have hmax : ((max 0 a0 + c i₀.succ : ℤ) : ℝ) ≤ B := by
                rw [Int.cast_add, Int.cast_max, Int.cast_zero]
                rcases le_or_gt (a0 : ℝ) 0 with h | h
                · rw [max_eq_left h]; linarith
                · rw [max_eq_right (le_of_lt h)]; linarith
              have hfl : max 0 a0 + c i₀.succ ≤ ⌊B⌋ := Int.le_floor.mpr hmax
              have hflR : ((max 0 a0 + c i₀.succ : ℤ) : ℝ) ≤ (⌊B⌋ : ℝ) := by exact_mod_cast hfl
              rwa [Int.cast_add, Int.cast_max, Int.cast_zero] at hflR
            have hdrop : (2 : ℝ)⁻¹ ^ (t + 1) * (Apos : ℝ) < 1 := by
              rw [pow_succ]; linarith
            have hhalf : (1 / 2 : ℝ) * (a0 : ℝ) ≤ max (0 : ℝ) (a0 : ℝ) := by
              rcases le_or_gt (a0 : ℝ) 0 with h | h
              · linarith [le_max_left (0 : ℝ) (a0 : ℝ)]
              · linarith [le_max_right (0 : ℝ) (a0 : ℝ)]
            linarith
    have hP_iter : ∀ t, Pset t ⊆ iterClosure cgClosure t Q.polytope := by
      intro t
      induction t with
      | zero => exact hP0
      | succ t ih => exact (hP_step t).trans (cgClosure_mono ih)
    set L : ℕ := Nat.ceil (Real.logb 2 (n : ℝ))
    have hL_pos : 1 ≤ L := by
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) hn1)))
    set t := L - 1
    have h2t_lt : (2 : ℝ) ^ t < (n : ℝ) := by
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      have ht_lt_log : (t : ℝ) < Real.logb 2 (n : ℝ) := by
        have hceil_lt := Nat.ceil_lt_add_one (le_of_lt (Real.logb_pos (by norm_num : (1 : ℝ) < 2) hn1))
        have htR : (t : ℝ) = (L : ℝ) - 1 := by simp only [t]; rw [Nat.cast_sub hL_pos]; simp
        linarith
      have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ht_lt_log
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at hpow
      exact hpow
    let xtest : Fin (n + 1) → ℝ := Fin.cons ((1 : ℝ) / 2) (fun _ => (2 : ℝ)⁻¹ ^ t)
    have hmem : xtest ∈ Pset t := subset_convexHull ℝ _ (Or.inr ⟨rfl, fun _ => by
      simp only [xtest, Fin.cons_succ]; exact ⟨by positivity, le_rfl⟩⟩)
    have hnot : xtest ∉ Q.intHull := by
      rw [hint]
      intro ⟨_, hsum⟩
      simp only [xtest, Fin.cons_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, inv_pow] at hsum
      have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have hgt : 1 < (n : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
        rw [← div_eq_mul_inv, one_lt_div h2t_pos]; exact h2t_lt
      linarith
    have h := le_hierarchyRank_of_mem_not_mem
      (H := fun t => iterClosure cgClosure t Q.polytope) (target := Q.intHull)
      (iterClosure_antitone (fun _ => Set.inter_subset_left) _)
      (hP_iter t hmem) hnot
    have heq : t + 1 = L := Nat.sub_add_cancel hL_pos
    rw [heq] at h; exact h
  -- CG upper bound: cgRank Q ≤ ⌈log₂(n - 1)⌉ + 2
  have hcg_le : cgRank Q ≤ ((Nat.ceil (Real.logb 2 ((n - 1 : ℕ) : ℝ)) + 2 : ℕ) : ℕ∞) := by
    -- Round 1: x 0 + x i + x j ≤ 2 and (1 - x 0) + x i + x j ≤ 2 for i ≠ j
    have hround1 : ∀ x ∈ cgClosure Q.polytope, ∀ i j : Fin n, i ≠ j →
        x 0 + x i.succ + x j.succ ≤ 2 ∧ (1 - x 0) + x i.succ + x j.succ ≤ 2 := by
      intro x hx i j hij
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      let vij : Fin n → ℤ := fun k => if k = i ∨ k = j then 1 else 0
      have hvij_sum : ∀ w : Fin (n + 1) → ℝ, ∑ k : Fin n, (vij k : ℝ) * w k.succ = w i.succ + w j.succ := fun w => by
        have h1 : ∀ k : Fin n, (vij k : ℝ) * w k.succ =
            if k ∈ ({i, j} : Finset (Fin n)) then w k.succ else 0 := fun k => by
          by_cases hk : k = i ∨ k = j <;> simp [vij, Finset.mem_insert, Finset.mem_singleton, hk]
        simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hij]
      constructor
      · let c : Fin (n + 1) → ℤ := Fin.cons 1 vij
        have hb : ∀ y ∈ Q.polytope, ∑ k : Fin (n + 1), (c k : ℝ) * y k ≤ 3 - 1 / (2 * (n : ℝ)) := by
          intro y hy
          have hsum_ij : ∑ k : Fin (n + 1), (c k : ℝ) * y k = y 0 + y i.succ + y j.succ := by
            rw [Fin.sum_univ_succ]
            simp only [c, Fin.cons_zero, Fin.cons_succ, Int.cast_one, one_mul, hvij_sum]
            ring
          rw [hsum_ij]
          by_cases hcase : y 0 ≤ 1 - 1 / (2 * (n : ℝ))
          · linarith [(hy.1 i.succ).2, (hy.1 j.succ).2]
          · push Not at hcase
            have h2 := hy.2.1 { d := 1 + 2 * (n : ℝ), a := Fin.cons (2 * (n : ℝ)) (fun _ => 1) } (by simp [Q, qCardSwitch])
            simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul] at h2
            have hij_le : y i.succ + y j.succ ≤ ∑ k : Fin n, y k.succ := by
              rw [← Finset.sum_pair (f := fun k : Fin n => y k.succ) hij]
              exact Finset.sum_le_univ_sum_of_nonneg fun k => (hy.1 k.succ).1
            have h2n1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            have hprod : (2 * (n : ℝ) - 1) * (1 - 1 / (2 * (n : ℝ))) < (2 * (n : ℝ) - 1) * y 0 :=
              mul_lt_mul_of_pos_left hcase h2n1
            have hval : (2 * (n : ℝ) - 1) * (1 - 1 / (2 * (n : ℝ))) =
                2 * (n : ℝ) - 2 + 1 / (2 * (n : ℝ)) := by field_simp; ring
            linarith
        have hr := hx.2 c (3 - 1 / (2 * (n : ℝ))) hb
        have hfl : ⌊3 - 1 / (2 * (n : ℝ))⌋ = 2 := by
          rw [Int.floor_eq_iff]
          have h1 : 1 / (2 * (n : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have h2 : 0 < 1 / (2 * (n : ℝ)) := by positivity
          push_cast; constructor <;> linarith
        have hsum_ij : ∑ k : Fin (n + 1), (c k : ℝ) * x k = x 0 + x i.succ + x j.succ := by
          rw [Fin.sum_univ_succ]
          simp only [c, Fin.cons_zero, Fin.cons_succ, Int.cast_one, one_mul, hvij_sum]
          ring
        rw [hsum_ij, hfl] at hr; simpa using hr
      · let c : Fin (n + 1) → ℤ := Fin.cons (-1) vij
        have hb : ∀ y ∈ Q.polytope, ∑ k : Fin (n + 1), (c k : ℝ) * y k ≤ 2 - 1 / (2 * (n : ℝ)) := by
          intro y hy
          have hsum_ij : ∑ k : Fin (n + 1), (c k : ℝ) * y k = -y 0 + y i.succ + y j.succ := by
            rw [Fin.sum_univ_succ]
            simp only [c, Fin.cons_zero, Fin.cons_succ, Int.cast_neg, Int.cast_one, neg_mul, one_mul, hvij_sum]
            ring
          rw [hsum_ij]
          by_cases hcase : 1 / (2 * (n : ℝ)) ≤ y 0
          · linarith [(hy.1 i.succ).2, (hy.1 j.succ).2]
          · push Not at hcase
            have h1 := hy.2.1 { d := 1, a := Fin.cons (-2 * (n : ℝ)) (fun _ => 1) } (by simp [Q, qCardSwitch])
            simp only [AffineIneq.eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul] at h1
            have hij_le : y i.succ + y j.succ ≤ ∑ k : Fin n, y k.succ := by
              rw [← Finset.sum_pair (f := fun k : Fin n => y k.succ) hij]
              exact Finset.sum_le_univ_sum_of_nonneg fun k => (hy.1 k.succ).1
            have h2n1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            have hprod : (2 * (n : ℝ) - 1) * y 0 < (2 * (n : ℝ) - 1) * (1 / (2 * (n : ℝ))) :=
              mul_lt_mul_of_pos_left hcase h2n1
            have hval : (2 * (n : ℝ) - 1) * (1 / (2 * (n : ℝ))) = 1 - 1 / (2 * (n : ℝ)) := by
              field_simp
            linarith
        have hr := hx.2 c (2 - 1 / (2 * (n : ℝ))) hb
        have hfl : ⌊2 - 1 / (2 * (n : ℝ))⌋ = 1 := by
          rw [Int.floor_eq_iff]
          have h1 : 1 / (2 * (n : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have h2 : 0 < 1 / (2 * (n : ℝ)) := by positivity
          push_cast; constructor <;> linarith
        have hsum_ij : ∑ k : Fin (n + 1), (c k : ℝ) * x k = -x 0 + x i.succ + x j.succ := by
          rw [Fin.sum_univ_succ]
          simp only [c, Fin.cons_zero, Fin.cons_succ, Int.cast_neg, Int.cast_one, neg_mul, one_mul, hvij_sum]
          ring
        rw [hsum_ij, hfl] at hr; push_cast at hr; linarith
    -- Round 2: x i.succ + x j.succ ≤ 1 for all i ≠ j
    have hround2 : ∀ x ∈ iterClosure cgClosure 2 Q.polytope,
        (fun i : Fin n => x i.succ) ∈ (pUnifIndep n 2).polytope := by
      intro x hx
      have hcube := (iterClosure_antitone (fun _ => Set.inter_subset_left) Q.polytope (Nat.zero_le 2) hx).1
      refine ⟨fun i => hcube i.succ, fun g hg => ?_, by simp [pUnifIndep]⟩
      simp only [pUnifIndep, List.mem_map, Finset.mem_toList, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hg
      obtain ⟨T, hTcard, rfl⟩ := hg
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hTcard
      let vij : Fin n → ℤ := fun k => if k = i ∨ k = j then 1 else 0
      have hvij_sum : ∀ w : Fin (n + 1) → ℝ, ∑ k : Fin n, (vij k : ℝ) * w k.succ = w i.succ + w j.succ := fun w => by
        have h1 : ∀ k : Fin n, (vij k : ℝ) * w k.succ =
            if k ∈ ({i, j} : Finset (Fin n)) then w k.succ else 0 := fun k => by
          by_cases hk : k = i ∨ k = j <;> simp [vij, Finset.mem_insert, Finset.mem_singleton, hk]
        simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hij]
      let c : Fin (n + 1) → ℤ := Fin.cons 0 vij
      have hb : ∀ y ∈ cgClosure Q.polytope, ∑ k : Fin (n + 1), (c k : ℝ) * y k ≤ 3 / 2 := by
        intro y hy
        have ⟨h1, h2⟩ := hround1 y hy i j hij
        have hsum_ij : ∑ k : Fin (n + 1), (c k : ℝ) * y k = y i.succ + y j.succ := by
          rw [Fin.sum_univ_succ]
          simp only [c, Fin.cons_zero, Fin.cons_succ, Int.cast_zero, zero_mul, zero_add, hvij_sum]
        rw [hsum_ij]; linarith
      have hr := hx.2 c (3 / 2) hb
      have hfl : ⌊(3 : ℝ) / 2⌋ = 1 := by rw [Int.floor_eq_iff]; constructor <;> norm_num
      have hsum_ij : ∑ k : Fin (n + 1), (c k : ℝ) * x k = x i.succ + x j.succ := by
        rw [Fin.sum_univ_succ]
        simp only [c, Fin.cons_zero, Fin.cons_succ, Int.cast_zero, zero_mul, zero_add, hvij_sum]
      rw [hsum_ij, hfl] at hr
      simp only [AffineIneq.eval]
      have hsumT : ∑ k : Fin n, (if k ∈ ({i, j} : Finset (Fin n)) then (1 : ℝ) else 0) * x k.succ =
          x i.succ + x j.succ := by
        have h1' : ∀ k : Fin n, (if k ∈ ({i, j} : Finset (Fin n)) then (1 : ℝ) else 0) * x k.succ =
            if k ∈ ({i, j} : Finset (Fin n)) then x k.succ else 0 := fun k => by split_ifs <;> ring
        simp_rw [h1', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hij]
      rw [hsumT]; norm_num at hr ⊢; linarith
    -- Lift CG rounds from Fin n to Fin (n + 1)
    have hproj_cg : ∀ t, ∀ x ∈ iterClosure cgClosure (t + 2) Q.polytope,
        (fun i : Fin n => x i.succ) ∈ iterClosure cgClosure t (pUnifIndep n 2).polytope := by
      intro t
      induction t with
      | zero => exact hround2
      | succ t ih =>
        intro x hx
        refine ⟨ih x hx.1, fun c b hb => ?_⟩
        have h := hx.2 (Fin.cons 0 c) b (fun y hy => by
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, Int.cast_zero, zero_mul, zero_add]
          exact hb (fun i => y i.succ) (ih y hy))
        rw [Fin.sum_univ_succ] at h
        simpa using h
    set k := Nat.ceil (Real.logb 2 ((n - 1 : ℕ) : ℝ))
    have hn_le_cg : n ≤ cgSize 2 k := by
      have h2k_ge : ((n - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        have hlog_le : Real.logb 2 ((n - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
        have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
        have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
        rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast] at hpow
        exact hpow
      have h1 : n - 1 ≤ 2 ^ k := by exact_mod_cast h2k_ge
      have h2 := cgSize_doubling 2 le_rfl k
      simpa using (show n ≤ 1 * 2 ^ k + 1 by omega).trans h2
    apply hierarchyRank_le_of_eq
    apply Set.Subset.antisymm _ (intHull_subset_cgClosure Q (k + 2))
    intro x hx
    rw [hint]
    refine ⟨(iterClosure_antitone (fun _ => Set.inter_subset_left) Q.polytope (Nat.zero_le _) hx).1, ?_⟩
    have hsum := pUnifIndep_cg_round n 2 le_rfl k Finset.univ (by simpa using hn_le_cg)
      (fun i => x i.succ) (hproj_cg k x hx)
    simpa using hsum
  exact ⟨hcnt, hint,
         le_antisymm hsc_le1 hsc_ge1,
         le_antisymm hbcc_le1 (hlas_ge1.trans ((lasRank_le_lsPlusRank Q).trans ((lsPlusRank_le_lsRank Q).trans (lsRank_le_bccRank Q)))),
         le_antisymm hls_le1 (hlas_ge1.trans ((lasRank_le_lsPlusRank Q).trans (lsPlusRank_le_lsRank Q))),
         le_antisymm hlsp_le1 (hlas_ge1.trans (lasRank_le_lsPlusRank Q)),
         le_antisymm hsa_le1 hsa_ge1,
         le_antisymm hlas_le1 hlas_ge1,
         hcg_ge, hcg_le⟩

/-! ### Part 5: Simultaneous strict three-regime separation on `K_n` (`C25`) -/

/-- Complete proof of Claim `C25` (`thm_multi_tier_c`), parameterized by the `Q_H(m)` bounds
from Theorem 2.2(c). -/
theorem thm_multi_tier_c_of_qHadamard (n : ℕ) (hn : 16 ≤ n)
    (hQH :
      let m := Nat.ceil (Real.sqrt (n : ℝ))
      let Q := qHadamard m
      let lb : ℕ∞ := (Nat.ceil (Real.sqrt (m : ℝ)) : ℕ∞)
      Q.nonBoxFacetCount < 5 * m ∧
      Q.intHull = {(0 : Fin (m + 1) → ℝ)} ∧
      lasRank Q = 1 ∧
      lb ≤ lsPlusRank Q ∧ lb ≤ splitRank Q ∧ lb ≤ cgRank Q) :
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
  intro K m qrt up
  set Q := qHadamard m
  set F := fracClique n
  obtain ⟨hQ_fac, hQ_int, hQ_las, hQ_lsp, hQ_sc, hQ_cg⟩ := hQH
  have hm4 : 4 ≤ m := by
    have h4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (4 : ℝ) = Real.sqrt 16 := by norm_num
      rw [this]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have h4m : (4 : ℝ) ≤ (m : ℝ) := h4.trans (Nat.le_ceil _)
    exact_mod_cast h4m
  -- Properties of FRAC(K_n) = pUnifIndep n 2 from Part 3
  have hF := thm_multi_tier_a n 2 le_rfl (by omega)
  obtain ⟨hF_int, hF_las_le, hF_lsp, hF_sc_ge, hF_sc_le, hF_cg_le, _, hF_sa, hF_ls, hF_bcc⟩ := hF
  have hQ_ne : Q.intHull.Nonempty := by rw [hQ_int]; exact Set.singleton_nonempty _
  have hF_ne : F.intHull.Nonempty := by
    change (pUnifIndep n 2).intHull.Nonempty
    rw [hF_int]; exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hprod := lem_product_rank Q F hQ_ne hF_ne
  obtain ⟨hP_cg, hP_sc, hP_bcc, hP_ls, hP_lsp, hP_sa, hP_las⟩ := hprod
  -- Key numerical comparisons: ⌈n^{1/4}⌉ ≤ ⌈√m⌉ and ⌈log₂(n - 1)⌉ ≤ m + 1
  have hqrt_le : qrt ≤ (Nat.ceil (Real.sqrt (m : ℝ)) : ℕ∞) := by
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have h4_eq : (n : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    have hleR : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (m : ℝ) := by
      rw [h4_eq]; exact Real.sqrt_le_sqrt hsqrt_le
    dsimp only [qrt]
    exact_mod_cast Nat.ceil_mono hleR
  have hlog_le : Nat.ceil (Real.logb 2 ((n - 1 : ℕ) : ℝ)) ≤ m + 1 := by
    -- Prove k^2 ≤ 2^(k + 1) for all k ≥ 4, and n ≤ m^2!
    have hpow_sq : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ (k + 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk4 : k < 4
        · have : k = 3 := by omega
          subst this; norm_num
        · have hprev := ih (by omega)
          have hstep : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
          calc (k + 1) * (k + 1) ≤ 2 * (k * k) := hstep
            _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 hprev
            _ = 2 ^ (k + 1 + 1) := by ring
    have hn_le_m2 : n ≤ m * m := by
      have h1 : Real.sqrt (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
      have hsq : (n : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
        have := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
        rwa [Real.mul_self_sqrt (Nat.cast_nonneg n)] at this
      exact_mod_cast hsq
    have hn1_le : n - 1 ≤ 2 ^ (m + 1) := (Nat.sub_le n 1).trans (hn_le_m2.trans (hpow_sq m hm4))
    have hlog : Real.logb 2 ((n - 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast (show 0 < n - 1 by omega)),
        Real.rpow_natCast]
      exact_mod_cast hn1_le
    exact Nat.ceil_le.mpr hlog
  -- Facet count: Q.nonBoxFacetCount + F.nonBoxFacetCount ≤ 5 * m + n.choose 2
  have hK_fac : K.nonBoxFacetCount ≤ 5 * m + n.choose 2 := by
    have hF_fac : F.nonBoxFacetCount = n.choose 2 := by
      simp [F, fracClique, pUnifIndep, Relaxation01.nonBoxFacetCount, Finset.length_toList,
        Finset.card_powersetCard]
    have hK_eq : K.nonBoxFacetCount = Q.nonBoxFacetCount + F.nonBoxFacetCount := by
      simp [K, Q, F, m, threeRegimeProd, Relaxation01.prod, Relaxation01.nonBoxFacetCount]
    have hQ_fac' : Q.nonBoxFacetCount < 5 * m := hQ_fac
    omega
  -- Upper bounds on Q: lsPlusRank Q ≤ m + 1 and splitRank Q ≤ m + 1
  have hQ_lsp_le : lsPlusRank Q ≤ up := lsPlusRank_le_dim Q
  have hQ_sc_le : splitRank Q ≤ up := splitRank_le_dim Q
  -- Bounds on F
  have hF_las_le1 : lasRank F ≤ 1 := hF_las_le.trans (by simpa [F, fracClique] using hF_lsp.le)
  have hF_sc_le_up : splitRank F ≤ up := by
    have h1 : cgRank F ≤ (Nat.ceil (Real.logb 2 ((n - 1 : ℕ) : ℝ)) : ℕ∞) := by
      change cgRank (pUnifIndep n 2) ≤ _
      simpa using hF_cg_le
    have h2 : (Nat.ceil (Real.logb 2 ((n - 1 : ℕ) : ℝ)) : ℕ∞) ≤ up := by
      dsimp only [up]; exact_mod_cast hlog_le
    exact hF_sc_le.trans (h1.trans h2)
  have hK_prod : K = Q.prod F := rfl
  refine ⟨?_, hK_fac, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hK_prod, prod_intHull_eq Q F]
    obtain ⟨z₁, hz₁⟩ := hQ_ne; obtain ⟨z₂, hz₂⟩ := hF_ne
    exact ⟨pairVec z₁ z₂, by simpa using hz₁, by simpa using hz₂⟩
  · rw [hK_prod, hP_las, hQ_las]; exact max_eq_left hF_las_le1
  · rw [hK_prod, hP_lsp]; exact (hqrt_le.trans hQ_lsp).trans (le_max_left _ _)
  · rw [hK_prod, hP_lsp]
    refine max_le hQ_lsp_le ?_
    change lsPlusRank (pUnifIndep n 2) ≤ up
    rw [hF_lsp]; dsimp only [up]; exact_mod_cast (show 2 - 1 ≤ m + 1 by omega)
  · rw [hK_prod, hP_sc]; exact (hqrt_le.trans hQ_sc).trans (le_max_left _ _)
  · rw [hK_prod, hP_sc]; exact max_le hQ_sc_le hF_sc_le_up
  · rw [hK_prod, hP_cg]; exact (hqrt_le.trans hQ_cg).trans (le_max_left _ _)
  · rw [hK_prod, hP_bcc]; exact hF_bcc.trans (le_max_right _ _)
  · rw [hK_prod, hP_ls]; exact hF_ls.trans (le_max_right _ _)
  · rw [hK_prod, hP_sa]; exact hF_sa.trans (le_max_right _ _)

end Hierarchies.Proofs.MultiTier
