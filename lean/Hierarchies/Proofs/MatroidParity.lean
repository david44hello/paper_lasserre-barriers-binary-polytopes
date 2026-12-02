-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Hierarchies.Proofs.TrackBCommon

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Linear Matroid Parity Proofs (Section 3.1, Theorem 3.1(b))

Proves:
- Exact linear matroid rank formula `r_{M_d}(X) = |J₁| + |J₂| + min(|J₂|, d)` over both `ℚ^{3d+1}`
  and `𝔽_p^{3d+1}` (for any prime `p > 2d + 1`).
- Equivalence of `P_MP(M_d, P_d)` and `S_{2d+1, d}` (polytope, all `SA_t`, all `Las_t`) and exact
  integer hull `{z ∈ [0, 1]^{2d+1} : ∑ z_j ≤ d}`.
- Simultaneous seven-hierarchy linear rank bounds on `P_MP(M_d, P_d)` for every `d ≥ 1`.
-/

open scoped BigOperators Matrix
open Hierarchies.Proofs.TrackBCommon

noncomputable section

namespace Hierarchies.Proofs.MatroidParity

/-! ### Part 1: Linear matroid rank formula over any field `K` (including `ℚ` and `𝔽_p`) -/

/-- Exact rank formula `r_{M_d}(X) = |J₁| + |J₂| + min(|J₂|, d)` over any field `K` in which
`1, 2, ..., 2d + 1` are distinct. -/
lemma matroidParityRankOver_eq (K : Type*) [Field K] (d : ℕ)
    (hinj : Function.Injective (fun j : Fin (2 * d + 1) => ((j.val + 1 : ℕ) : K)))
    (X : Finset (Fin (2 * d + 1) × Bool)) :
    let J1 := Finset.univ.filter fun j : Fin (2 * d + 1) =>
      ((j, false) ∈ X ∧ (j, true) ∉ X) ∨ ((j, false) ∉ X ∧ (j, true) ∈ X)
    let J2 := Finset.univ.filter fun j : Fin (2 * d + 1) =>
      (j, false) ∈ X ∧ (j, true) ∈ X
    matroidParityRankOver K d X = J1.card + J2.card + min J2.card d := by
  classical
  intro J1 J2
  unfold matroidParityRankOver
  let v := matroidParityVecOver K d
  let vC : Fin (2 * d + 1) → (Fin (d + (2 * d + 1)) → K) := fun j =>
    Fin.addCases (fun s : Fin d => ((j.val + 1 : ℕ) : K) ^ s.val) (fun _ => 0)
  have hvC_eq : ∀ j : Fin (2 * d + 1), vC j = v (j, true) - v (j, false) := by
    intro j
    ext idx
    refine Fin.addCases (fun s => ?_) (fun t => ?_) idx
    · simp [vC, v, matroidParityVecOver]
    · simp [vC, v, matroidParityVecOver]
  let repU : Fin (2 * d + 1) → (Fin (d + (2 * d + 1)) → K) := fun j =>
    if (j, false) ∈ X then v (j, false) else v (j, true)
  let V_C : Submodule K (Fin (d + (2 * d + 1)) → K) :=
    Submodule.span K (vC '' (J2 : Set _))
  let V_U : Submodule K (Fin (d + (2 * d + 1)) → K) :=
    Submodule.span K (repU '' ((J1 ∪ J2 : Finset (Fin (2 * d + 1))) : Set _))
  have hspan_eq : Submodule.span K (v '' (X : Set _)) = V_C ⊔ V_U := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨j, b⟩, hjb, rfl⟩
      have hjb' : (j, b) ∈ X := hjb
      by_cases hJ2 : j ∈ J2
      · have hjf : (j, false) ∈ X := (Finset.mem_filter.mp hJ2).2.1
        have hmemU : v (j, false) ∈ V_U := by
          apply Submodule.subset_span
          refine ⟨j, Finset.mem_coe.mpr (Finset.mem_union_right J1 hJ2), by simp [repU, hjf]⟩
        cases b
        · exact Submodule.mem_sup_right hmemU
        · have hmemC : vC j ∈ V_C := Submodule.subset_span ⟨j, hJ2, rfl⟩
          have hsum : v (j, true) = vC j + v (j, false) := by rw [hvC_eq]; abel
          rw [hsum]
          exact Submodule.add_mem_sup hmemC hmemU
      · have hJ1 : j ∈ J1 := by
          simp only [J1, J2, Finset.mem_filter, Finset.mem_univ, true_and] at hJ2 ⊢
          cases b
          · left; exact ⟨hjb', fun ht => hJ2 ⟨hjb', ht⟩⟩
          · right; exact ⟨fun hf => hJ2 ⟨hf, hjb'⟩, hjb'⟩
        have hmemU : v (j, b) ∈ V_U := by
          apply Submodule.subset_span
          refine ⟨j, Finset.mem_coe.mpr (Finset.mem_union_left J2 hJ1), ?_⟩
          cases b
          · simp [repU, hjb']
          · have hnf : (j, false) ∉ X := fun hf => hJ2 (by simp [J2, hf, hjb'])
            simp [repU, hnf]
        exact Submodule.mem_sup_right hmemU
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        have hj' : (j, false) ∈ X ∧ (j, true) ∈ X := (Finset.mem_filter.mp hj).2
        rw [hvC_eq]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨(j, true), hj'.2, rfl⟩)
          (Submodule.subset_span ⟨(j, false), hj'.1, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        have hj' : j ∈ J1 ∪ J2 := hj
        by_cases hf : (j, false) ∈ X
        · simp only [repU, hf, if_true]
          exact Submodule.subset_span ⟨(j, false), hf, rfl⟩
        · simp only [repU, hf, if_false]
          have ht : (j, true) ∈ X := by
            rcases Finset.mem_union.mp hj' with h1 | h2
            · rcases (Finset.mem_filter.mp h1).2 with ⟨hf', _⟩ | ⟨_, ht'⟩
              · exact absurd hf' hf
              · exact ht'
            · exact (Finset.mem_filter.mp h2).2.2
          exact Submodule.subset_span ⟨(j, true), ht, rfl⟩
  have hVC_zero_bot : ∀ w ∈ V_C, ∀ t : Fin (2 * d + 1), w (Fin.natAdd d t) = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, _, rfl⟩
      intro t; simp [vC]
    | zero => intro t; simp
    | add x y _ _ hx hy => intro t; simp [hx t, hy t]
    | smul a x _ hx => intro t; simp [hx t]
  have hrepU_bot : ∀ j t : Fin (2 * d + 1),
      repU j (Fin.natAdd d t) = if t = j then 1 else 0 := by
    intro j t
    by_cases h : (j, false) ∈ X <;> simp [repU, h, v, matroidParityVecOver]
  have hLI_U : LinearIndependent K (fun j : (J1 ∪ J2 : Finset (Fin (2 * d + 1))) => repU j.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hcoord := congr_fun hc (Fin.natAdd d j.val)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hrepU_bot] at hcoord
    rw [Finset.sum_eq_single j] at hcoord
    · simpa using hcoord
    · intro b _ hbj
      have hne : j.val ≠ b.val := fun h => hbj (Subtype.ext h.symm)
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdisj_sub : V_C ⊓ V_U = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w ⟨hwC, hwU⟩
    have hV_U_eq : V_U = Submodule.span K
        (Set.range (fun j : (J1 ∪ J2 : Finset (Fin (2 * d + 1))) => repU j.val)) := by
      apply congrArg (Submodule.span K); ext x
      exact ⟨fun ⟨j, hj, hx⟩ => ⟨⟨j, hj⟩, hx⟩, fun ⟨⟨j, hj⟩, hx⟩ => ⟨j, hj, hx⟩⟩
    rw [SetLike.mem_coe, hV_U_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hwU
    obtain ⟨c, rfl⟩ := hwU
    have hc0 : ∀ j : (J1 ∪ J2 : Finset (Fin (2 * d + 1))), c j = 0 := by
      intro j
      have hz := hVC_zero_bot _ hwC j.val
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrepU_bot] at hz
      by_cases hjs : j ∈ c.support
      · rw [Finset.sum_eq_single j] at hz
        · simpa using hz
        · intro b _ hbj
          have hne : j.val ≠ b.val := fun h => hbj (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact absurd hjs h
      · exact Finsupp.notMem_support_iff.mp hjs
    have hc_zero : c = 0 := by ext j; exact hc0 j
    simp [hc_zero]
  have hrank_U : Module.finrank K V_U = J1.card + J2.card := by
    have hV_U_eq : V_U = Submodule.span K
        (Set.range (fun j : (J1 ∪ J2 : Finset (Fin (2 * d + 1))) => repU j.val)) := by
      apply congrArg (Submodule.span K); ext x
      exact ⟨fun ⟨j, hj, hx⟩ => ⟨⟨j, hj⟩, hx⟩, fun ⟨⟨j, hj⟩, hx⟩ => ⟨j, hj, hx⟩⟩
    rw [hV_U_eq, finrank_span_eq_card hLI_U, Fintype.card_coe]
    have hdisjJ : Disjoint J1 J2 := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      rcases h1 with ⟨_, hnt⟩ | ⟨hnf, _⟩
      · exact hnt h2.2
      · exact hnf h2.1
    exact Finset.card_union_of_disjoint hdisjJ
  have hrank_C : Module.finrank K V_C = min J2.card d := by
    set k := min J2.card d
    have hk_le_J2 : k ≤ J2.card := min_le_left _ _
    have hk_le_d : k ≤ d := min_le_right _ _
    apply le_antisymm
    · rw [le_min_iff]
      constructor
      · have hVC_eq : V_C = Submodule.span K (Set.range (fun j : J2 => vC j.val)) := by
          apply congrArg (Submodule.span K); ext x
          exact ⟨fun ⟨j, hj, hx⟩ => ⟨⟨j, hj⟩, hx⟩, fun ⟨⟨j, hj⟩, hx⟩ => ⟨j, hj, hx⟩⟩
        rw [hVC_eq]
        exact (finrank_span_le_card _).trans (by
          have h1 : (Finset.univ.image (fun j : J2 => vC j.val)).card ≤ Fintype.card J2 :=
            Finset.card_image_le
          simpa [Fintype.card_coe] using h1)
      · let projTop : (Fin (d + (2 * d + 1)) → K) →ₗ[K] (Fin d → K) :=
          { toFun := fun w s => w (Fin.castAdd (2 * d + 1) s)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hinj_proj : Function.Injective (projTop.domRestrict V_C) := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro ⟨w, hwC⟩ hwker
          ext idx
          refine Fin.addCases (fun s => ?_) (fun t => ?_) idx
          · exact congr_fun (LinearMap.mem_ker.mp hwker) s
          · exact hVC_zero_bot w hwC t
        have hle := LinearMap.finrank_le_finrank_of_injective hinj_proj
        simpa [Module.finrank_pi] using hle
    · obtain ⟨S, hSJ2, hScard⟩ := Finset.exists_subset_card_eq hk_le_J2
      let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
      let α : Fin k → K := fun a => (((eS a).val.val + 1 : ℕ) : K)
      have hα_inj : Function.Injective α := by
        intro a b hab
        have h1 : (eS a).val = (eS b).val := hinj hab
        exact eS.injective (Subtype.ext h1)
      have hLI_S : LinearIndependent K (fun a : Fin k => vC (eS a).val) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hmul : (Matrix.vandermonde α)ᵀ.mulVec c = 0 := by
          ext s
          have hcoord := congr_fun hc (Fin.castAdd (2 * d + 1) ⟨s.val, lt_of_lt_of_le s.isLt hk_le_d⟩)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vC,
            Fin.addCases_left] at hcoord
          simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, α, mul_comm] using hcoord
        have hdet : (Matrix.vandermonde α)ᵀ.det ≠ 0 := by
          rw [Matrix.det_transpose, Matrix.det_vandermonde]
          refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
          rw [Finset.mem_Ioi] at hj
          exact sub_ne_zero.mpr (fun h => ne_of_gt hj (hα_inj h))
        have hc0 : c = 0 := by
          have hinv := congr_arg (Matrix.mulVec ((Matrix.vandermonde α)ᵀ)⁻¹) hmul
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
            Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
          exact hinv
        intro a; exact congr_fun hc0 a
      have hsub : Submodule.span K (Set.range (fun a : Fin k => vC (eS a).val)) ≤ V_C := by
        rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact Submodule.subset_span ⟨(eS a).val, hSJ2 (eS a).property, rfl⟩
      calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
        _ = Module.finrank K (Submodule.span K (Set.range (fun a : Fin k => vC (eS a).val))) :=
            (finrank_span_eq_card hLI_S).symm
        _ ≤ Module.finrank K V_C := Submodule.finrank_mono hsub
  rw [hspan_eq]
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq V_C V_U
  rw [hdisj_sub, finrank_bot, add_zero, hrank_C, hrank_U] at hadd
  omega

lemma matroidParityRank_eq (d : ℕ) (X : Finset (Fin (2 * d + 1) × Bool)) :
    let J1 := Finset.univ.filter fun j : Fin (2 * d + 1) =>
      ((j, false) ∈ X ∧ (j, true) ∉ X) ∨ ((j, false) ∉ X ∧ (j, true) ∈ X)
    let J2 := Finset.univ.filter fun j : Fin (2 * d + 1) =>
      (j, false) ∈ X ∧ (j, true) ∈ X
    matroidParityRank d X = J1.card + J2.card + min J2.card d := by
  apply matroidParityRankOver_eq ℚ d
  intro a b hab
  have hnat : a.val + 1 = b.val + 1 := Nat.cast_injective hab
  exact Fin.ext (by omega)

lemma matroidParityRankModP_eq (d : ℕ) (p : ℕ) [Fact p.Prime] (hp : 2 * d + 1 < p)
    (X : Finset (Fin (2 * d + 1) × Bool)) :
    let J1 := Finset.univ.filter fun j : Fin (2 * d + 1) =>
      ((j, false) ∈ X ∧ (j, true) ∉ X) ∨ ((j, false) ∉ X ∧ (j, true) ∈ X)
    let J2 := Finset.univ.filter fun j : Fin (2 * d + 1) =>
      (j, false) ∈ X ∧ (j, true) ∈ X
    matroidParityRankOver (ZMod p) d X = J1.card + J2.card + min J2.card d := by
  apply matroidParityRankOver_eq (ZMod p) d
  intro a b hab
  have ha : a.val + 1 < p := by omega
  have hb : b.val + 1 < p := by omega
  have hval := congr_arg ZMod.val hab
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact Fin.ext (by omega)

/-! ### Part 2: Linear-combination equivalence `P_MP(M_d, P_d) = S_{2d+1, d}` -/

private def constOneIneq (n : ℕ) : AffineIneq n where
  d := 1
  a := fun _ => 0

private lemma saExpr_linear_comb {n : ℕ} (y : Finset (Fin n) → ℝ) (I J : Finset (Fin n))
    (g : AffineIneq n) (ws : List (ℝ × AffineIneq n))
    (hd : g.d = (ws.map fun p => p.1 * p.2.d).sum)
    (ha : ∀ s : Fin n, g.a s = (ws.map fun p => p.1 * p.2.a s).sum) :
    saExpr g y I J = (ws.map fun p => p.1 * saExpr p.2 y I J).sum := by
  induction ws generalizing g with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hd ha ⊢
    simp [saExpr, hd, ha]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons] at hd ha ⊢
    let gRest : AffineIneq n :=
      { d := (ps.map fun q => q.1 * q.2.d).sum
        a := fun s => (ps.map fun q => q.1 * q.2.a s).sum }
    have hrest : saExpr gRest y I J = (ps.map fun q => q.1 * saExpr q.2 y I J).sum :=
      ih gRest rfl (fun _ => rfl)
    rw [← hrest]
    unfold saExpr
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [hd]
    simp only [gRest]
    have hsum_a : ∑ s : Fin n, g.a s * y (I ∪ K ∪ {s}) =
        p.1 * (∑ s : Fin n, p.2.a s * y (I ∪ K ∪ {s})) +
        ∑ s : Fin n, (ps.map fun q => q.1 * q.2.a s).sum * y (I ∪ K ∪ {s}) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ha s]; ring
    rw [hsum_a]; ring

private lemma saExpr_constOne_nonneg {n : ℕ} (hn : 1 ≤ n) (y : Finset (Fin n) → ℝ)
    (I J : Finset (Fin n))
    (h0 : 0 ≤ saExpr (AffineIneq.boxLower ⟨0, hn⟩) y I J)
    (h1 : 0 ≤ saExpr (AffineIneq.boxUpper ⟨0, hn⟩) y I J) :
    0 ≤ saExpr (constOneIneq n) y I J := by
  have heq : saExpr (constOneIneq n) y I J =
      saExpr (AffineIneq.boxLower ⟨0, hn⟩) y I J +
      saExpr (AffineIneq.boxUpper ⟨0, hn⟩) y I J := by
    have hlin := saExpr_linear_comb y I J (constOneIneq n)
      [(1, AffineIneq.boxLower ⟨0, hn⟩), (1, AffineIneq.boxUpper ⟨0, hn⟩)]
      (by simp [constOneIneq, AffineIneq.boxLower, AffineIneq.boxUpper])
      (fun s => by
        simp only [constOneIneq, AffineIneq.boxLower, AffineIneq.boxUpper, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
        split_ifs <;> ring)
    simpa using hlin
  linarith

private lemma localizingMatrix_linear_comb {n : ℕ} (r : ℕ) (y : Finset (Fin n) → ℝ)
    (g : AffineIneq n) (ws : List (ℝ × AffineIneq n))
    (hd : g.d = (ws.map fun p => p.1 * p.2.d).sum)
    (ha : ∀ s : Fin n, g.a s = (ws.map fun p => p.1 * p.2.a s).sum) :
    localizingMatrix r g y = (ws.map fun p => p.1 • localizingMatrix r p.2 y).sum := by
  induction ws generalizing g with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hd ha ⊢
    ext I J; simp [localizingMatrix, hd, ha]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons] at hd ha ⊢
    let gRest : AffineIneq n :=
      { d := (ps.map fun q => q.1 * q.2.d).sum
        a := fun s => (ps.map fun q => q.1 * q.2.a s).sum }
    have hrest : localizingMatrix r gRest y =
        (ps.map fun q => q.1 • localizingMatrix r q.2 y).sum := ih gRest rfl (fun _ => rfl)
    rw [← hrest]
    ext I J
    simp only [localizingMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gRest]
    rw [hd]
    have hsum_a : ∑ s : Fin n, g.a s * y (I.val ∪ J.val ∪ {s}) =
        p.1 * (∑ s : Fin n, p.2.a s * y (I.val ∪ J.val ∪ {s})) +
        ∑ s : Fin n, (ps.map fun q => q.1 * q.2.a s).sum * y (I.val ∪ J.val ∪ {s}) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ha s]; ring
    rw [hsum_a]; ring

private lemma posSemidef_list_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ms : List (Matrix ι ι ℝ)) (hMs : ∀ M ∈ Ms, M.PosSemidef) :
    Ms.sum.PosSemidef := by
  induction Ms with
  | nil => simpa using Matrix.PosSemidef.zero
  | cons M Ms ih =>
    rw [List.sum_cons]
    exact (hMs M (by simp)).add (ih fun N hN => hMs N (by simp [hN]))

private lemma localizingMatrix_constOne_psd {n : ℕ} (r : ℕ) (y : Finset (Fin n) → ℝ)
    (hM : (momentMatrix n r y).PosSemidef) :
    (localizingMatrix r (constOneIneq n) y).PosSemidef := by
  let emb : SubsetsLe n r → SubsetsLe n (r + 1) :=
    fun I => ⟨I.val, Nat.le_succ_of_le I.property⟩
  have heq : localizingMatrix r (constOneIneq n) y = (momentMatrix n r y).submatrix emb emb := by
    ext I J; simp [localizingMatrix, constOneIneq, momentMatrix, emb]
  rw [heq]
  exact hM.submatrix emb

private lemma pMP_ineq_decomp (d : ℕ) (g : AffineIneq (2 * d + 1))
    (hg : g ∈ (pMatroidParity d).ineqs) :
    ∃ ws : List (ℝ × AffineIneq (2 * d + 1)),
      (∀ p ∈ ws, 0 ≤ p.1 ∧ p.2 ∈ (sSymPolytope d).allIneqs) ∧
      g.d = (ws.map fun p => p.1 * p.2.d).sum ∧
      (∀ s : Fin (2 * d + 1), g.a s = (ws.map fun p => p.1 * p.2.a s).sum) := by
  classical
  simp only [pMatroidParity, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hg
  obtain ⟨X, rfl⟩ := hg
  set J1 : Finset (Fin (2 * d + 1)) := Finset.univ.filter fun j =>
    ((j, false) ∈ X ∧ (j, true) ∉ X) ∨ ((j, false) ∉ X ∧ (j, true) ∈ X)
  set J2 : Finset (Fin (2 * d + 1)) := Finset.univ.filter fun j =>
    (j, false) ∈ X ∧ (j, true) ∈ X
  have hrank : matroidParityRank d X = J1.card + J2.card + min J2.card d :=
    matroidParityRank_eq d X
  have ha_eq : ∀ s : Fin (2 * d + 1),
      (if (s, false) ∈ X then (1 : ℝ) else 0) + (if (s, true) ∈ X then (1 : ℝ) else 0) =
        (if s ∈ J1 then (1 : ℝ) else 0) + (if s ∈ J2 then (2 : ℝ) else 0) := by
    intro s
    by_cases hf : (s, false) ∈ X <;> by_cases ht : (s, true) ∈ X <;>
      simp [J1, J2, hf, ht] <;> ring
  have hsum_box : ∀ (S : Finset (Fin (2 * d + 1))) (c : ℝ),
      ((S.toList.map fun j => (c, AffineIneq.boxUpper j)).map fun p => p.1 * p.2.d).sum =
        c * (S.card : ℝ) ∧
      ∀ s : Fin (2 * d + 1),
        ((S.toList.map fun j => (c, AffineIneq.boxUpper j)).map fun p => p.1 * p.2.a s).sum =
          if s ∈ S then c else 0 := by
    intro S c
    constructor
    · simp only [List.map_map, Function.comp_def, AffineIneq.boxUpper, mul_one]
      have h1 : (S.toList.map (fun _ => c)).sum = ∑ _j ∈ S, c := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [h1, Finset.sum_const, nsmul_eq_mul]; ring
    · intro s
      rw [List.map_map]
      have h1 : (List.map ((fun p : ℝ × AffineIneq (2 * d + 1) => p.1 * p.2.a s) ∘
          fun j => (c, AffineIneq.boxUpper j)) S.toList).sum =
          ∑ j ∈ S, c * (if s = j then (1 : ℝ) else 0) := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [h1]
      simp [mul_ite, eq_comm]
  by_cases hle : J2.card ≤ d
  · refine ⟨(J1.toList.map fun j => ((1 : ℝ), AffineIneq.boxUpper j)) ++
      (J2.toList.map fun j => ((2 : ℝ), AffineIneq.boxUpper j)), ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append, List.mem_map] at hp
      rcases hp with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
      · exact ⟨by norm_num, boxUpper_mem_allIneqs _ j⟩
      · exact ⟨by norm_num, boxUpper_mem_allIneqs _ j⟩
    · simp only [List.map_append, List.sum_append, (hsum_box J1 1).1, (hsum_box J2 2).1, hrank,
        Nat.min_eq_left hle]
      push_cast; ring
    · intro s
      simp only [List.map_append, List.sum_append, (hsum_box J1 1).2 s, (hsum_box J2 2).2 s, ha_eq s]
  · let gJ2 : AffineIneq (2 * d + 1) :=
      { d := (d : ℝ) + (J2.card : ℝ), a := fun j => if j ∈ J2 then 2 else 0 }
    have hgJ2 : gJ2 ∈ (sSymPolytope d).allIneqs := by
      simp only [Relaxation01.allIneqs, List.mem_append, sSymPolytope, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and]
      right; exact ⟨J2, rfl⟩
    refine ⟨(1, gJ2) :: (J1.toList.map fun j => ((1 : ℝ), AffineIneq.boxUpper j)), ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨j, _, rfl⟩
      · exact ⟨by norm_num, hgJ2⟩
      · exact ⟨by norm_num, boxUpper_mem_allIneqs _ j⟩
    · simp only [List.map_cons, List.sum_cons, (hsum_box J1 1).1, hrank,
        Nat.min_eq_right (le_of_not_ge hle), gJ2]
      push_cast; ring
    · intro s
      simp only [List.map_cons, List.sum_cons, (hsum_box J1 1).2 s, ha_eq s, gJ2]
      ring

private lemma sSym_ineq_decomp (d : ℕ) (g : AffineIneq (2 * d + 1))
    (hg : g ∈ (sSymPolytope d).ineqs) :
    ∃ (g' : AffineIneq (2 * d + 1)) (c : ℝ),
      g' ∈ (pMatroidParity d).ineqs ∧ 0 ≤ c ∧
      g.d = g'.d + c * (constOneIneq (2 * d + 1)).d ∧
      (∀ s : Fin (2 * d + 1), g.a s = g'.a s + c * (constOneIneq (2 * d + 1)).a s) := by
  classical
  simp only [sSymPolytope, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hg
  obtain ⟨J, rfl⟩ := hg
  let X : Finset (Fin (2 * d + 1) × Bool) := J.product Finset.univ
  let g' : AffineIneq (2 * d + 1) :=
    { d := (matroidParityRank d X : ℝ)
      a := fun j =>
        (if (j, false) ∈ X then (1 : ℝ) else 0) + (if (j, true) ∈ X then (1 : ℝ) else 0) }
  have hg' : g' ∈ (pMatroidParity d).ineqs := by
    simp only [pMatroidParity, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨X, rfl⟩
  have hJ1 : (Finset.univ.filter fun j : Fin (2 * d + 1) =>
      ((j, false) ∈ X ∧ (j, true) ∉ X) ∨ ((j, false) ∉ X ∧ (j, true) ∈ X)) = ∅ := by
    ext j; simp [X]
  have hJ2 : (Finset.univ.filter fun j : Fin (2 * d + 1) =>
      (j, false) ∈ X ∧ (j, true) ∈ X) = J := by
    ext j; simp [X]
  have hrank : matroidParityRank d X = J.card + min J.card d := by
    have h := matroidParityRank_eq d X
    simp only [hJ1, hJ2, Finset.card_empty, zero_add] at h
    exact h
  refine ⟨g', ((d - min J.card d : ℕ) : ℝ), hg', Nat.cast_nonneg _, ?_, ?_⟩
  · simp only [g', constOneIneq, hrank, mul_one]
    have hmin_le : min J.card d ≤ d := min_le_right _ _
    rw [Nat.cast_sub hmin_le]; push_cast; ring
  · intro s
    by_cases hs : s ∈ J <;> simp [g', constOneIneq, X, hs] <;> ring

lemma pMatroidParity_polytope_eq (d : ℕ) :
    (pMatroidParity d).polytope = (sSymPolytope d).polytope := by
  ext z
  simp only [Relaxation01.polytope, Set.mem_setOf_eq, pMatroidParity, sSymPolytope,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  constructor
  · intro ⟨hcube, hMP⟩
    refine ⟨hcube, fun g hg => ?_⟩
    obtain ⟨g', c, hg', hc, hd, ha⟩ := sSym_ineq_decomp d g hg
    have hge : 0 ≤ g'.eval z := hMP g' hg'
    have heval : g.eval z = g'.eval z + c := by
      simp only [AffineIneq.eval, hd, constOneIneq, mul_one]
      have hsum : ∑ i, g.a i * z i = ∑ i, g'.a i * z i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ha i]; simp [constOneIneq]
      rw [hsum]; ring
    linarith
  · intro ⟨hcube, hSym⟩
    refine ⟨hcube, fun g hg => ?_⟩
    obtain ⟨ws, hws, hd, ha⟩ := pMP_ineq_decomp d g hg
    have heval : g.eval z = (ws.map fun p => p.1 * p.2.eval z).sum := by
      have hall : ∀ (l : List (ℝ × AffineIneq (2 * d + 1))),
          ((l.map fun p => p.1 * p.2.d).sum -
            ∑ i, (l.map fun p => p.1 * p.2.a i).sum * z i) =
            (l.map fun p => p.1 * p.2.eval z).sum := by
        intro l
        induction l with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, AffineIneq.eval] at ih ⊢
          have hs : ∑ i, (p.1 * p.2.a i + (ps.map fun q => q.1 * q.2.a i).sum) * z i =
              p.1 * (∑ i, p.2.a i * z i) +
              ∑ i, (ps.map fun q => q.1 * q.2.a i).sum * z i := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hs]; linarith
      have heval_lhs : g.eval z = g.d - ∑ i, g.a i * z i := rfl
      rw [heval_lhs, hd]
      have : ∑ i, g.a i * z i = ∑ i, (ws.map fun p => p.1 * p.2.a i).sum * z i :=
        Finset.sum_congr rfl fun i _ => by rw [ha i]
      rw [this, hall ws]
    rw [heval]
    refine List.sum_nonneg ?_
    intro r hr
    simp only [List.mem_map] at hr
    obtain ⟨p, hp, rfl⟩ := hr
    have ⟨hp0, hpmem⟩ := hws p hp
    refine mul_nonneg hp0 ?_
    simp only [Relaxation01.allIneqs, List.mem_append] at hpmem
    rcases hpmem with hbox | hsym
    · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hbox
      obtain ⟨i, hi | hi⟩ := hbox
      · rw [hi]; simp [AffineIneq.eval, AffineIneq.boxLower, (hcube i).1]
      · rw [hi]; simp [AffineIneq.eval, AffineIneq.boxUpper]; linarith [(hcube i).2]
    · exact hSym p.2 hsym

lemma pMatroidParity_saSet_eq (d t : ℕ) :
    saSet (pMatroidParity d) t = saSet (sSymPolytope d) t := by
  ext z
  simp only [saSet, Set.mem_setOf_eq]
  constructor <;> rintro ⟨y, hy0, hy1, hineq, _⟩
  · refine ⟨y, hy0, hy1, fun g hg I J hdisj hcard => ?_, by simp [sSymPolytope]⟩
    simp only [Relaxation01.allIneqs, List.mem_append] at hg
    rcases hg with hbox | hsym
    · exact hineq g (List.mem_append_left _ hbox) I J hdisj hcard
    · obtain ⟨g', c, hg', hc, hd, ha⟩ := sSym_ineq_decomp d g hsym
      have hlin := saExpr_linear_comb y I J g [(1, g'), (c, constOneIneq (2 * d + 1))]
        (by simp [hd]) (fun s => by simp [ha s])
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero] at hlin
      rw [hlin]
      have h1 : 0 ≤ saExpr g' y I J := hineq g' (List.mem_append_right _ hg') I J hdisj hcard
      have h2 : 0 ≤ saExpr (constOneIneq (2 * d + 1)) y I J :=
        saExpr_constOne_nonneg (by omega) y I J
          (hineq _ (boxLower_mem_allIneqs _ ⟨0, by omega⟩) I J hdisj hcard)
          (hineq _ (boxUpper_mem_allIneqs _ ⟨0, by omega⟩) I J hdisj hcard)
      nlinarith
  · refine ⟨y, hy0, hy1, fun g hg I J hdisj hcard => ?_, by simp [pMatroidParity]⟩
    simp only [Relaxation01.allIneqs, List.mem_append] at hg
    rcases hg with hbox | hmp
    · exact hineq g (List.mem_append_left _ hbox) I J hdisj hcard
    · obtain ⟨ws, hws, hd, ha⟩ := pMP_ineq_decomp d g hmp
      rw [saExpr_linear_comb y I J g ws hd ha]
      refine List.sum_nonneg ?_
      intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨p, hp, rfl⟩ := hr
      exact mul_nonneg (hws p hp).1 (hineq p.2 (hws p hp).2 I J hdisj hcard)

lemma pMatroidParity_lasSet_eq (d t : ℕ) :
    lasSet (pMatroidParity d) t = lasSet (sSymPolytope d) t := by
  ext z
  simp only [lasSet, Set.mem_setOf_eq]
  constructor <;> rintro ⟨y, hy0, hy1, hM, hineq, _⟩
  · refine ⟨y, hy0, hy1, hM, fun g hg => ?_, by simp [sSymPolytope]⟩
    simp only [Relaxation01.allIneqs, List.mem_append] at hg
    rcases hg with hbox | hsym
    · exact hineq g (List.mem_append_left _ hbox)
    · obtain ⟨g', c, hg', hc, hd, ha⟩ := sSym_ineq_decomp d g hsym
      have hlin := localizingMatrix_linear_comb t y g [(1, g'), (c, constOneIneq (2 * d + 1))]
        (by simp [hd]) (fun s => by simp [ha s])
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_smul, add_zero] at hlin
      rw [hlin]
      exact (hineq g' (List.mem_append_right _ hg')).add
        ((localizingMatrix_constOne_psd t y hM).smul hc)
  · refine ⟨y, hy0, hy1, hM, fun g hg => ?_, by simp [pMatroidParity]⟩
    simp only [Relaxation01.allIneqs, List.mem_append] at hg
    rcases hg with hbox | hmp
    · exact hineq g (List.mem_append_left _ hbox)
    · obtain ⟨ws, hws, hd, ha⟩ := pMP_ineq_decomp d g hmp
      rw [localizingMatrix_linear_comb t y g ws hd ha]
      refine posSemidef_list_sum _ ?_
      intro M hMmem
      simp only [List.mem_map] at hMmem
      obtain ⟨p, hp, rfl⟩ := hMmem
      exact (hineq p.2 (hws p hp).2).smul (hws p hp).1

lemma sSymPolytope_intHull_eq (d : ℕ) :
    (sSymPolytope d).intHull =
      {z : Fin (2 * d + 1) → ℝ | z ∈ unitCube (2 * d + 1) ∧ ∑ j, z j ≤ (d : ℝ)} := by
  unfold Relaxation01.intHull Relaxation01.intPoints
  rw [← convexHull_binary_card_le (2 * d + 1) d]
  congr 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Relaxation01.polytope, sSymPolytope,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  constructor
  · intro ⟨⟨_, hSym⟩, hbin⟩
    refine ⟨hbin, ?_⟩
    classical
    set J : Finset (Fin (2 * d + 1)) := Finset.univ.filter fun j => z j = 1
    have hsum : ∑ j : Fin (2 * d + 1), z j = (J.card : ℝ) := by
      calc ∑ j : Fin (2 * d + 1), z j
          = ∑ j : Fin (2 * d + 1), if z j = 1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases hbin j with h | h <;> simp [h]
        _ = (J.card : ℝ) := by simp [J, Finset.sum_boole]
    have hJ : 0 ≤ ({ d := (d : ℝ) + (J.card : ℝ), a := fun j => if j ∈ J then 2 else 0 } :
        AffineIneq (2 * d + 1)).eval z := by
      apply hSym
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨J, rfl⟩
    simp only [AffineIneq.eval] at hJ
    have hsumJ : ∑ j : Fin (2 * d + 1), (if j ∈ J then (2 : ℝ) else 0) * z j = 2 * (J.card : ℝ) := by
      calc ∑ j : Fin (2 * d + 1), (if j ∈ J then (2 : ℝ) else 0) * z j
          = ∑ j ∈ J, (2 : ℝ) * z j := by
            simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ j ∈ J, (2 : ℝ) := Finset.sum_congr rfl fun j hj => by
            rw [(Finset.mem_filter.mp hj).2, mul_one]
        _ = 2 * (J.card : ℝ) := by simp [mul_comm]
    linarith
  · intro ⟨hbin, hsum⟩
    refine ⟨⟨fun j => ?_, fun g hg => ?_⟩, hbin⟩
    · rcases hbin j with h | h <;> simp [h]
    · simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hg
      obtain ⟨J, rfl⟩ := hg
      simp only [AffineIneq.eval]
      have h1 : ∑ j : Fin (2 * d + 1), (if j ∈ J then (2 : ℝ) else 0) * z j =
          2 * ∑ j ∈ J, z j := by
        rw [Finset.mul_sum]
        calc ∑ j : Fin (2 * d + 1), (if j ∈ J then (2 : ℝ) else 0) * z j
            = ∑ j : Fin (2 * d + 1), if j ∈ J then 2 * z j else 0 := by
              refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          _ = ∑ j ∈ J, 2 * z j := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      have hle1 : ∑ j ∈ J, z j ≤ (J.card : ℝ) := by
        calc ∑ j ∈ J, z j ≤ ∑ _j ∈ J, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
              rcases hbin j with h | h <;> simp [h]
          _ = (J.card : ℝ) := by simp
      have hle2 : ∑ j ∈ J, z j ≤ (d : ℝ) := by
        calc ∑ j ∈ J, z j ≤ ∑ j : Fin (2 * d + 1), z j :=
              Finset.sum_le_univ_sum_of_nonneg fun j => by rcases hbin j with h | h <;> simp [h]
          _ ≤ (d : ℝ) := hsum
      linarith

lemma pMatroidParity_intHull_eq (d : ℕ) :
    (pMatroidParity d).intHull =
      {z : Fin (2 * d + 1) → ℝ | z ∈ unitCube (2 * d + 1) ∧ ∑ j, z j ≤ (d : ℝ)} := by
  have heq : (pMatroidParity d).intHull = (sSymPolytope d).intHull := by
    unfold Relaxation01.intHull Relaxation01.intPoints
    rw [pMatroidParity_polytope_eq]
  rw [heq, sSymPolytope_intHull_eq]

/-- Complete proof of Claim `C18` (`lem_matroid_parity_rank_and_lp`). -/
theorem lem_matroid_parity_rank_and_lp (d : ℕ) (_hd : 1 ≤ d) :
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
  ⟨fun X => ⟨matroidParityRank_eq d X, fun p _ hp => matroidParityRankModP_eq d p hp X⟩,
   pMatroidParity_polytope_eq d,
   pMatroidParity_saSet_eq d,
   pMatroidParity_lasSet_eq d,
   pMatroidParity_intHull_eq d,
   fun S hlo hhi => by
     rw [pMatroidParity_intHull_eq d] at hlo ⊢
     constructor
     · intro hEq z hz
       rw [hEq] at hz
       exact hz.2
     · intro hsum
       exact Set.Subset.antisymm (fun z hz => ⟨(hhi hz).1, hsum z hz⟩) hlo⟩

/-! ### Part 3: CG upper bound `cgRank (sSymPolytope d) ≤ d + 1` -/

private lemma sSym_cg_step (d : ℕ) :
    ∀ t : ℕ, ∀ S : Finset (Fin (2 * d + 1)), S.card = d + 1 + t →
      ∀ z ∈ iterClosure cgClosure (t + 1) (sSymPolytope d).polytope,
        ∑ j ∈ S, z j ≤ (d : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro S hScard z hz
    let cS : Fin (2 * d + 1) → ℤ := fun j => if j ∈ S then 1 else 0
    have hcS_sum : ∀ u : Fin (2 * d + 1) → ℝ, ∑ j : Fin (2 * d + 1), (cS j : ℝ) * u j = ∑ j ∈ S, u j := by
      intro u
      calc ∑ j : Fin (2 * d + 1), (cS j : ℝ) * u j
          = ∑ j : Fin (2 * d + 1), if j ∈ S then u j else 0 :=
            Finset.sum_congr rfl fun j _ => by simp only [cS]; split_ifs <;> simp
        _ = ∑ j ∈ S, u j := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hc : ∀ y ∈ (sSymPolytope d).polytope,
        ∑ j : Fin (2 * d + 1), (cS j : ℝ) * y j ≤ (d : ℝ) + 1 / 2 := by
      intro y hy
      have hS := hy.2.1 { d := (d : ℝ) + (S.card : ℝ), a := fun j => if j ∈ S then 2 else 0 } (by
        simp only [sSymPolytope, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
        exact ⟨S, rfl⟩)
      simp only [AffineIneq.eval, hScard] at hS
      have hsum2 : ∑ j : Fin (2 * d + 1), (if j ∈ S then (2 : ℝ) else 0) * y j =
          2 * ∑ j ∈ S, y j := by
        rw [Finset.mul_sum]
        calc ∑ j : Fin (2 * d + 1), (if j ∈ S then (2 : ℝ) else 0) * y j
            = ∑ j : Fin (2 * d + 1), if j ∈ S then 2 * y j else 0 :=
              Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          _ = ∑ j ∈ S, 2 * y j := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hcS_sum]
      push_cast at hS
      linarith
    have hround := hz.2 cS ((d : ℝ) + 1 / 2) hc
    have hfl : ⌊(d : ℝ) + 1 / 2⌋ = (d : ℤ) := by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    rw [hcS_sum, hfl] at hround
    simpa using hround
  | succ t ih =>
    intro S hScard z hz
    let cS : Fin (2 * d + 1) → ℤ := fun j => if j ∈ S then 1 else 0
    have hcS_sum : ∀ u : Fin (2 * d + 1) → ℝ, ∑ j : Fin (2 * d + 1), (cS j : ℝ) * u j = ∑ j ∈ S, u j := by
      intro u
      calc ∑ j : Fin (2 * d + 1), (cS j : ℝ) * u j
          = ∑ j : Fin (2 * d + 1), if j ∈ S then u j else 0 :=
            Finset.sum_congr rfl fun j _ => by simp only [cS]; split_ifs <;> simp
        _ = ∑ j ∈ S, u j := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hs1_pos : (0 : ℝ) < ((d + 1 + t : ℕ) : ℝ) := by positivity
    have hbound : ∀ y ∈ iterClosure cgClosure (t + 1) (sSymPolytope d).polytope,
        ∑ j : Fin (2 * d + 1), (cS j : ℝ) * y j ≤
          (d : ℝ) + (d : ℝ) / ((d + 1 + t : ℕ) : ℝ) := by
      intro y hy
      have hsum_erases : ∑ a ∈ S, ∑ j ∈ S.erase a, y j ≤ (S.card : ℝ) * (d : ℝ) := by
        calc ∑ a ∈ S, ∑ j ∈ S.erase a, y j
            ≤ ∑ _a ∈ S, (d : ℝ) := Finset.sum_le_sum fun a ha =>
              ih (S.erase a) (by rw [Finset.card_erase_of_mem ha, hScard]; omega) y hy
          _ = (S.card : ℝ) * (d : ℝ) := by simp
      have hdouble : ∑ a ∈ S, ∑ j ∈ S.erase a, y j = ((S.card - 1 : ℕ) : ℝ) * ∑ j ∈ S, y j := by
        have h1 : ∀ a ∈ S, ∑ j ∈ S.erase a, y j = (∑ j ∈ S, y j) - y a := fun a ha => by
          rw [Finset.sum_erase_eq_sub ha]
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hSc1 : 1 ≤ S.card := by omega
        rw [Nat.cast_sub hSc1]; push_cast; ring
      have hSc_sub : (S.card - 1 : ℕ) = d + 1 + t := by omega
      rw [hdouble, hSc_sub, hScard] at hsum_erases
      rw [hcS_sum]
      have hdiv : ∑ j ∈ S, y j ≤ (((d + 1 + (t + 1) : ℕ) : ℝ) * (d : ℝ)) / ((d + 1 + t : ℕ) : ℝ) :=
        (le_div_iff₀ hs1_pos).mpr (by linarith)
      have hident : (((d + 1 + (t + 1) : ℕ) : ℝ) * (d : ℝ)) / ((d + 1 + t : ℕ) : ℝ) =
          (d : ℝ) + (d : ℝ) / ((d + 1 + t : ℕ) : ℝ) := by
        field_simp; push_cast; ring
      linarith
    have hround := hz.2 cS ((d : ℝ) + (d : ℝ) / ((d + 1 + t : ℕ) : ℝ)) hbound
    have hfrac_lt : (d : ℝ) / ((d + 1 + t : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hs1_pos]; push_cast; linarith
    have hfrac_nn : 0 ≤ (d : ℝ) / ((d + 1 + t : ℕ) : ℝ) := by positivity
    have hfl : ⌊(d : ℝ) + (d : ℝ) / ((d + 1 + t : ℕ) : ℝ)⌋ = (d : ℤ) := by
      rw [Int.floor_eq_iff, Int.cast_natCast]; constructor <;> linarith
    rw [hcS_sum, hfl] at hround
    simpa using hround

private lemma sSym_cgRank_le (d : ℕ) : cgRank (sSymPolytope d) ≤ ((d + 1 : ℕ) : ℕ∞) := by
  apply hierarchyRank_le_of_eq
  apply Set.Subset.antisymm _ (intHull_subset_cgClosure _ _)
  intro z hz
  rw [sSymPolytope_intHull_eq]
  refine ⟨(iterClosure_antitone (fun _ => Set.inter_subset_left) _ (Nat.zero_le _) hz).1, ?_⟩
  have h := sSym_cg_step d d Finset.univ (by simp; omega) z hz
  simpa using h

/-! ### Part 4: Split and `LS_+` lower bounds (`≥ d + 1`) via layers `W̃_t` -/

private def wTilde (d t : ℕ) : Set (Fin (2 * d + 1) → ℝ) :=
  {w | (∀ j : Fin (2 * d + 1), w j = 0 ∨ w j = (1 : ℝ) / 2 ∨ w j = 1) ∧
       (Finset.univ.filter fun j : Fin (2 * d + 1) => w j = 1).card ≤ d - t}

private lemma wTilde_zero_subset (d : ℕ) : wTilde d 0 ⊆ (sSymPolytope d).polytope := by
  intro w ⟨hw, hones⟩
  classical
  refine ⟨fun j => ?_, fun g hg => ?_, by simp [sSymPolytope]⟩
  · rcases hw j with h0 | h12 | h1 <;> constructor <;> linarith
  · simp only [sSymPolytope, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hg
    obtain ⟨J, rfl⟩ := hg
    simp only [AffineIneq.eval]
    set O : Finset (Fin (2 * d + 1)) := Finset.univ.filter fun j => w j = 1
    have hsum : ∑ j : Fin (2 * d + 1), (if j ∈ J then (2 : ℝ) else 0) * w j ≤
        ((J ∩ O).card : ℝ) + (J.card : ℝ) := by
      have h1 : ∑ j : Fin (2 * d + 1), (if j ∈ J then (2 : ℝ) else 0) * w j =
          ∑ j ∈ J, 2 * w j := by
        calc ∑ j : Fin (2 * d + 1), (if j ∈ J then (2 : ℝ) else 0) * w j
            = ∑ j : Fin (2 * d + 1), if j ∈ J then 2 * w j else 0 :=
              Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          _ = ∑ j ∈ J, 2 * w j := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1]
      have h2 : ∑ j ∈ J, 2 * w j ≤ ∑ j ∈ J, ((if j ∈ O then (1 : ℝ) else 0) + 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rcases hw j with h0 | h12 | h1
        · simp [h0, O]
        · simp [h12, O]
        · simp [h1, O]; linarith
      calc ∑ j ∈ J, 2 * w j ≤ ∑ j ∈ J, ((if j ∈ O then (1 : ℝ) else 0) + 1) := h2
        _ = (∑ j ∈ J, if j ∈ O then (1 : ℝ) else 0) + ∑ _j ∈ J, (1 : ℝ) := Finset.sum_add_distrib
        _ = ((J ∩ O).card : ℝ) + (J.card : ℝ) := by
            simp [Finset.sum_boole, Finset.filter_mem_eq_inter]
    have hJO_le : (J ∩ O).card ≤ d := (Finset.card_le_card Finset.inter_subset_right).trans (by simpa [O] using hones)
    have hJO_real : ((J ∩ O).card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hJO_le
    linarith

private lemma wTilde_subset_split (d : ℕ) :
    ∀ t ≤ d, wTilde d t ⊆ iterClosure splitClosure t (sSymPolytope d).polytope := by
  intro t ht
  induction t with
  | zero => exact wTilde_zero_subset d
  | succ t ih =>
    have hmono : wTilde d (t + 1) ⊆ wTilde d t := fun w ⟨hw, hc⟩ => ⟨hw, hc.trans (by omega)⟩
    intro w hw
    have hwt : w ∈ iterClosure splitClosure t (sSymPolytope d).polytope := ih (by omega) (hmono hw)
    refine ⟨hwt, ?_⟩
    simp only [Set.mem_iInter]
    intro π _ π₀
    by_cases hin : w ∈ splitDisj π π₀
    · exact subset_convexHull ℝ _ ⟨hwt, hin⟩
    · -- πᵀ w ∈ (π₀, π₀ + 1), and since 2 w_j ∈ ℤ, 2 πᵀ w = 2 π₀ + 1 is odd!
      classical
      simp only [splitDisj, Set.mem_setOf_eq, not_or, not_le] at hin
      let twoW : Fin (2 * d + 1) → ℤ := fun j =>
        if w j = 1 then 2 else if w j = (1 : ℝ) / 2 then 1 else 0
      have htwoW : ∀ j, (twoW j : ℝ) = 2 * w j := fun j => by
        rcases hw.1 j with h0 | h12 | h1
        · have hne1 : w j ≠ 1 := by linarith
          have hne12 : w j ≠ 1 / 2 := by linarith
          simp [twoW, h0, hne1, hne12]
        · simp [twoW, h12]
        · simp [twoW, h1]
      have hsum2 : ((∑ j : Fin (2 * d + 1), π j * twoW j : ℤ) : ℝ) =
          2 * ∑ j : Fin (2 * d + 1), (π j : ℝ) * w j := by
        rw [Finset.mul_sum, Int.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Int.cast_mul, htwoW j]; ring
      have hodd : (∑ j : Fin (2 * d + 1), π j * twoW j) = 2 * π₀ + 1 := by
        have hlt1 : (2 * π₀ : ℝ) < ((∑ j, π j * twoW j : ℤ) : ℝ) := by rw [hsum2]; linarith [hin.1]
        have hlt2 : ((∑ j, π j * twoW j : ℤ) : ℝ) < (2 * π₀ + 2 : ℝ) := by rw [hsum2]; linarith [hin.2]
        have hi1 : 2 * π₀ < ∑ j, π j * twoW j := by exact_mod_cast hlt1
        have hi2 : ∑ j, π j * twoW j < 2 * π₀ + 2 := by exact_mod_cast hlt2
        omega
      -- There must be j* with w j* = 1/2 and π j* odd
      have hex : ∃ j : Fin (2 * d + 1), w j = (1 : ℝ) / 2 ∧ π j % 2 ≠ 0 := by
        by_contra hall
        push_neg at hall
        have heven : ∀ j : Fin (2 * d + 1), (π j * twoW j) % 2 = 0 := by
          intro j
          rcases hw.1 j with h0 | h12 | h1
          · have hne1 : w j ≠ 1 := by linarith
            have hne12 : w j ≠ 1 / 2 := by linarith
            simp [twoW, h0, hne1, hne12]
          · have hπ2 := hall j h12
            have hne1 : w j ≠ 1 := by linarith
            simp [twoW, h12, hne1, hπ2]
          · simp [twoW, h1]
        have hsum_even : (∑ j : Fin (2 * d + 1), π j * twoW j) % 2 = 0 := by
          rw [Finset.sum_int_mod]
          simp [heven]
        omega
      obtain ⟨jstar, hjstar_half, hjstar_odd⟩ := hex
      let wP : Fin (2 * d + 1) → ℝ := Function.update w jstar 1
      let wM : Fin (2 * d + 1) → ℝ := Function.update w jstar 0
      have hwP_mem : wP ∈ wTilde d t := by
        refine ⟨fun j => ?_, ?_⟩
        · by_cases hj : j = jstar
          · subst hj; right; right; simp [wP]
          · simp only [wP, Function.update_of_ne hj]; exact hw.1 j
        · have hsub : (Finset.univ.filter fun j => wP j = 1) ⊆
              insert jstar (Finset.univ.filter fun j => w j = 1) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
            by_cases hjj : j = jstar
            · left; exact hjj
            · right; simpa [wP, Function.update_of_ne hjj] using hj
          calc (Finset.univ.filter fun j => wP j = 1).card
              ≤ (insert jstar (Finset.univ.filter fun j => w j = 1)).card := Finset.card_le_card hsub
            _ ≤ (Finset.univ.filter fun j => w j = 1).card + 1 := Finset.card_insert_le _ _
            _ ≤ d - t := by have := hw.2; omega
      have hwM_mem : wM ∈ wTilde d t := by
        refine ⟨fun j => ?_, ?_⟩
        · by_cases hj : j = jstar
          · subst hj; left; simp [wM]
          · simp only [wM, Function.update_of_ne hj]; exact hw.1 j
        · have hsub : (Finset.univ.filter fun j => wM j = 1) ⊆
              (Finset.univ.filter fun j => w j = 1) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_cases hjj : j = jstar
            · subst hjj; simp [wM] at hj
            · simpa [wM, Function.update_of_ne hjj] using hj
          exact (Finset.card_le_card hsub).trans (hw.2.trans (by omega))
      have hint_disj : ∀ (u : Fin (2 * d + 1) → ℝ) (m : ℤ),
          (∑ j, (π j : ℝ) * u j = (m : ℝ)) → u ∈ splitDisj π π₀ := by
        intro u m hm
        simp only [splitDisj, Set.mem_ofPred_eq, hm]
        rcases le_or_gt m π₀ with hle | hgt
        · left; exact_mod_cast hle
        · right; have hge : π₀ + 1 ≤ m := by omega
          have hgeR : ((π₀ + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
          push_cast at hgeR; exact hgeR
      have hdotP : ∑ j : Fin (2 * d + 1), (π j : ℝ) * wP j =
          (((2 * π₀ + 1 + π jstar) / 2 : ℤ) : ℝ) := by
        have hdiff : ∑ j, (π j : ℝ) * wP j = (∑ j, (π j : ℝ) * w j) + (π jstar : ℝ) / 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jstar),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
          have heq : ∑ j ∈ Finset.univ.erase jstar, (π j : ℝ) * wP j =
              ∑ j ∈ Finset.univ.erase jstar, (π j : ℝ) * w j :=
            Finset.sum_congr rfl fun j hj => by simp only [wP, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [heq]; simp only [wP, Function.update_self, hjstar_half]; ring
        have h2div : (2 : ℤ) ∣ (2 * π₀ + 1 + π jstar) := by omega
        have hcast : (((2 * π₀ + 1 + π jstar) / 2 : ℤ) : ℝ) * 2 = ((2 * π₀ + 1 + π jstar : ℤ) : ℝ) := by
          exact_mod_cast Int.ediv_mul_cancel h2div
        have hsum_val : 2 * ∑ j, (π j : ℝ) * w j = ((2 * π₀ + 1 : ℤ) : ℝ) := by
          rw [← hsum2, hodd]
        push_cast at hcast hsum_val ⊢
        linarith
      have hdotM : ∑ j : Fin (2 * d + 1), (π j : ℝ) * wM j =
          (((2 * π₀ + 1 - π jstar) / 2 : ℤ) : ℝ) := by
        have hdiff : ∑ j, (π j : ℝ) * wM j = (∑ j, (π j : ℝ) * w j) - (π jstar : ℝ) / 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jstar),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
          have heq : ∑ j ∈ Finset.univ.erase jstar, (π j : ℝ) * wM j =
              ∑ j ∈ Finset.univ.erase jstar, (π j : ℝ) * w j :=
            Finset.sum_congr rfl fun j hj => by simp only [wM, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [heq]; simp only [wM, Function.update_self, hjstar_half]; ring
        have h2div : (2 : ℤ) ∣ (2 * π₀ + 1 - π jstar) := by omega
        have hcast : (((2 * π₀ + 1 - π jstar) / 2 : ℤ) : ℝ) * 2 = ((2 * π₀ + 1 - π jstar : ℤ) : ℝ) := by
          exact_mod_cast Int.ediv_mul_cancel h2div
        have hsum_val : 2 * ∑ j, (π j : ℝ) * w j = ((2 * π₀ + 1 : ℤ) : ℝ) := by
          rw [← hsum2, hodd]
        push_cast at hcast hsum_val ⊢
        linarith
      have hw_avg : w = ((1 : ℝ) / 2) • wP + ((1 : ℝ) / 2) • wM := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j = jstar
        · rw [hj]; simp [wP, wM, hjstar_half]
        · simp only [wP, wM, Function.update_of_ne hj]; ring
      rw [hw_avg]
      exact convex_convexHull ℝ (iterClosure splitClosure t (sSymPolytope d).polytope ∩ splitDisj π π₀)
        (subset_convexHull ℝ _ ⟨ih (by omega) hwP_mem, hint_disj wP _ hdotP⟩)
        (subset_convexHull ℝ _ ⟨ih (by omega) hwM_mem, hint_disj wM _ hdotM⟩)
        (by norm_num) (by norm_num) (by norm_num)

private lemma wTilde_subset_lsPlus (d : ℕ) :
    ∀ t ≤ d, wTilde d t ⊆ iterClosure lsPlusClosure t (sSymPolytope d).polytope := by
  intro t ht
  induction t with
  | zero => exact wTilde_zero_subset d
  | succ t ih =>
    have hmono : wTilde d (t + 1) ⊆ wTilde d t := fun w ⟨hw, hc⟩ => ⟨hw, hc.trans (by omega)⟩
    intro w hw
    classical
    have hwt : w ∈ iterClosure lsPlusClosure t (sSymPolytope d).polytope := ih (by omega) (hmono hw)
    have hcube : w ∈ unitCube (2 * d + 1) := fun j => by
      rcases hw.1 j with h0 | h12 | h1 <;> constructor <;> linarith
    let v0 : Option (Fin (2 * d + 1)) → ℝ := fun a =>
      match a with
      | none => 1
      | some i => w i
    let diagD : Option (Fin (2 * d + 1)) → ℝ := fun a =>
      match a with
      | none => 0
      | some i => w i * (1 - w i)
    let Y : Matrix (Option (Fin (2 * d + 1))) (Option (Fin (2 * d + 1))) ℝ :=
      Matrix.vecMulVec v0 v0 + Matrix.diagonal diagD
    have hYpsd : Y.PosSemidef := by
      have h1 : (Matrix.vecMulVec v0 v0).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext a b; simp [Matrix.vecMulVec_apply, mul_comm], fun u => ?_⟩
        have hq : star u ⬝ᵥ (Matrix.vecMulVec v0 v0).mulVec u = (∑ a, u a * v0 a) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.vecMulVec_apply, sq,
            Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hq]; exact sq_nonneg _
      have h2 : (Matrix.diagonal diagD).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro a; cases a with
        | none => simp [diagD]
        | some i => simp only [diagD]; exact mul_nonneg (hcube i).1 (by linarith [(hcube i).2])
      exact h1.add h2
    have hYsymm : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hYpsd.1
    refine ⟨hwt, Y, ⟨hcube, hYsymm, by simp [Y, v0, diagD, Matrix.vecMulVec_apply],
      fun i => ⟨by simp [Y, v0, diagD, Matrix.vecMulVec_apply],
        by simp only [Y, v0, diagD, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply_eq]; ring⟩,
      ?_, ?_⟩, hYpsd⟩
    · intro i
      rcases hw.1 i with h0 | h12 | h1
      · refine ⟨w, hwt, fun j => ?_⟩
        by_cases hji : j = i
        · subst hji; simp [Y, v0, diagD, Matrix.vecMulVec_apply, h0]
        · simp [Y, v0, diagD, Matrix.vecMulVec_apply, h0, hji]
      · let wP : Fin (2 * d + 1) → ℝ := Function.update w i 1
        have hwP : wP ∈ wTilde d t := by
          refine ⟨fun j => ?_, ?_⟩
          · by_cases hj : j = i
            · rw [hj]; right; right; simp [wP]
            · simp only [wP, Function.update_of_ne hj]; exact hw.1 j
          · have hsub : (Finset.univ.filter fun j => wP j = 1) ⊆
                insert i (Finset.univ.filter fun j => w j = 1) := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
              by_cases hji : j = i
              · left; exact hji
              · right; simpa [wP, Function.update_of_ne hji] using hj
            calc (Finset.univ.filter fun j => wP j = 1).card
                ≤ (insert i (Finset.univ.filter fun j => w j = 1)).card := Finset.card_le_card hsub
              _ ≤ (Finset.univ.filter fun j => w j = 1).card + 1 := Finset.card_insert_le _ _
              _ ≤ d - t := by have := hw.2; omega
        refine ⟨wP, ih (by omega) hwP, fun j => ?_⟩
        by_cases hji : j = i
        · rw [hji]
          simp only [Y, v0, diagD, wP, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply_eq,
            Function.update_self, h12]
          ring
        · simp only [Y, v0, diagD, wP, Matrix.add_apply, Matrix.vecMulVec_apply,
            Matrix.diagonal_apply_ne _ (show (some j : Option (Fin (2 * d + 1))) ≠ some i by simp [hji]),
            Function.update_of_ne hji, h12, add_zero]
          ring
      · refine ⟨w, hwt, fun j => ?_⟩
        by_cases hji : j = i
        · subst hji; simp [Y, v0, diagD, Matrix.vecMulVec_apply, h1]
        · simp [Y, v0, diagD, Matrix.vecMulVec_apply, h1, hji]
    · intro i
      rcases hw.1 i with h0 | h12 | h1
      · refine ⟨w, hwt, fun j => ?_⟩
        by_cases hji : j = i
        · subst hji; simp [Y, v0, diagD, Matrix.vecMulVec_apply, h0]
        · simp [Y, v0, diagD, Matrix.vecMulVec_apply, h0, hji]
      · let wM : Fin (2 * d + 1) → ℝ := Function.update w i 0
        have hwM : wM ∈ wTilde d t := by
          refine ⟨fun j => ?_, ?_⟩
          · by_cases hj : j = i
            · rw [hj]; left; simp [wM]
            · simp only [wM, Function.update_of_ne hj]; exact hw.1 j
          · have hsub : (Finset.univ.filter fun j => wM j = 1) ⊆
                (Finset.univ.filter fun j => w j = 1) := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              by_cases hji : j = i
              · rw [hji] at hj; simp [wM] at hj
              · simpa [wM, Function.update_of_ne hji] using hj
            exact (Finset.card_le_card hsub).trans (hw.2.trans (by omega))
        refine ⟨wM, ih (by omega) hwM, fun j => ?_⟩
        by_cases hji : j = i
        · rw [hji]
          simp only [Y, v0, diagD, wM, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply_eq,
            Matrix.diagonal_apply_ne _ (show (some i : Option (Fin (2 * d + 1))) ≠ none by simp),
            Function.update_self, h12]
          ring
        · simp only [Y, v0, diagD, wM, Matrix.add_apply, Matrix.vecMulVec_apply,
            Matrix.diagonal_apply_ne _ (show (some j : Option (Fin (2 * d + 1))) ≠ none by simp),
            Matrix.diagonal_apply_ne _ (show (some j : Option (Fin (2 * d + 1))) ≠ some i by simp [hji]),
            Function.update_of_ne hji, h12, add_zero]
          ring
      · refine ⟨w, hwt, fun j => ?_⟩
        by_cases hji : j = i
        · subst hji; simp [Y, v0, diagD, Matrix.vecMulVec_apply, h1]
        · simp [Y, v0, diagD, Matrix.vecMulVec_apply, h1, hji]

private lemma halfVec_mem_wTilde (d : ℕ) : halfVec (2 * d + 1) ∈ wTilde d d := by
  refine ⟨fun _ => Or.inr (Or.inl rfl), ?_⟩
  have hempty : (Finset.univ.filter fun j : Fin (2 * d + 1) => halfVec (2 * d + 1) j = 1) = ∅ := by
    ext j; simp [halfVec]
  simp [hempty]

private lemma halfVec_notMem_sSym_intHull (d : ℕ) :
    halfVec (2 * d + 1) ∉ (sSymPolytope d).intHull := by
  rw [sSymPolytope_intHull_eq]
  intro ⟨_, hsum⟩
  simp only [halfVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

/-! ### Part 5: Uniform binary moments, `SA` lower bound (`≥ d + 1`), and Lasserre lower bound -/

private def boolBit (b : Bool) : ℝ := if b then 1 else 0
private def boolSpin (b : Bool) : ℝ := if b then 1 else -1

private def unifMom (m : ℕ) (A : Finset (Fin m)) : ℝ :=
  ((2 : ℝ)⁻¹ ^ m) * ∑ x : Fin m → Bool, ∏ i ∈ A, boolBit (x i)

private lemma unifMom_eq_inv_pow (m : ℕ) (A : Finset (Fin m)) :
    unifMom m A = (2 : ℝ)⁻¹ ^ A.card := by
  unfold unifMom
  have hprod : ∑ x : Fin m → Bool, ∏ i ∈ A, boolBit (x i) =
      ∏ i : Fin m, ∑ b : Bool, (if i ∈ A then boolBit b else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.prod_filter]
    simp
  rw [hprod]
  have hfact : ∀ i : Fin m, ∑ b : Bool, (if i ∈ A then boolBit b else (1 : ℝ)) =
      if i ∈ A then 1 else 2 := fun i => by split_ifs <;> simp [boolBit] <;> norm_num
  simp_rw [hfact]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hcard : (Finset.univ.filter fun i : Fin m => i ∉ A).card = m - A.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (p := fun i => i ∈ A)
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
    omega
  rw [hcard]
  have hle : A.card ≤ m := by simpa using Finset.card_le_univ A
  calc (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ (m - A.card)
      = (2 : ℝ)⁻¹ ^ (A.card + (m - A.card)) * (2 : ℝ) ^ (m - A.card) := by rw [Nat.add_sub_of_le hle]
    _ = (2 : ℝ)⁻¹ ^ A.card * ((2 : ℝ)⁻¹ ^ (m - A.card) * (2 : ℝ) ^ (m - A.card)) := by rw [pow_add]; ring
    _ = (2 : ℝ)⁻¹ ^ A.card := by rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]

private lemma unifMom_saExpr (m : ℕ) (g : AffineIneq m) (I J : Finset (Fin m)) :
    saExpr g (unifMom m) I J =
      ((2 : ℝ)⁻¹ ^ m) * ∑ x : Fin m → Bool,
        (∏ i ∈ I, boolBit (x i)) * (∏ j ∈ J, (1 - boolBit (x j))) * g.eval (fun i => boolBit (x i)) := by
  have hbin_mul : ∀ (x : Fin m → Bool) (A B : Finset (Fin m)),
      (∏ i ∈ A, boolBit (x i)) * (∏ i ∈ B, boolBit (x i)) = ∏ i ∈ A ∪ B, boolBit (x i) := by
    intro x A B
    have hsq : ∀ i : Fin m, boolBit (x i) * boolBit (x i) = boolBit (x i) := fun i => by
      cases x i <;> simp [boolBit]
    rw [← Finset.prod_union_inter]
    have hinter : (∏ i ∈ A ∩ B, boolBit (x i)) * (∏ i ∈ A ∩ B, boolBit (x i)) =
        ∏ i ∈ A ∩ B, boolBit (x i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hsq i
    calc (∏ i ∈ A ∪ B, boolBit (x i)) * (∏ i ∈ A ∩ B, boolBit (x i))
        = (∏ i ∈ (A ∪ B) \ (A ∩ B), boolBit (x i)) * (∏ i ∈ A ∩ B, boolBit (x i)) *
            (∏ i ∈ A ∩ B, boolBit (x i)) := by rw [Finset.prod_sdiff Finset.inter_subset_union]
      _ = (∏ i ∈ (A ∪ B) \ (A ∩ B), boolBit (x i)) *
            ((∏ i ∈ A ∩ B, boolBit (x i)) * (∏ i ∈ A ∩ B, boolBit (x i))) := by ring
      _ = (∏ i ∈ (A ∪ B) \ (A ∩ B), boolBit (x i)) * (∏ i ∈ A ∩ B, boolBit (x i)) := by rw [hinter]
      _ = ∏ i ∈ A ∪ B, boolBit (x i) := Finset.prod_sdiff Finset.inter_subset_union
  unfold saExpr
  have hinner : ∀ K ∈ J.powerset,
      g.d * unifMom m (I ∪ K) - ∑ r : Fin m, g.a r * unifMom m (I ∪ K ∪ {r}) =
        ((2 : ℝ)⁻¹ ^ m) * ∑ x : Fin m → Bool,
          (∏ i ∈ I, boolBit (x i)) * (∏ j ∈ K, boolBit (x j)) * g.eval (fun i => boolBit (x i)) := by
    intro K _
    simp only [unifMom, AffineIneq.eval]
    have h2 : ∑ r : Fin m, g.a r * ((2 : ℝ)⁻¹ ^ m * ∑ x : Fin m → Bool, ∏ i ∈ I ∪ K ∪ {r}, boolBit (x i)) =
        (2 : ℝ)⁻¹ ^ m * ∑ x : Fin m → Bool,
          (∑ r : Fin m, g.a r * boolBit (x r)) * (∏ i ∈ I ∪ K, boolBit (x i)) := by
      rw [Finset.mul_sum]
      trans ∑ r : Fin m, ∑ x : Fin m → Bool,
          (2 : ℝ)⁻¹ ^ m * (g.a r * boolBit (x r)) * (∏ i ∈ I ∪ K, boolBit (x i))
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hr : ∏ i ∈ I ∪ K ∪ {r}, boolBit (x i) = (∏ i ∈ I ∪ K, boolBit (x i)) * boolBit (x r) := by
          simpa using (hbin_mul x (I ∪ K) {r}).symm
        rw [hr]; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    rw [h2, ← mul_assoc, mul_comm g.d _, mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hbin_mul x I K]; ring
  calc ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
        (g.d * unifMom m (I ∪ K) - ∑ r, g.a r * unifMom m (I ∪ K ∪ {r}))
      = ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
          ((2 : ℝ)⁻¹ ^ m * ∑ x : Fin m → Bool,
            (∏ i ∈ I, boolBit (x i)) * (∏ j ∈ K, boolBit (x j)) * g.eval (fun i => boolBit (x i))) :=
        Finset.sum_congr rfl fun K hK => by rw [hinner K hK]
    _ = (2 : ℝ)⁻¹ ^ m * ∑ x : Fin m → Bool,
          (∏ i ∈ I, boolBit (x i)) *
          (∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * ∏ j ∈ K, boolBit (x j)) *
          g.eval (fun i => boolBit (x i)) := by
        rw [Finset.mul_sum]
        trans ∑ K ∈ J.powerset, ∑ x : Fin m → Bool,
            (2 : ℝ)⁻¹ ^ m * ((∏ i ∈ I, boolBit (x i)) *
              ((-1 : ℝ) ^ K.card * ∏ j ∈ K, boolBit (x j)) * g.eval (fun i => boolBit (x i)))
        · refine Finset.sum_congr rfl fun K _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    _ = (2 : ℝ)⁻¹ ^ m * ∑ x : Fin m → Bool,
          (∏ i ∈ I, boolBit (x i)) * (∏ j ∈ J, (1 - boolBit (x j))) *
          g.eval (fun i => boolBit (x i)) := by
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        have hprod : ∏ j ∈ J, (1 - boolBit (x j)) =
            ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * ∏ j ∈ K, boolBit (x j) := by
          have h1 := Finset.prod_add (fun j => -boolBit (x j)) (fun _ : Fin m => (1 : ℝ)) J
          have hsub_eq : ∏ j ∈ J, (1 - boolBit (x j)) = ∏ j ∈ J, (-boolBit (x j) + 1) :=
            Finset.prod_congr rfl fun j _ => by ring
          rw [hsub_eq, h1]
          refine Finset.sum_congr rfl fun K _ => ?_
          simp [Finset.prod_neg]
        rw [hprod]

private lemma halfVec_mem_sSym_sa (d : ℕ) :
    halfVec (2 * d + 1) ∈ saSet (sSymPolytope d) d := by
  let m := 2 * d + 1
  refine ⟨unifMom m, by simp [unifMom_eq_inv_pow],
    fun i => by simp [unifMom_eq_inv_pow, halfVec], ?_, by simp [sSymPolytope]⟩
  intro g hg I J hdisj hcard
  rw [unifMom_saExpr]
  refine mul_nonneg (by positivity) ?_
  simp only [Relaxation01.allIneqs, List.mem_append] at hg
  rcases hg with hbox | hsym
  · refine Finset.sum_nonneg fun x _ => ?_
    have h1 : 0 ≤ ∏ i ∈ I, boolBit (x i) := Finset.prod_nonneg fun i _ => by cases x i <;> simp [boolBit]
    have h2 : 0 ≤ ∏ j ∈ J, (1 - boolBit (x j)) := Finset.prod_nonneg fun j _ => by cases x j <;> simp [boolBit]
    have h3 : 0 ≤ g.eval (fun i => boolBit (x i)) := by
      simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hbox
      obtain ⟨i, rfl | rfl⟩ := hbox
      · simp only [AffineIneq.eval, AffineIneq.boxLower, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_sub, neg_neg]
        cases x i <;> simp [boolBit]
      · simp only [AffineIneq.eval, AffineIneq.boxUpper, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        cases x i <;> simp [boolBit]
    exact mul_nonneg (mul_nonneg h1 h2) h3
  · simp only [sSymPolytope, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hsym
    obtain ⟨S, rfl⟩ := hsym
    -- Rewrite g_S.eval(x) = d - ∑_{r ∈ S} boolSpin(x r)
    have heval : ∀ x : Fin m → Bool,
        ({ d := (d : ℝ) + (S.card : ℝ), a := fun j => if j ∈ S then 2 else 0 } : AffineIneq m).eval
          (fun i => boolBit (x i)) = (d : ℝ) - ∑ r ∈ S, boolSpin (x r) := by
      intro x
      simp only [AffineIneq.eval]
      have h1 : ∑ i : Fin m, (if i ∈ S then (2 : ℝ) else 0) * boolBit (x i) =
          ∑ r ∈ S, (1 + boolSpin (x r)) := by
        calc ∑ i : Fin m, (if i ∈ S then (2 : ℝ) else 0) * boolBit (x i)
            = ∑ i : Fin m, if i ∈ S then 2 * boolBit (x i) else 0 :=
              Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          _ = ∑ r ∈ S, 2 * boolBit (x r) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ r ∈ S, (1 + boolSpin (x r)) := Finset.sum_congr rfl fun r _ => by
              cases x r <;> simp [boolBit, boolSpin] <;> norm_num
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    dsimp only [m] at heval ⊢
    simp_rw [heval]
    let w : (Fin m → Bool) → ℝ := fun x => (∏ i ∈ I, boolBit (x i)) * (∏ j ∈ J, (1 - boolBit (x j)))
    have hw_nn : ∀ x, 0 ≤ w x := fun x => mul_nonneg
      (Finset.prod_nonneg fun i _ => by cases x i <;> simp [boolBit])
      (Finset.prod_nonneg fun j _ => by cases x j <;> simp [boolBit])
    -- For r ∉ I ∪ J, ∑_x w x * boolSpin (x r) = 0 by flipping bit r!
    have hflip_zero : ∀ r : Fin m, r ∉ I → r ∉ J →
        ∑ x : Fin m → Bool, w x * boolSpin (x r) = 0 := by
      intro r hrI hrJ
      let flip : (Fin m → Bool) → (Fin m → Bool) := fun x => Function.update x r (!(x r))
      have hflip_inv : Function.Involutive flip := fun x => by
        ext i; by_cases hi : i = r <;> simp [flip, hi]
      have hsum_eq : ∑ x : Fin m → Bool, w (flip x) * boolSpin (flip x r) =
          ∑ x : Fin m → Bool, w x * boolSpin (x r) :=
        Equiv.sum_comp hflip_inv.toPerm (fun x => w x * boolSpin (x r))
      have hneg : ∀ x : Fin m → Bool, w (flip x) * boolSpin (flip x r) = -(w x * boolSpin (x r)) := by
        intro x
        have hw_eq : w (flip x) = w x := by
          simp only [w]
          congr 1
          · exact Finset.prod_congr rfl fun i hi => by
              have hne : i ≠ r := fun h => hrI (h ▸ hi)
              simp [flip, Function.update_of_ne hne]
          · exact Finset.prod_congr rfl fun j hj => by
              have hne : j ≠ r := fun h => hrJ (h ▸ hj)
              simp [flip, Function.update_of_ne hne]
        have hs_neg : boolSpin (flip x r) = -boolSpin (x r) := by
          simp only [flip, Function.update_self]; cases x r <;> simp [boolSpin]
        rw [hw_eq, hs_neg]; ring
      simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
      linarith
    have hsplit : ∑ x : Fin m → Bool, w x * ((d : ℝ) - ∑ r ∈ S, boolSpin (x r)) =
        ∑ x : Fin m → Bool, w x * (d : ℝ) - ∑ r ∈ S, ∑ x : Fin m → Bool, w x * boolSpin (x r) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
    rw [hsplit]
    -- For r ∈ S: if r ∈ I, boolSpin(x r) ≤ 1; if r ∈ J, w x * boolSpin(x r) = -w x ≤ 0; else sum = 0!
    have hle_S : ∑ r ∈ S, ∑ x : Fin m → Bool, w x * boolSpin (x r) ≤
        ∑ x : Fin m → Bool, w x * (d : ℝ) := by
      have hterm : ∀ r ∈ S, ∑ x : Fin m → Bool, w x * boolSpin (x r) ≤
          if r ∈ I then ∑ x : Fin m → Bool, w x else 0 := by
        intro r _
        by_cases hrI : r ∈ I
        · simp only [hrI, if_true]
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 : boolSpin (x r) ≤ 1 := by cases x r <;> simp [boolSpin]
          nlinarith [hw_nn x]
        · simp only [hrI, if_false]
          by_cases hrJ : r ∈ J
          · refine Finset.sum_nonpos fun x _ => ?_
            cases hxr : x r
            · have : boolSpin false = -1 := rfl
              rw [this]; nlinarith [hw_nn x]
            · -- Since r ∈ J and x r = true, 1 - boolBit (x r) = 0, so w x = 0!
              have hw0 : w x = 0 := by
                simp only [w]
                have h0 : ∏ j ∈ J, (1 - boolBit (x j)) = 0 :=
                  Finset.prod_eq_zero hrJ (by simp [hxr, boolBit])
                rw [h0, mul_zero]
              rw [hw0, zero_mul]
          · rw [hflip_zero r hrI hrJ]
      calc ∑ r ∈ S, ∑ x : Fin m → Bool, w x * boolSpin (x r)
          ≤ ∑ r ∈ S, (if r ∈ I then ∑ x : Fin m → Bool, w x else 0) := Finset.sum_le_sum hterm
        _ = ((S ∩ I).card : ℝ) * ∑ x : Fin m → Bool, w x := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * ∑ x : Fin m → Bool, w x := by
            have hSI : (S ∩ I).card ≤ d :=
              (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSI) (Finset.sum_nonneg fun x _ => hw_nn x)
        _ = ∑ x : Fin m → Bool, w x * (d : ℝ) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
    linarith

/-! ### Part 6: Fourier analysis on `{0, 1}^m` for the Lasserre lower bound -/

private def chiProd {m : ℕ} (x : Fin m → Bool) (A : Finset (Fin m)) : ℝ :=
  ∏ i ∈ A, boolSpin (x i)

private lemma chiProd_mul {m : ℕ} (x : Fin m → Bool) (A B : Finset (Fin m)) :
    chiProd x A * chiProd x B = chiProd x (symmDiff A B) := by
  classical
  unfold chiProd
  have hsq : ∀ i : Fin m, boolSpin (x i) * boolSpin (x i) = 1 := fun i => by
    cases x i <;> simp [boolSpin]
  rw [← Finset.prod_union_inter]
  have hinter : (∏ i ∈ A ∩ B, boolSpin (x i)) * (∏ i ∈ A ∩ B, boolSpin (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hsq i
  have hsd : symmDiff A B = (A ∪ B) \ (A ∩ B) := by
    ext i; simp [symmDiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
  rw [hsd]
  calc (∏ i ∈ A ∪ B, boolSpin (x i)) * (∏ i ∈ A ∩ B, boolSpin (x i))
      = (∏ i ∈ (A ∪ B) \ (A ∩ B), boolSpin (x i)) * (∏ i ∈ A ∩ B, boolSpin (x i)) *
          (∏ i ∈ A ∩ B, boolSpin (x i)) := by rw [Finset.prod_sdiff Finset.inter_subset_union]
    _ = (∏ i ∈ (A ∪ B) \ (A ∩ B), boolSpin (x i)) *
          ((∏ i ∈ A ∩ B, boolSpin (x i)) * (∏ i ∈ A ∩ B, boolSpin (x i))) := by ring
    _ = ∏ i ∈ (A ∪ B) \ (A ∩ B), boolSpin (x i) := by rw [hinter, mul_one]

private lemma sum_chiProd_eq {m : ℕ} (C : Finset (Fin m)) :
    ∑ x : Fin m → Bool, chiProd x C = if C = ∅ then (2 : ℝ) ^ m else 0 := by
  classical
  unfold chiProd
  have hprod : ∑ x : Fin m → Bool, ∏ i ∈ C, boolSpin (x i) =
      ∏ i : Fin m, ∑ b : Bool, (if i ∈ C then boolSpin b else (1 : ℝ)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.prod_filter]; simp
  rw [hprod]
  have hfact : ∀ i : Fin m, ∑ b : Bool, (if i ∈ C then boolSpin b else (1 : ℝ)) =
      if i ∈ C then 0 else 2 := fun i => by split_ifs <;> simp [boolSpin] <;> norm_num
  simp_rw [hfact]
  by_cases hC : C = ∅
  · subst hC; simp
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hC
    rw [if_neg hC]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private lemma chiProd_orthog {m : ℕ} (A B : Finset (Fin m)) :
    ∑ x : Fin m → Bool, chiProd x A * chiProd x B = if A = B then (2 : ℝ) ^ m else 0 := by
  simp_rw [chiProd_mul, sum_chiProd_eq]
  have hiff : symmDiff A B = ∅ ↔ A = B := by rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
  simp [hiff]

private lemma sum_chiProd_dual {m : ℕ} (x y : Fin m → Bool) :
    ∑ A : Finset (Fin m), chiProd x A * chiProd y A = if x = y then (2 : ℝ) ^ m else 0 := by
  classical
  have hprod : ∑ A : Finset (Fin m), chiProd x A * chiProd y A =
      ∏ i : Fin m, (1 + boolSpin (x i) * boolSpin (y i)) := by
    have h1 := Finset.prod_add (fun i => boolSpin (x i) * boolSpin (y i)) (fun _ : Fin m => (1 : ℝ))
      Finset.univ
    have hcomm : ∏ i : Fin m, (1 + boolSpin (x i) * boolSpin (y i)) =
        ∏ i : Fin m, (boolSpin (x i) * boolSpin (y i) + 1) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [hcomm, h1]
    have hpow : (Finset.univ : Finset (Fin m)).powerset = Finset.univ := by ext A; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp [chiProd, Finset.prod_mul_distrib]
  rw [hprod]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have h2 : ∀ i : Fin m, 1 + boolSpin (x i) * boolSpin (x i) = 2 := fun i => by
      cases x i <;> simp [boolSpin] <;> norm_num
    simp [h2]
  · rw [if_neg hxy]
    have hex : ∃ i : Fin m, x i ≠ y i := by
      by_contra hall; push_neg at hall; exact hxy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hx : x i₀ <;> cases hy : y i₀ <;> simp_all [boolSpin]

private def fourierCoeff {m : ℕ} (p : (Fin m → Bool) → ℝ) (A : Finset (Fin m)) : ℝ :=
  ((2 : ℝ)⁻¹ ^ m) * ∑ x : Fin m → Bool, p x * chiProd x A

private lemma fourier_inversion {m : ℕ} (p : (Fin m → Bool) → ℝ) (x : Fin m → Bool) :
    p x = ∑ A : Finset (Fin m), fourierCoeff p A * chiProd x A := by
  unfold fourierCoeff
  symm
  calc ∑ A : Finset (Fin m), ((2 : ℝ)⁻¹ ^ m * ∑ y : Fin m → Bool, p y * chiProd y A) * chiProd x A
      = (2 : ℝ)⁻¹ ^ m * ∑ y : Fin m → Bool, p y * ∑ A : Finset (Fin m), chiProd x A * chiProd y A := by
        rw [Finset.mul_sum]
        trans ∑ A : Finset (Fin m), ∑ y : Fin m → Bool,
            (2 : ℝ)⁻¹ ^ m * (p y * (chiProd x A * chiProd y A))
        · refine Finset.sum_congr rfl fun A _ => ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = (2 : ℝ)⁻¹ ^ m * (p x * (2 : ℝ) ^ m) := by
        congr 1
        simp_rw [sum_chiProd_dual]
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro h; exact absurd (Finset.mem_univ x) h
    _ = p x := by
        rw [mul_comm (p x), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]

private lemma fourier_parseval {m : ℕ} (p : (Fin m → Bool) → ℝ) :
    ((2 : ℝ)⁻¹ ^ m) * ∑ x : Fin m → Bool, (p x) ^ 2 =
      ∑ A : Finset (Fin m), (fourierCoeff p A) ^ 2 := by
  have h1 : ∑ x : Fin m → Bool, (p x) ^ 2 =
      ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
        fourierCoeff p A * fourierCoeff p B * ∑ x : Fin m → Bool, chiProd x A * chiProd x B := by
    have hexp : ∀ x, (p x) ^ 2 =
        ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
          fourierCoeff p A * fourierCoeff p B * (chiProd x A * chiProd x B) := fun x => by
      conv_lhs => rw [sq, fourier_inversion p x]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum]
  rw [h1]
  simp_rw [chiProd_orthog]
  have hdiag : ∀ A : Finset (Fin m),
      ∑ B : Finset (Fin m), fourierCoeff p A * fourierCoeff p B * (if A = B then (2 : ℝ) ^ m else 0) =
        (fourierCoeff p A) ^ 2 * (2 : ℝ) ^ m := by
    intro A
    rw [Finset.sum_eq_single A]
    · simp [sq]
    · intro B _ hBA; simp [Ne.symm hBA]
    · intro h; exact absurd (Finset.mem_univ A) h
  simp_rw [hdiag, ← Finset.sum_mul]
  rw [mul_comm _ ((2 : ℝ) ^ m), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]

private lemma fourier_deg_vanish {m t : ℕ} (v : SubsetsLe m t → ℝ)
    (A : Finset (Fin m)) (hA : t < A.card) :
    fourierCoeff (fun x => ∑ B : SubsetsLe m t, v B * ∏ i ∈ B.val, boolBit (x i)) A = 0 := by
  unfold fourierCoeff
  rw [mul_eq_zero]; right
  have hexp : ∀ (x : Fin m → Bool) (B : Finset (Fin m)),
      ∏ i ∈ B, boolBit (x i) = (2 : ℝ)⁻¹ ^ B.card * ∑ C ∈ B.powerset, chiProd x C := by
    intro x B
    have hbit : ∀ i, boolBit (x i) = (2 : ℝ)⁻¹ * (1 + boolSpin (x i)) := fun i => by
      cases x i <;> simp [boolBit, boolSpin] <;> norm_num
    simp_rw [hbit, Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    have hcomm : ∏ i ∈ B, (1 + boolSpin (x i)) = ∏ i ∈ B, (boolSpin (x i) + 1) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [hcomm, Finset.prod_add (fun i => boolSpin (x i)) (fun _ : Fin m => (1 : ℝ)) B]
    refine Finset.sum_congr rfl fun C _ => by simp [chiProd]
  trans ∑ B : SubsetsLe m t, v B * ((2 : ℝ)⁻¹ ^ B.val.card *
      ∑ C ∈ B.val.powerset, ∑ x : Fin m → Bool, chiProd x C * chiProd x A)
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp_rw [hexp _ B.val, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    refine Finset.sum_congr rfl fun x _ => by ring
  · refine Finset.sum_eq_zero fun B _ => ?_
    rw [mul_eq_zero]; right; rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun C hC => ?_
    rw [chiProd_orthog]
    have hne : C ≠ A := by
      intro heq
      subst heq
      have hle : C.card ≤ t := (Finset.card_le_card (Finset.mem_powerset.mp hC)).trans B.property
      omega
    simp [hne]

private lemma fourier_spin_quad {m t : ℕ} (S : Finset (Fin m))
    (p : (Fin m → Bool) → ℝ) (hdeg : ∀ A : Finset (Fin m), t < A.card → fourierCoeff p A = 0) :
    ((2 : ℝ)⁻¹ ^ m) * ∑ x : Fin m → Bool, (∑ r ∈ S, boolSpin (x r)) * (p x) ^ 2 ≤
      2 * Real.sqrt ((t * S.card : ℕ) : ℝ) * ∑ A : Finset (Fin m), (fourierCoeff p A) ^ 2 := by
  classical
  -- Step 1: express LHS as ∑_{r ∈ S} ∑_{A, B} p̂(A) p̂(B) 1[A △ B = {r}]
  have hlhs : ((2 : ℝ)⁻¹ ^ m) * ∑ x : Fin m → Bool, (∑ r ∈ S, boolSpin (x r)) * (p x) ^ 2 =
      ∑ r ∈ S, ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
        fourierCoeff p A * fourierCoeff p B * (if symmDiff A B = {r} then (1 : ℝ) else 0) := by
    have h1 : ∀ r : Fin m, ((2 : ℝ)⁻¹ ^ m) * ∑ x : Fin m → Bool, boolSpin (x r) * (p x) ^ 2 =
        ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
          fourierCoeff p A * fourierCoeff p B * (if symmDiff A B = {r} then (1 : ℝ) else 0) := by
      intro r
      have hexp : ∀ x, boolSpin (x r) * (p x) ^ 2 =
          ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
            fourierCoeff p A * fourierCoeff p B * (chiProd x (symmDiff A B) * chiProd x {r}) := by
        intro x
        conv_lhs => rw [sq, fourier_inversion p x]
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        have hr : chiProd x {r} = boolSpin (x r) := by simp [chiProd]
        rw [hr, ← chiProd_mul]; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      trans (2 : ℝ)⁻¹ ^ m * ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
          fourierCoeff p A * fourierCoeff p B * (if symmDiff A B = {r} then (2 : ℝ) ^ m else 0)
      · congr 1
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [← Finset.mul_sum, chiProd_orthog]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        split_ifs
        · rw [mul_comm (fourierCoeff p A * fourierCoeff p B), ← mul_assoc, ← mul_pow,
            inv_mul_cancel₀ (by norm_num), one_pow, one_mul, mul_one]
        · ring
    calc ((2 : ℝ)⁻¹ ^ m) * ∑ x : Fin m → Bool, (∑ r ∈ S, boolSpin (x r)) * (p x) ^ 2
        = ∑ r ∈ S, ((2 : ℝ)⁻¹ ^ m) * ∑ x : Fin m → Bool, boolSpin (x r) * (p x) ^ 2 := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm, Finset.mul_sum]
      _ = ∑ r ∈ S, ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
            fourierCoeff p A * fourierCoeff p B * (if symmDiff A B = {r} then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun r _ => h1 r
  rw [hlhs]
  -- Step 2: rewrite as 2 * ∑_{A} ∑_{r ∈ S \ A} p̂(A) * p̂(insert r A)
  have hpair : ∑ r ∈ S, ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
      fourierCoeff p A * fourierCoeff p B * (if symmDiff A B = {r} then (1 : ℝ) else 0) =
      ∑ A : Finset (Fin m), ∑ r ∈ S \ A, 2 * (fourierCoeff p A * fourierCoeff p (insert r A)) := by
    have hinner : ∀ (r : Fin m) (A : Finset (Fin m)),
        ∑ B : Finset (Fin m), fourierCoeff p A * fourierCoeff p B *
            (if symmDiff A B = {r} then (1 : ℝ) else 0) =
          if r ∉ A then fourierCoeff p A * fourierCoeff p (insert r A)
          else fourierCoeff p A * fourierCoeff p (A.erase r) := by
      intro r A
      by_cases hrA : r ∈ A
      · rw [if_neg (not_not.mpr hrA)]
        rw [Finset.sum_eq_single (A.erase r)]
        · have hsd : symmDiff A (A.erase r) = {r} := by
            ext i; simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
            by_cases hi : i = r
            · subst hi; simp [hrA]
            · simp [hi]
          simp [hsd]
        · intro B _ hBne
          have hsd : symmDiff A B ≠ {r} := by
            intro h
            apply hBne
            ext i
            have hi := Finset.ext_iff.mp h i
            simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase] at hi ⊢
            by_cases hir : i = r
            · subst hir; simp [hrA] at hi ⊢; exact hi
            · simp [hir] at hi ⊢; tauto
          simp [hsd]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_pos hrA]
        rw [Finset.sum_eq_single (insert r A)]
        · have hsd : symmDiff A (insert r A) = {r} := by
            ext i; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
            by_cases hi : i = r
            · subst hi; simp [hrA]
            · simp [hi]
          simp [hsd]
        · intro B _ hBne
          have hsd : symmDiff A B ≠ {r} := by
            intro h
            apply hBne
            ext i
            have hi := Finset.ext_iff.mp h i
            simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert] at hi ⊢
            by_cases hir : i = r
            · subst hir; simp [hrA] at hi ⊢; exact hi
            · simp [hir] at hi ⊢; tauto
          simp [hsd]
        · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have h1 : ∑ r ∈ S, ∑ A : Finset (Fin m),
        (if r ∉ A then fourierCoeff p A * fourierCoeff p (insert r A)
         else fourierCoeff p A * fourierCoeff p (A.erase r)) =
        (∑ r ∈ S, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => r ∉ A),
            fourierCoeff p A * fourierCoeff p (insert r A)) +
        (∑ r ∈ S, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => r ∈ A),
            fourierCoeff p A * fourierCoeff p (A.erase r)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun A : Finset (Fin m) => r ∉ A)]
      congr 1
      · refine Finset.sum_congr rfl fun A hA => by simp [(Finset.mem_filter.mp hA).2]
      · refine Finset.sum_congr ?_ fun A hA => ?_
        · ext A; simp
        · have hrA : r ∈ A := by simpa using (Finset.mem_filter.mp hA).2
          simp [hrA]
    -- Second sum equals first sum via bijection A ↦ insert r A!
    have h2 : ∀ r ∈ S,
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => r ∈ A),
            fourierCoeff p A * fourierCoeff p (A.erase r) =
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => r ∉ A),
            fourierCoeff p A * fourierCoeff p (insert r A) := by
      intro r _
      refine Finset.sum_bij (fun A _ => A.erase r) ?_ ?_ ?_ ?_
      · intro A _; simp
      · intro A₁ hA₁ A₂ hA₂ heq
        have h1 : r ∈ A₁ := (Finset.mem_filter.mp hA₁).2
        have h2 : r ∈ A₂ := (Finset.mem_filter.mp hA₂).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro B hB
        have hrB : r ∉ B := (Finset.mem_filter.mp hB).2
        exact ⟨insert r B, by simp, Finset.erase_insert hrB⟩
      · intro A hA
        have hrA : r ∈ A := (Finset.mem_filter.mp hA).2
        rw [Finset.insert_erase hrA, mul_comm]
    rw [h1, Finset.sum_congr rfl h2, ← two_mul]
    rw [Finset.mul_sum]
    trans ∑ r ∈ S, ∑ A : Finset (Fin m),
        if r ∈ S \ A then 2 * (fourierCoeff p A * fourierCoeff p (insert r A)) else 0
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext A; simp [hr]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp
  rw [hpair]
  -- Step 3: AM-GM with γ_j = √((j + 1) / (s - j)) where j = |A ∩ S|, s = |S|
  -- Note: terms with A.card ≥ t vanish since (insert r A).card = A.card + 1 > t!
  by_cases ht0 : t = 0
  · subst ht0
    have hzero : ∑ A : Finset (Fin m), ∑ r ∈ S \ A, 2 * (fourierCoeff p A * fourierCoeff p (insert r A)) = 0 := by
      refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun r hr => ?_
      have hrA : r ∉ A := (Finset.mem_sdiff.mp hr).2
      have hgt : 0 < (insert r A).card := by rw [Finset.card_insert_of_notMem hrA]; omega
      rw [hdeg (insert r A) hgt, mul_zero, mul_zero]
    rw [hzero]; simp
  · have hstep : ∑ A : Finset (Fin m), ∑ r ∈ S \ A,
        2 * (fourierCoeff p A * fourierCoeff p (insert r A)) ≤
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A.card ≤ t - 1), ∑ r ∈ S \ A,
        (Real.sqrt ((((A ∩ S).card + 1 : ℕ) : ℝ) / ((S.card - (A ∩ S).card : ℕ) : ℝ)) * (fourierCoeff p A) ^ 2 +
         Real.sqrt (((S.card - (A ∩ S).card : ℕ) : ℝ) / (((A ∩ S).card + 1 : ℕ) : ℝ)) * (fourierCoeff p (insert r A)) ^ 2) := by
      have hfilter : ∑ A : Finset (Fin m), ∑ r ∈ S \ A,
          2 * (fourierCoeff p A * fourierCoeff p (insert r A)) =
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A.card ≤ t - 1), ∑ r ∈ S \ A,
            2 * (fourierCoeff p A * fourierCoeff p (insert r A)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun A _ hAnot => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hAnot
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrA : r ∉ A := (Finset.mem_sdiff.mp hr).2
        have hgt : t < (insert r A).card := by rw [Finset.card_insert_of_notMem hrA]; omega
        rw [hdeg (insert r A) hgt, mul_zero, mul_zero]
      rw [hfilter]
      refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun r hr => ?_
      have hrS : r ∈ S := (Finset.mem_sdiff.mp hr).1
      have hrA : r ∉ A := (Finset.mem_sdiff.mp hr).2
      have hlt : (A ∩ S).card < S.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq =>
          hrA (Finset.mem_inter.mp (heq ▸ hrS)).1⟩)
      have ha_pos : (0 : ℝ) < (((A ∩ S).card + 1 : ℕ) : ℝ) := by positivity
      have hb_pos : (0 : ℝ) < ((S.card - (A ∩ S).card : ℕ) : ℝ) := by
        have : 0 < S.card - (A ∩ S).card := by omega
        exact_mod_cast this
      set γ := Real.sqrt ((((A ∩ S).card + 1 : ℕ) : ℝ) / ((S.card - (A ∩ S).card : ℕ) : ℝ))
      have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (div_pos ha_pos hb_pos)
      have hγ_inv : γ⁻¹ = Real.sqrt (((S.card - (A ∩ S).card : ℕ) : ℝ) / (((A ∩ S).card + 1 : ℕ) : ℝ)) := by
        simp only [γ]
        rw [← Real.sqrt_inv, inv_div]
      rw [← hγ_inv]
      have hsq : 0 ≤ (Real.sqrt γ * fourierCoeff p A - (Real.sqrt γ)⁻¹ * fourierCoeff p (insert r A)) ^ 2 :=
        sq_nonneg _
      have hmul : Real.sqrt γ * (Real.sqrt γ)⁻¹ = 1 :=
        mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hγ_pos))
      have hsq1 : (Real.sqrt γ) ^ 2 = γ := Real.sq_sqrt (le_of_lt hγ_pos)
      have hsq2 : ((Real.sqrt γ)⁻¹) ^ 2 = γ⁻¹ := by rw [inv_pow, hsq1]
      have hexp : (Real.sqrt γ * fourierCoeff p A - (Real.sqrt γ)⁻¹ * fourierCoeff p (insert r A)) ^ 2 =
          γ * (fourierCoeff p A) ^ 2 + γ⁻¹ * (fourierCoeff p (insert r A)) ^ 2 -
          2 * (fourierCoeff p A * fourierCoeff p (insert r A)) := by
        calc (Real.sqrt γ * fourierCoeff p A - (Real.sqrt γ)⁻¹ * fourierCoeff p (insert r A)) ^ 2
            = (Real.sqrt γ) ^ 2 * (fourierCoeff p A) ^ 2 + ((Real.sqrt γ)⁻¹) ^ 2 * (fourierCoeff p (insert r A)) ^ 2 -
              2 * (Real.sqrt γ * (Real.sqrt γ)⁻¹) * (fourierCoeff p A * fourierCoeff p (insert r A)) := by ring
          _ = γ * (fourierCoeff p A) ^ 2 + γ⁻¹ * (fourierCoeff p (insert r A)) ^ 2 -
              2 * (fourierCoeff p A * fourierCoeff p (insert r A)) := by rw [hsq1, hsq2, hmul, mul_one]
      linarith
    -- Split the RHS into A-terms and B = insert r A terms, then bound each C's coefficient ≤ 2 √(t |S|)
    have hsplit_rhs :
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A.card ≤ t - 1), ∑ r ∈ S \ A,
          (Real.sqrt ((((A ∩ S).card + 1 : ℕ) : ℝ) / ((S.card - (A ∩ S).card : ℕ) : ℝ)) * (fourierCoeff p A) ^ 2 +
           Real.sqrt (((S.card - (A ∩ S).card : ℕ) : ℝ) / (((A ∩ S).card + 1 : ℕ) : ℝ)) * (fourierCoeff p (insert r A)) ^ 2) =
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A.card ≤ t - 1),
          Real.sqrt ((((A ∩ S).card + 1) * (S.card - (A ∩ S).card) : ℕ) : ℝ) * (fourierCoeff p A) ^ 2) +
        (∑ C ∈ Finset.univ.filter (fun C : Finset (Fin m) => C.card ≤ t),
          Real.sqrt (((C ∩ S).card * (S.card - (C ∩ S).card + 1) : ℕ) : ℝ) * (fourierCoeff p C) ^ 2) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_sdiff : (S \ A).card = S.card - (A ∩ S).card := by
          have := Finset.card_sdiff_add_card_inter S A
          rw [Finset.inter_comm] at this; omega
        rw [hcard_sdiff]
        by_cases h0 : S.card - (A ∩ S).card = 0
        · simp [h0]
        · have hb_pos : (0 : ℝ) < ((S.card - (A ∩ S).card : ℕ) : ℝ) := by
            have : 0 < S.card - (A ∩ S).card := by omega
            exact_mod_cast this
          have ha_nn : (0 : ℝ) ≤ (((A ∩ S).card + 1 : ℕ) : ℝ) := by positivity
          have halg : ((S.card - (A ∩ S).card : ℕ) : ℝ) *
              Real.sqrt ((((A ∩ S).card + 1 : ℕ) : ℝ) / ((S.card - (A ∩ S).card : ℕ) : ℝ)) =
              Real.sqrt ((((A ∩ S).card + 1) * (S.card - (A ∩ S).card) : ℕ) : ℝ) := by
            have hsq_eq : (((S.card - (A ∩ S).card : ℕ) : ℝ) *
                Real.sqrt ((((A ∩ S).card + 1 : ℕ) : ℝ) / ((S.card - (A ∩ S).card : ℕ) : ℝ))) ^ 2 =
                (((A ∩ S).card + 1) * (S.card - (A ∩ S).card) : ℕ) := by
              rw [mul_pow, Real.sq_sqrt (div_nonneg ha_nn (le_of_lt hb_pos))]
              push_cast; field_simp
            have hnn1 : 0 ≤ ((S.card - (A ∩ S).card : ℕ) : ℝ) *
                Real.sqrt ((((A ∩ S).card + 1 : ℕ) : ℝ) / ((S.card - (A ∩ S).card : ℕ) : ℝ)) := by
              positivity
            rw [← Real.sqrt_sq hnn1, hsq_eq]
          rw [← mul_assoc, halg]
      · -- Group second sum by C = insert r A (so A = C.erase r with r ∈ C ∩ S)
        have hswap : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A.card ≤ t - 1),
            ∑ r ∈ S \ A,
              Real.sqrt (((S.card - (A ∩ S).card : ℕ) : ℝ) / (((A ∩ S).card + 1 : ℕ) : ℝ)) *
                (fourierCoeff p (insert r A)) ^ 2 =
          ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin m) => C.card ≤ t),
            ∑ r ∈ C ∩ S,
              Real.sqrt (((S.card - (C ∩ S).card + 1 : ℕ) : ℝ) / ((C ∩ S).card : ℝ)) *
                (fourierCoeff p C) ^ 2 := by
          -- Rewrite both as sums over pairs (C, r) with C.card ≤ t and r ∈ C ∩ S
          trans ∑ x ∈ (Finset.univ.filter (fun A : Finset (Fin m) => A.card ≤ t - 1)).sigma (fun A => S \ A),
              Real.sqrt (((S.card - (x.1 ∩ S).card : ℕ) : ℝ) / (((x.1 ∩ S).card + 1 : ℕ) : ℝ)) *
                (fourierCoeff p (insert x.2 x.1)) ^ 2
          · rw [Finset.sum_sigma]
          trans ∑ y ∈ (Finset.univ.filter (fun C : Finset (Fin m) => C.card ≤ t)).sigma (fun C => C ∩ S),
              Real.sqrt (((S.card - (y.1 ∩ S).card + 1 : ℕ) : ℝ) / ((y.1 ∩ S).card : ℝ)) *
                (fourierCoeff p y.1) ^ 2
          · refine Finset.sum_bij (fun x _ => ⟨insert x.2 x.1, x.2⟩) ?_ ?_ ?_ ?_
            · intro ⟨A, r⟩ hAr
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert] at hAr ⊢
              exact ⟨by rw [Finset.card_insert_of_notMem hAr.2.2]; omega, Or.inl trivial, hAr.2.1⟩
            · intro ⟨A₁, r₁⟩ h1 ⟨A₂, r₂⟩ h2 heq
              simp only [Sigma.mk.inj_iff] at heq
              have hr1 : r₁ ∉ A₁ := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h1).2).2
              have hr2 : r₂ ∉ A₂ := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h2).2).2
              have hreq : r₁ = r₂ := by
                have := eq_of_heq heq.2; exact this
              subst hreq
              have hAeq : A₁ = A₂ := by
                have := congr_arg (fun T => T.erase r₁) heq.1
                simpa [Finset.erase_insert hr1, Finset.erase_insert hr2] using this
              subst hAeq; rfl
            · intro ⟨C, r⟩ hCr
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_inter] at hCr
              refine ⟨⟨C.erase r, r⟩, ?_, ?_⟩
              · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_sdiff, Finset.mem_erase]
                exact ⟨by rw [Finset.card_erase_of_mem hCr.2.1]; omega, hCr.2.2, fun h => h.1 rfl⟩
              · simp [Finset.insert_erase hCr.2.1]
            · intro ⟨A, r⟩ hAr
              simp only [Finset.mem_sigma, Finset.mem_sdiff] at hAr
              have hrS : r ∈ S := hAr.2.1
              have hrA : r ∉ A := hAr.2.2
              have hinter : (insert r A ∩ S) = insert r (A ∩ S) := by
                ext i; simp only [Finset.mem_inter, Finset.mem_insert]
                by_cases hir : i = r
                · subst hir; simp [hrS]
                · simp [hir]
              have hcard_int : (insert r A ∩ S).card = (A ∩ S).card + 1 := by
                rw [hinter, Finset.card_insert_of_notMem (fun h => hrA (Finset.mem_inter.mp h).1)]
              have hleS : (A ∩ S).card + 1 ≤ S.card := by
                rw [← hcard_int]; exact Finset.card_le_card Finset.inter_subset_right
              have hsub_eq : S.card - (insert r A ∩ S).card + 1 = S.card - (A ∩ S).card := by omega
              rw [hsub_eq, hcard_int]
          · rw [Finset.sum_sigma]
        rw [hswap]
        refine Finset.sum_congr rfl fun C _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        by_cases h0 : (C ∩ S).card = 0
        · simp [h0]
        · have hc_pos : (0 : ℝ) < ((C ∩ S).card : ℝ) := by
            have : 0 < (C ∩ S).card := by omega
            exact_mod_cast this
          have hb_nn : (0 : ℝ) ≤ ((S.card - (C ∩ S).card + 1 : ℕ) : ℝ) := by positivity
          have halg : ((C ∩ S).card : ℝ) *
              Real.sqrt (((S.card - (C ∩ S).card + 1 : ℕ) : ℝ) / ((C ∩ S).card : ℝ)) =
              Real.sqrt (((C ∩ S).card * (S.card - (C ∩ S).card + 1) : ℕ) : ℝ) := by
            have hsq_eq : (((C ∩ S).card : ℝ) *
                Real.sqrt (((S.card - (C ∩ S).card + 1 : ℕ) : ℝ) / ((C ∩ S).card : ℝ))) ^ 2 =
                ((C ∩ S).card * (S.card - (C ∩ S).card + 1) : ℕ) := by
              rw [mul_pow, Real.sq_sqrt (div_nonneg hb_nn (le_of_lt hc_pos))]
              push_cast; field_simp
            have hnn1 : 0 ≤ ((C ∩ S).card : ℝ) *
                Real.sqrt (((S.card - (C ∩ S).card + 1 : ℕ) : ℝ) / ((C ∩ S).card : ℝ)) := by
              positivity
            rw [← Real.sqrt_sq hnn1, hsq_eq]
          rw [← mul_assoc, halg]
    -- Bound both sums by √(t |S|) * ∑ (p̂ C)^2
    have hbound1 :
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A.card ≤ t - 1),
          Real.sqrt ((((A ∩ S).card + 1) * (S.card - (A ∩ S).card) : ℕ) : ℝ) * (fourierCoeff p A) ^ 2 ≤
        Real.sqrt ((t * S.card : ℕ) : ℝ) * ∑ A : Finset (Fin m), (fourierCoeff p A) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A.card ≤ t - 1),
            Real.sqrt ((((A ∩ S).card + 1) * (S.card - (A ∩ S).card) : ℕ) : ℝ) * (fourierCoeff p A) ^ 2
          ≤ ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A.card ≤ t - 1),
            Real.sqrt ((t * S.card : ℕ) : ℝ) * (fourierCoeff p A) ^ 2 := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hAc : A.card ≤ t - 1 := (Finset.mem_filter.mp hA).2
            have h1 : (A ∩ S).card + 1 ≤ t := by
              have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := S)); omega
            have h2 : S.card - (A ∩ S).card ≤ S.card := Nat.sub_le _ _
            have hmul : ((A ∩ S).card + 1) * (S.card - (A ∩ S).card) ≤ t * S.card :=
              Nat.mul_le_mul h1 h2
            exact mul_le_mul_of_nonneg_right
              (Real.sqrt_le_sqrt (by exact_mod_cast hmul)) (sq_nonneg _)
        _ ≤ ∑ A : Finset (Fin m), Real.sqrt ((t * S.card : ℕ) : ℝ) * (fourierCoeff p A) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun A => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have hbound2 :
        ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin m) => C.card ≤ t),
          Real.sqrt (((C ∩ S).card * (S.card - (C ∩ S).card + 1) : ℕ) : ℝ) * (fourierCoeff p C) ^ 2 ≤
        Real.sqrt ((t * S.card : ℕ) : ℝ) * ∑ C : Finset (Fin m), (fourierCoeff p C) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin m) => C.card ≤ t),
            Real.sqrt (((C ∩ S).card * (S.card - (C ∩ S).card + 1) : ℕ) : ℝ) * (fourierCoeff p C) ^ 2
          ≤ ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin m) => C.card ≤ t),
            Real.sqrt ((t * S.card : ℕ) : ℝ) * (fourierCoeff p C) ^ 2 := by
            refine Finset.sum_le_sum fun C hC => ?_
            have hCc : C.card ≤ t := (Finset.mem_filter.mp hC).2
            by_cases h0 : (C ∩ S).card = 0
            · simp only [h0, zero_mul, Nat.cast_zero, Real.sqrt_zero, zero_mul]
              exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
            · have h1 : (C ∩ S).card ≤ t :=
                (Finset.card_le_card Finset.inter_subset_left).trans hCc
              have h2 : S.card - (C ∩ S).card + 1 ≤ S.card := by
                have hleS := Finset.card_le_card (Finset.inter_subset_right (s₁ := C) (s₂ := S))
                omega
              have hmul : (C ∩ S).card * (S.card - (C ∩ S).card + 1) ≤ t * S.card :=
                Nat.mul_le_mul h1 h2
              exact mul_le_mul_of_nonneg_right
                (Real.sqrt_le_sqrt (by exact_mod_cast hmul)) (sq_nonneg _)
        _ ≤ ∑ C : Finset (Fin m), Real.sqrt ((t * S.card : ℕ) : ℝ) * (fourierCoeff p C) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun C => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    linarith

private lemma halfVec_mem_sSym_las (d : ℕ) :
    halfVec (2 * d + 1) ∈ lasSet (sSymPolytope d) ((d * d) / (4 * (2 * d + 1))) := by
  let m := 2 * d + 1
  let t := (d * d) / (4 * m)
  have h4tm : 4 * t * m ≤ d * d := by
    have heq : 4 * t * m = t * (4 * m) := by ring
    rw [heq]
    exact Nat.div_mul_le_self (d * d) (4 * m)
  have h2sqrt : 2 * Real.sqrt ((t * m : ℕ) : ℝ) ≤ (d : ℝ) := by
    have hsq : (2 * Real.sqrt ((t * m : ℕ) : ℝ)) ^ 2 ≤ ((d : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hcast : (4 * t * m : ℝ) ≤ (d * d : ℝ) := by exact_mod_cast h4tm
      push_cast; linarith
    nlinarith [Real.sqrt_nonneg ((t * m : ℕ) : ℝ)]
  have hbin_mul : ∀ (x : Fin m → Bool) (A B : Finset (Fin m)),
      (∏ i ∈ A, boolBit (x i)) * (∏ i ∈ B, boolBit (x i)) = ∏ i ∈ A ∪ B, boolBit (x i) := by
    intro x A B
    have hsq : ∀ i : Fin m, boolBit (x i) * boolBit (x i) = boolBit (x i) := fun i => by
      cases x i <;> simp [boolBit]
    rw [← Finset.prod_union_inter]
    have hinter : (∏ i ∈ A ∩ B, boolBit (x i)) * (∏ i ∈ A ∩ B, boolBit (x i)) =
        ∏ i ∈ A ∩ B, boolBit (x i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hsq i
    calc (∏ i ∈ A ∪ B, boolBit (x i)) * (∏ i ∈ A ∩ B, boolBit (x i))
        = (∏ i ∈ (A ∪ B) \ (A ∩ B), boolBit (x i)) * (∏ i ∈ A ∩ B, boolBit (x i)) *
            (∏ i ∈ A ∩ B, boolBit (x i)) := by rw [Finset.prod_sdiff Finset.inter_subset_union]
      _ = (∏ i ∈ (A ∪ B) \ (A ∩ B), boolBit (x i)) *
            ((∏ i ∈ A ∩ B, boolBit (x i)) * (∏ i ∈ A ∩ B, boolBit (x i))) := by ring
      _ = (∏ i ∈ (A ∪ B) \ (A ∩ B), boolBit (x i)) * (∏ i ∈ A ∩ B, boolBit (x i)) := by rw [hinter]
      _ = ∏ i ∈ A ∪ B, boolBit (x i) := Finset.prod_sdiff Finset.inter_subset_union
  have hloc_quad : ∀ (g : AffineIneq m) (v : SubsetsLe m t → ℝ),
      star v ⬝ᵥ (localizingMatrix t g (unifMom m)).mulVec v =
        ((2 : ℝ)⁻¹ ^ m) * ∑ x : Fin m → Bool,
          g.eval (fun i => boolBit (x i)) *
            (∑ A : SubsetsLe m t, v A * ∏ i ∈ A.val, boolBit (x i)) ^ 2 := by
    intro g v
    have hentry : ∀ A B : SubsetsLe m t, localizingMatrix t g (unifMom m) A B =
        ((2 : ℝ)⁻¹ ^ m) * ∑ x : Fin m → Bool,
          g.eval (fun i => boolBit (x i)) * (∏ i ∈ A.val, boolBit (x i)) * (∏ i ∈ B.val, boolBit (x i)) := by
      intro A B
      simp only [localizingMatrix, unifMom, AffineIneq.eval]
      have h2 : ∑ s : Fin m, g.a s * ((2 : ℝ)⁻¹ ^ m * ∑ x : Fin m → Bool, ∏ i ∈ A.val ∪ B.val ∪ {s}, boolBit (x i)) =
          (2 : ℝ)⁻¹ ^ m * ∑ x : Fin m → Bool,
            (∑ s : Fin m, g.a s * boolBit (x s)) * (∏ i ∈ A.val ∪ B.val, boolBit (x i)) := by
        rw [Finset.mul_sum]
        trans ∑ s : Fin m, ∑ x : Fin m → Bool,
            (2 : ℝ)⁻¹ ^ m * (g.a s * boolBit (x s)) * (∏ i ∈ A.val ∪ B.val, boolBit (x i))
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hs : ∏ i ∈ A.val ∪ B.val ∪ {s}, boolBit (x i) =
              (∏ i ∈ A.val ∪ B.val, boolBit (x i)) * boolBit (x s) := by
            simpa using (hbin_mul x (A.val ∪ B.val) {s}).symm
          rw [hs]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
      rw [h2, ← mul_assoc, mul_comm g.d _, mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hbin_mul x A.val B.val]; ring
    simp only [dotProduct, Matrix.mulVec, star_trivial, hentry]
    trans (2 : ℝ)⁻¹ ^ m * ∑ x : Fin m → Bool, ∑ A : SubsetsLe m t, ∑ B : SubsetsLe m t,
        g.eval (fun i => boolBit (x i)) * (v A * ∏ i ∈ A.val, boolBit (x i)) *
          (v B * ∏ i ∈ B.val, boolBit (x i))
    · rw [Finset.mul_sum]
      trans ∑ A : SubsetsLe m t, ∑ x : Fin m → Bool, ∑ B : SubsetsLe m t,
          (2 : ℝ)⁻¹ ^ m * (g.eval (fun i => boolBit (x i)) *
            (v A * ∏ i ∈ A.val, boolBit (x i)) * (v B * ∏ i ∈ B.val, boolBit (x i)))
      · refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        trans ∑ B : SubsetsLe m t, ∑ x : Fin m → Bool,
            (2 : ℝ)⁻¹ ^ m * (g.eval (fun i => boolBit (x i)) *
              (v A * ∏ i ∈ A.val, boolBit (x i)) * (v B * ∏ i ∈ B.val, boolBit (x i)))
        · refine Finset.sum_congr rfl fun B _ => ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        · rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
    · congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => by ring
  refine ⟨unifMom m, by simp [unifMom_eq_inv_pow],
    fun i => by simp [unifMom_eq_inv_pow, halfVec], ?_, ?_, by simp [sSymPolytope]⟩
  · -- Moment matrix PSD
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext A B; simp [momentMatrix, Finset.union_comm], fun v => ?_⟩
    have hq : star v ⬝ᵥ (momentMatrix m t (unifMom m)).mulVec v =
        ((2 : ℝ)⁻¹ ^ m) * ∑ x : Fin m → Bool,
          (∑ A : SubsetsLe m (t + 1), v A * ∏ i ∈ A.val, boolBit (x i)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, momentMatrix, unifMom]
      trans (2 : ℝ)⁻¹ ^ m * ∑ x : Fin m → Bool, ∑ A : SubsetsLe m (t + 1), ∑ B : SubsetsLe m (t + 1),
          (v A * ∏ i ∈ A.val, boolBit (x i)) * (v B * ∏ i ∈ B.val, boolBit (x i))
      · rw [Finset.mul_sum]
        trans ∑ A : SubsetsLe m (t + 1), ∑ x : Fin m → Bool, ∑ B : SubsetsLe m (t + 1),
            (2 : ℝ)⁻¹ ^ m * ((v A * ∏ i ∈ A.val, boolBit (x i)) * (v B * ∏ i ∈ B.val, boolBit (x i)))
        · refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum]
          trans ∑ B : SubsetsLe m (t + 1), ∑ x : Fin m → Bool,
              (2 : ℝ)⁻¹ ^ m * ((v A * ∏ i ∈ A.val, boolBit (x i)) * (v B * ∏ i ∈ B.val, boolBit (x i)))
          · refine Finset.sum_congr rfl fun B _ => ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← hbin_mul x A.val B.val]; ring
          · rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum]
      · congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sq, Finset.sum_mul_sum]
    rw [hq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · -- Localizing matrices PSD
    intro g hg
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext A B; simp [localizingMatrix, Finset.union_comm], fun v => ?_⟩
    rw [hloc_quad g v]
    simp only [Relaxation01.allIneqs, List.mem_append] at hg
    rcases hg with hbox | hsym
    · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => mul_nonneg ?_ (sq_nonneg _))
      simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hbox
      obtain ⟨i, rfl | rfl⟩ := hbox
      · simp only [AffineIneq.eval, AffineIneq.boxLower, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_sub, neg_neg]
        cases x i <;> simp [boolBit]
      · simp only [AffineIneq.eval, AffineIneq.boxUpper, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        cases x i <;> simp [boolBit]
    · simp only [sSymPolytope, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hsym
      obtain ⟨S, rfl⟩ := hsym
      let p : (Fin m → Bool) → ℝ := fun x => ∑ A : SubsetsLe m t, v A * ∏ i ∈ A.val, boolBit (x i)
      have heval : ∀ x : Fin m → Bool,
          ({ d := (d : ℝ) + (S.card : ℝ), a := fun j => if j ∈ S then 2 else 0 } : AffineIneq m).eval
            (fun i => boolBit (x i)) = (d : ℝ) - ∑ r ∈ S, boolSpin (x r) := by
        intro x
        simp only [AffineIneq.eval]
        have h1 : ∑ i : Fin m, (if i ∈ S then (2 : ℝ) else 0) * boolBit (x i) =
            ∑ r ∈ S, (1 + boolSpin (x r)) := by
          calc ∑ i : Fin m, (if i ∈ S then (2 : ℝ) else 0) * boolBit (x i)
              = ∑ i : Fin m, if i ∈ S then 2 * boolBit (x i) else 0 :=
                Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
            _ = ∑ r ∈ S, 2 * boolBit (x r) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
            _ = ∑ r ∈ S, (1 + boolSpin (x r)) := Finset.sum_congr rfl fun r _ => by
                cases x r <;> simp [boolBit, boolSpin] <;> norm_num
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
      change 0 ≤ (2 : ℝ)⁻¹ ^ m * ∑ x : Fin m → Bool,
        ({ d := (d : ℝ) + (S.card : ℝ), a := fun j => if j ∈ S then 2 else 0 } : AffineIneq m).eval
          (fun i => boolBit (x i)) * (p x) ^ 2
      simp_rw [heval, sub_mul, Finset.sum_sub_distrib, mul_sub]
      have h1 : (2 : ℝ)⁻¹ ^ m * ∑ x : Fin m → Bool, (d : ℝ) * (p x) ^ 2 =
          (d : ℝ) * ∑ A : Finset (Fin m), (fourierCoeff p A) ^ 2 := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm _ (d : ℝ), mul_assoc, fourier_parseval]
      have h2 := fourier_spin_quad S p (fun A hA => fourier_deg_vanish v A hA)
      have hSm : S.card ≤ m := by simpa using Finset.card_le_univ S
      have hsqrt_le : Real.sqrt ((t * S.card : ℕ) : ℝ) ≤ Real.sqrt ((t * m : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul_left t hSm)
      have hsum_nn : 0 ≤ ∑ A : Finset (Fin m), (fourierCoeff p A) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [h1]
      nlinarith

/-! ### Part 7: Lasserre upper bound `lasRank (sSymPolytope d) ≤ 2 * d` via Möbius inversion -/

private lemma sSym_lasRank_le (d : ℕ) (hd : 1 ≤ d) :
    lasRank (sSymPolytope d) ≤ ((2 * d : ℕ) : ℕ∞) := by
  classical
  apply hierarchyRank_le_of_eq
  apply Set.Subset.antisymm _ (intHull_subset_lasSet _ _)
  intro z hz
  have hcube : z ∈ unitCube (2 * d + 1) :=
    (lasSet_zero_subset _ (lasSet_antitone _ (Nat.zero_le _) hz)).1
  rw [sSymPolytope_intHull_eq]
  refine ⟨hcube, ?_⟩
  obtain ⟨y, hy0, hy1, hM, hineq, _⟩ := hz
  let m := 2 * d + 1
  -- Möbius weights on subsets W : Finset (Fin m)
  let cVec : Finset (Fin m) → SubsetsLe m m → ℝ := fun W A =>
    if W ⊆ A.val then (-1 : ℝ) ^ (A.val \ W).card else 0
  let μ : Finset (Fin m) → ℝ := fun W =>
    ∑ A : SubsetsLe m m, cVec W A * y A.val
  -- Key identity: cVec W ⬝ᵥ M_m(y) *ᵥ cVec W = μ W, hence μ W ≥ 0
  have hμ_nn : ∀ W : Finset (Fin m), 0 ≤ μ W := by
    intro W
    have hq_nn : 0 ≤ star (cVec W) ⬝ᵥ (momentMatrix m (2 * d) y).mulVec (cVec W) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (cVec W)
    have hq_eq : star (cVec W) ⬝ᵥ (momentMatrix m (2 * d) y).mulVec (cVec W) = μ W := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, momentMatrix]
      -- Expand double sum and group by U = A ∪ B
      have hgroup : ∑ A : SubsetsLe m m, cVec W A * ∑ B : SubsetsLe m m, y (A.val ∪ B.val) * cVec W B =
          ∑ U : SubsetsLe m m, y U.val *
            ∑ A : SubsetsLe m m, ∑ B : SubsetsLe m m,
              if A.val ∪ B.val = U.val then cVec W A * cVec W B else 0 := by
        trans ∑ A : SubsetsLe m m, ∑ B : SubsetsLe m m,
            ∑ U : SubsetsLe m m, if A.val ∪ B.val = U.val then y U.val * (cVec W A * cVec W B) else 0
        · refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          let U0 : SubsetsLe m m := ⟨A.val ∪ B.val, by simpa [m] using Finset.card_le_univ (A.val ∪ B.val)⟩
          rw [Finset.sum_eq_single U0]
          · simp [U0]; ring
          · intro U _ hUne
            have hne : A.val ∪ B.val ≠ U.val := fun h => hUne (Subtype.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ U0) h
        · trans ∑ A : SubsetsLe m m, ∑ U : SubsetsLe m m, ∑ B : SubsetsLe m m,
              if A.val ∪ B.val = U.val then y U.val * (cVec W A * cVec W B) else 0
          · refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
      rw [hgroup]
      -- For each U, the inner sum equals cVec W U!
      have hcoeff : ∀ U : SubsetsLe m m,
          ∑ A : SubsetsLe m m, ∑ B : SubsetsLe m m,
            (if A.val ∪ B.val = U.val then cVec W A * cVec W B else 0) = cVec W U := by
        intro U
        by_cases hWU : W ⊆ U.val
        · simp only [cVec, hWU, if_true]
          -- Bijection (A, B) with W ⊆ A, W ⊆ B, A ∪ B = U ↔ D → Fin 3 (choice (T,F), (F,T), (T,T))
          set D := U.val \ W
          have hsum_D : ∑ A : SubsetsLe m m, ∑ B : SubsetsLe m m,
              (if A.val ∪ B.val = U.val then
                (if W ⊆ A.val then (-1 : ℝ) ^ (A.val \ W).card else 0) *
                (if W ⊆ B.val then (-1 : ℝ) ^ (B.val \ W).card else 0)
               else 0) =
              ∑ A' ∈ D.powerset, ∑ B' ∈ D.powerset,
                if A' ∪ B' = D then (-1 : ℝ) ^ A'.card * (-1 : ℝ) ^ B'.card else 0 := by
            -- Rewrite LHS by restricting A, B to {W ∪ A' | A' ⊆ D}
            have hA_eq : ∀ A : SubsetsLe m m,
                (∑ B : SubsetsLe m m,
                  if A.val ∪ B.val = U.val then
                    (if W ⊆ A.val then (-1 : ℝ) ^ (A.val \ W).card else 0) *
                    (if W ⊆ B.val then (-1 : ℝ) ^ (B.val \ W).card else 0)
                  else 0) =
                if W ⊆ A.val ∧ A.val ⊆ U.val then
                  ∑ B' ∈ D.powerset,
                    if (A.val \ W) ∪ B' = D then (-1 : ℝ) ^ (A.val \ W).card * (-1 : ℝ) ^ B'.card else 0
                else 0 := by
              intro A
              by_cases hA : W ⊆ A.val ∧ A.val ⊆ U.val
              · rw [if_pos hA]
                have hfilt : ∑ B : SubsetsLe m m,
                    (if A.val ∪ B.val = U.val then
                      (if W ⊆ A.val then (-1 : ℝ) ^ (A.val \ W).card else 0) *
                      (if W ⊆ B.val then (-1 : ℝ) ^ (B.val \ W).card else 0)
                    else 0) =
                    ∑ B ∈ Finset.univ.filter (fun B : SubsetsLe m m => W ⊆ B.val ∧ B.val ⊆ U.val),
                      if A.val ∪ B.val = U.val then
                        (-1 : ℝ) ^ (A.val \ W).card * (-1 : ℝ) ^ (B.val \ W).card
                      else 0 := by
                  trans ∑ B ∈ Finset.univ.filter (fun B : SubsetsLe m m => W ⊆ B.val ∧ B.val ⊆ U.val),
                    (if A.val ∪ B.val = U.val then
                      (if W ⊆ A.val then (-1 : ℝ) ^ (A.val \ W).card else 0) *
                      (if W ⊆ B.val then (-1 : ℝ) ^ (B.val \ W).card else 0)
                    else 0)
                  · symm
                    refine Finset.sum_subset (Finset.filter_subset _ _) fun B _ hBnot => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hBnot
                    by_cases hWB : W ⊆ B.val
                    · have hBU : ¬ B.val ⊆ U.val := hBnot hWB
                      have hne : A.val ∪ B.val ≠ U.val := fun h => hBU (h ▸ Finset.subset_union_right)
                      simp [hne]
                    · simp [hWB]
                  · refine Finset.sum_congr rfl fun B hB => ?_
                    simp [hA.1, (Finset.mem_filter.mp hB).2.1]
                rw [hfilt]
                refine Finset.sum_bij (fun B _ => B.val \ W) ?_ ?_ ?_ ?_
                · intro B hB
                  exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hB).2.2 subset_rfl)
                · intro B₁ hB₁ B₂ hB₂ heq
                  have h1 := (Finset.mem_filter.mp hB₁).2.1
                  have h2 := (Finset.mem_filter.mp hB₂).2.1
                  apply Subtype.ext
                  rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
                · intro B' hB'
                  have hB'D : B' ⊆ D := Finset.mem_powerset.mp hB'
                  let B0 : SubsetsLe m m := ⟨B' ∪ W, by simpa [m] using Finset.card_le_univ (B' ∪ W)⟩
                  refine ⟨B0, ?_, ?_⟩
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, B0]
                    exact ⟨Finset.subset_union_right, Finset.union_subset (hB'D.trans Finset.sdiff_subset) hWU⟩
                  · ext i; simp only [B0, Finset.mem_sdiff, Finset.mem_union]
                    exact ⟨fun ⟨h, hW⟩ => h.elim id (fun hw => absurd hw hW),
                      fun hi => ⟨Or.inl hi, (Finset.mem_sdiff.mp (hB'D hi)).2⟩⟩
                · intro B hB
                  have hWB : W ⊆ B.val := (Finset.mem_filter.mp hB).2.1
                  have hiff : A.val ∪ B.val = U.val ↔ (A.val \ W) ∪ (B.val \ W) = D := by
                    constructor
                    · intro h; rw [← Finset.union_sdiff_distrib, h]
                    · intro h
                      rw [← Finset.sdiff_union_of_subset hA.1, ← Finset.sdiff_union_of_subset hWB,
                        ← Finset.sdiff_union_of_subset hWU]
                      have : (A.val \ W ∪ W) ∪ (B.val \ W ∪ W) = (A.val \ W ∪ B.val \ W) ∪ W := by
                        ext i; simp; tauto
                      rw [this, h]
                  simp [hiff]
              · rw [if_neg hA]
                refine Finset.sum_eq_zero fun B _ => ?_
                by_cases hWA : W ⊆ A.val
                · have hAU : ¬ A.val ⊆ U.val := fun h => hA ⟨hWA, h⟩
                  have hne : A.val ∪ B.val ≠ U.val := fun h => hAU (h ▸ Finset.subset_union_left)
                  simp [hne]
                · simp [hWA]
            simp_rw [hA_eq]
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun A _ => A.val \ W) ?_ ?_ ?_ ?_
            · intro A hA
              exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hA).2.2 subset_rfl)
            · intro A₁ hA₁ A₂ hA₂ heq
              have h1 := (Finset.mem_filter.mp hA₁).2.1
              have h2 := (Finset.mem_filter.mp hA₂).2.1
              apply Subtype.ext
              rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
            · intro A' hA'
              have hA'D : A' ⊆ D := Finset.mem_powerset.mp hA'
              let A0 : SubsetsLe m m := ⟨A' ∪ W, by simpa [m] using Finset.card_le_univ (A' ∪ W)⟩
              refine ⟨A0, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, A0]
                exact ⟨Finset.subset_union_right, Finset.union_subset (hA'D.trans Finset.sdiff_subset) hWU⟩
              · ext i; simp only [A0, Finset.mem_sdiff, Finset.mem_union]
                exact ⟨fun ⟨h, hW⟩ => h.elim id (fun hw => absurd hw hW),
                  fun hi => ⟨Or.inl hi, (Finset.mem_sdiff.mp (hA'D hi)).2⟩⟩
            · intro A _; rfl
          rw [hsum_D]
          -- Prove by induction on D that ∑_{A', B' ⊆ D, A' ∪ B' = D} (-1)^|A'| (-1)^|B'| = (-1)^|D|
          have hcomb : ∀ E : Finset (Fin m),
              ∑ A' ∈ E.powerset, ∑ B' ∈ E.powerset,
                (if A' ∪ B' = E then (-1 : ℝ) ^ A'.card * (-1 : ℝ) ^ B'.card else 0) =
              (-1 : ℝ) ^ E.card := by
            intro E
            induction E using Finset.induction_on with
            | empty => simp
            | @insert a E ha ih =>
              -- Partition (insert a E).powerset into subsets not containing a vs containing a
              have hsplit_pow : ∀ (f : Finset (Fin m) → ℝ),
                  ∑ S ∈ (insert a E).powerset, f S =
                    ∑ S ∈ E.powerset, (f S + f (insert a S)) := by
                intro f
                rw [Finset.powerset_insert, Finset.sum_union]
                · rw [Finset.sum_image, ← Finset.sum_add_distrib]
                  intro S₁ hS₁ S₂ hS₂ heq
                  have h1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
                  have h2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
                  have := congr_arg (fun T => T.erase a) heq
                  simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
                · rw [Finset.disjoint_left]
                  intro S hS1 hS2
                  simp only [Finset.mem_image] at hS2
                  obtain ⟨S', _, rfl⟩ := hS2
                  exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a S'))
              rw [hsplit_pow]
              simp_rw [hsplit_pow]
              rw [Finset.card_insert_of_notMem ha, pow_succ, ← ih, mul_neg_one, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun A' hA' => ?_
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun B' hB' => ?_
              have haA : a ∉ A' := fun h => ha (Finset.mem_powerset.mp hA' h)
              have haB : a ∉ B' := fun h => ha (Finset.mem_powerset.mp hB' h)
              have hne0 : A' ∪ B' ≠ insert a E := fun h => by
                have : a ∈ A' ∪ B' := h ▸ Finset.mem_insert_self a E
                rcases Finset.mem_union.mp this with h1 | h2
                · exact haA h1
                · exact haB h2
              have hiff1 : A' ∪ insert a B' = insert a E ↔ A' ∪ B' = E := by
                rw [Finset.union_insert]
                constructor
                · intro h
                  have := congr_arg (fun T => T.erase a) h
                  have haAB : a ∉ A' ∪ B' := by simp [haA, haB]
                  simpa [Finset.erase_insert haAB, Finset.erase_insert ha] using this
                · intro h; rw [h]
              have hiff2 : insert a A' ∪ B' = insert a E ↔ A' ∪ B' = E := by
                rw [Finset.insert_union]
                constructor
                · intro h
                  have := congr_arg (fun T => T.erase a) h
                  have haAB : a ∉ A' ∪ B' := by simp [haA, haB]
                  simpa [Finset.erase_insert haAB, Finset.erase_insert ha] using this
                · intro h; rw [h]
              have hiff3 : insert a A' ∪ insert a B' = insert a E ↔ A' ∪ B' = E := by
                have : insert a A' ∪ insert a B' = insert a (A' ∪ B') := by ext i; simp [or_left_comm]
                rw [this]
                constructor
                · intro h
                  have := congr_arg (fun T => T.erase a) h
                  have haAB : a ∉ A' ∪ B' := by simp [haA, haB]
                  simpa [Finset.erase_insert haAB, Finset.erase_insert ha] using this
                · intro h; rw [h]
              simp only [hne0, if_false, zero_add, hiff1, hiff2, hiff3,
                Finset.card_insert_of_notMem haA, Finset.card_insert_of_notMem haB, pow_succ]
              split_ifs <;> ring
          exact hcomb D
        · simp only [cVec, hWU, if_false]
          refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
          by_cases hWA : W ⊆ A.val
          · have hne : A.val ∪ B.val ≠ U.val := fun h => hWU (hWA.trans (h ▸ Finset.subset_union_left))
            simp [hne]
          · simp [hWA]
      simp_rw [hcoeff]
      unfold μ
      refine Finset.sum_congr rfl fun U _ => mul_comm _ _
    linarith
  -- Möbius inversion: for every B : Finset (Fin m), ∑_{W : B ⊆ W} μ W = y B
  have hmobius : ∀ B : Finset (Fin m),
      ∑ W ∈ Finset.univ.filter (fun W : Finset (Fin m) => B ⊆ W), μ W = y B := by
    intro B
    unfold μ
    rw [Finset.sum_comm]
    have hinner : ∀ A : SubsetsLe m m,
        ∑ W ∈ Finset.univ.filter (fun W : Finset (Fin m) => B ⊆ W), cVec W A * y A.val =
          if A.val = B then y B else 0 := by
      intro A
      rw [← Finset.sum_mul]
      by_cases hBA : B ⊆ A.val
      · have hfilt : ∑ W ∈ Finset.univ.filter (fun W : Finset (Fin m) => B ⊆ W), cVec W A =
            ∑ S ∈ (A.val \ B).powerset, (-1 : ℝ) ^ S.card := by
          have hsub' : ∑ W ∈ Finset.univ.filter (fun W : Finset (Fin m) => B ⊆ W), cVec W A =
              ∑ W ∈ Finset.univ.filter (fun W : Finset (Fin m) => B ⊆ W ∧ W ⊆ A.val), cVec W A := by
            symm
            refine Finset.sum_subset (fun W hW => by simp_all) fun W hW hWnot => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hW hWnot
            simp [cVec, hWnot hW]
          rw [hsub']
          refine Finset.sum_bij (fun W _ => A.val \ W) ?_ ?_ ?_ ?_
          · intro W hW
            have hBW := (Finset.mem_filter.mp hW).2.1
            exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff subset_rfl hBW)
          · intro W₁ hW₁ W₂ hW₂ heq
            have h1 := (Finset.mem_filter.mp hW₁).2.2
            have h2 := (Finset.mem_filter.mp hW₂).2.2
            rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
          · intro S hS
            have hSsub : S ⊆ A.val \ B := Finset.mem_powerset.mp hS
            refine ⟨A.val \ S, ?_, Finset.sdiff_sdiff_eq_self (hSsub.trans Finset.sdiff_subset)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun i hiB => Finset.mem_sdiff.mpr ⟨hBA hiB, fun hiS => (Finset.mem_sdiff.mp (hSsub hiS)).2 hiB⟩,
              Finset.sdiff_subset⟩
          · intro W hW; simp [cVec, (Finset.mem_filter.mp hW).2.2]
        rw [hfilt]
        have hbin : ∑ S ∈ (A.val \ B).powerset, (-1 : ℝ) ^ S.card = if A.val \ B = ∅ then 1 else 0 := by
          have h1 := Finset.prod_add (fun _ : Fin m => (-1 : ℝ)) (fun _ : Fin m => (1 : ℝ)) (A.val \ B)
          have h2 : ∑ S ∈ (A.val \ B).powerset, (-1 : ℝ) ^ S.card =
              ∏ _i ∈ A.val \ B, ((-1 : ℝ) + (1 : ℝ)) := by
            rw [h1]
            refine Finset.sum_congr rfl fun S _ => by simp
          rw [h2]
          by_cases he : A.val \ B = ∅
          · simp [he]
          · rw [if_neg he]
            obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
            exact Finset.prod_eq_zero hi₀ (by norm_num)
        rw [hbin]
        by_cases heq : A.val = B
        · subst heq; simp
        · have hne : A.val \ B ≠ ∅ := by
            intro h
            have hAB : A.val ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp h
            exact heq (Finset.Subset.antisymm hAB hBA)
          simp [heq, hne]
      · have hne : A.val ≠ B := fun h => hBA (h ▸ subset_rfl)
        rw [if_neg hne]
        have h0 : ∑ W ∈ Finset.univ.filter (fun W : Finset (Fin m) => B ⊆ W), cVec W A = 0 := by
          refine Finset.sum_eq_zero fun W hW => ?_
          have hBW := (Finset.mem_filter.mp hW).2
          have hnot : ¬ W ⊆ A.val := fun h => hBA (hBW.trans h)
          simp [cVec, hnot]
        rw [h0, zero_mul]
    simp_rw [hinner]
    let B0 : SubsetsLe m m := ⟨B, by simpa [m] using Finset.card_le_univ B⟩
    rw [Finset.sum_eq_single B0]
    · simp [B0]
    · intro A _ hAB
      have hne : A.val ≠ B := fun h => hAB (Subtype.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ B0) h
  -- Total mass = 1, marginals = z_j, and μ W = 0 whenever |W| ≥ d + 1
  have hsum_μ : ∑ W : Finset (Fin m), μ W = 1 := by
    have h := hmobius ∅
    simpa [hy0] using h
  have hmarg : ∀ j : Fin m, ∑ W ∈ Finset.univ.filter (fun W : Finset (Fin m) => j ∈ W), μ W = z j := by
    intro j
    have h := hmobius {j}
    simpa [hy1 j] using h
  have hkill : ∀ W : Finset (Fin m), d + 1 ≤ W.card → μ W = 0 := by
    intro W hWcard
    obtain ⟨A, hAW, hAcard⟩ := Finset.exists_subset_card_eq hWcard
    have hA_le : A.card ≤ 2 * d := by omega
    let gA : AffineIneq m := { d := (d : ℝ) + (A.card : ℝ), a := fun j => if j ∈ A then 2 else 0 }
    have hgA : gA ∈ (sSymPolytope d).allIneqs := by
      simp only [Relaxation01.allIneqs, List.mem_append, sSymPolytope, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and]
      right; exact ⟨A, rfl⟩
    have hdiag : 0 ≤ localizingMatrix (2 * d) gA y ⟨A, hA_le⟩ ⟨A, hA_le⟩ :=
      (hineq gA hgA).diag_nonneg
    simp only [localizingMatrix, gA, Finset.union_idempotent] at hdiag
    have hsumA : ∑ s : Fin m, (if s ∈ A then (2 : ℝ) else 0) * y (A ∪ {s}) =
        2 * (A.card : ℝ) * y A := by
      calc ∑ s : Fin m, (if s ∈ A then (2 : ℝ) else 0) * y (A ∪ {s})
          = ∑ s ∈ A, 2 * y (A ∪ {s}) := by
            simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ _s ∈ A, 2 * y A := Finset.sum_congr rfl fun s hs => by
            have : A ∪ {s} = A := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hs)
            rw [this]
        _ = 2 * (A.card : ℝ) * y A := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsumA, hAcard] at hdiag
    have hyA_nonpos : y A ≤ 0 := by push_cast at hdiag; linarith
    have hyA_eq : y A = ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin m) => A ⊆ U), μ U :=
      (hmobius A).symm
    have hW_mem : W ∈ Finset.univ.filter (fun U : Finset (Fin m) => A ⊆ U) := by simp [hAW]
    have hle_sum : μ W ≤ y A := by
      rw [hyA_eq]
      exact Finset.single_le_sum (fun U _ => hμ_nn U) hW_mem
    linarith [hμ_nn W]
  -- Conclude ∑ z_j = ∑_W μ W * |W| ≤ d * ∑_W μ W = d
  calc ∑ j : Fin m, z j
      = ∑ j : Fin m, ∑ W ∈ Finset.univ.filter (fun W : Finset (Fin m) => j ∈ W), μ W :=
        Finset.sum_congr rfl fun j _ => (hmarg j).symm
    _ = ∑ W : Finset (Fin m), (W.card : ℝ) * μ W := by
        trans ∑ j : Fin m, ∑ W : Finset (Fin m), if j ∈ W then μ W else 0
        · refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_filter]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ W : Finset (Fin m), (d : ℝ) * μ W := by
        refine Finset.sum_le_sum fun W _ => ?_
        by_cases hW : W.card ≤ d
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (hμ_nn W)
        · rw [hkill W (by omega), mul_zero, mul_zero]
    _ = (d : ℝ) := by rw [← Finset.mul_sum, hsum_μ, mul_one]

/-! ### Part 8: Assembly of Claim `C20` (`thm_seven_cliffs_b`) -/

private lemma closure_ranks_eq_of_eq {n : ℕ} (P Q : Relaxation01 n)
    (hpoly : P.polytope = Q.polytope) (hint : P.intHull = Q.intHull) :
    cgRank P = cgRank Q ∧ splitRank P = splitRank Q ∧ bccRank P = bccRank Q ∧
    lsRank P = lsRank Q ∧ lsPlusRank P = lsPlusRank Q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact congr_arg₂ (fun A B => hierarchyRank (fun t => iterClosure cgClosure t A) B) hpoly hint
  · exact congr_arg₂ (fun A B => hierarchyRank (fun t => iterClosure splitClosure t A) B) hpoly hint
  · exact congr_arg₂ (fun A B => hierarchyRank (fun t => iterClosure bccClosure t A) B) hpoly hint
  · exact congr_arg₂ (fun A B => hierarchyRank (fun t => iterClosure lsClosure t A) B) hpoly hint
  · exact congr_arg₂ (fun A B => hierarchyRank (fun t => iterClosure lsPlusClosure t A) B) hpoly hint

private lemma sa_las_ranks_eq_of_eq {n : ℕ} (P Q : Relaxation01 n)
    (hsa : ∀ t, saSet P t = saSet Q t) (hlas : ∀ t, lasSet P t = lasSet Q t)
    (hint : P.intHull = Q.intHull) :
    saRank P = saRank Q ∧ lasRank P = lasRank Q :=
  ⟨congr_arg₂ hierarchyRank (funext hsa) hint, congr_arg₂ hierarchyRank (funext hlas) hint⟩

/-- Complete proof of Claim `C20` (`thm_seven_cliffs_b`). -/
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
  dsimp only
  have hpoly : (pMatroidParity d).polytope = (sSymPolytope d).polytope :=
    pMatroidParity_polytope_eq d
  have hint : (pMatroidParity d).intHull = (sSymPolytope d).intHull := by
    rw [pMatroidParity_intHull_eq, sSymPolytope_intHull_eq]
  obtain ⟨hcg_eq, hsc_eq, hbcc_eq, hls_eq, hlsp_eq⟩ :=
    closure_ranks_eq_of_eq (pMatroidParity d) (sSymPolytope d) hpoly hint
  obtain ⟨hsa_eq, hlas_eq⟩ :=
    sa_las_ranks_eq_of_eq (pMatroidParity d) (sSymPolytope d)
      (pMatroidParity_saSet_eq d) (pMatroidParity_lasSet_eq d) hint
  rw [hcg_eq, hsc_eq, hbcc_eq, hls_eq, hlsp_eq, hsa_eq, hlas_eq]
  set S := sSymPolytope d
  have hcg_le : cgRank S ≤ ((d + 1 : ℕ) : ℕ∞) := sSym_cgRank_le d
  have hsc_ge : ((d + 1 : ℕ) : ℕ∞) ≤ splitRank S :=
    le_hierarchyRank_of_mem_not_mem (H := fun t => iterClosure splitClosure t S.polytope)
      (target := S.intHull) (iterClosure_antitone (fun _ => Set.inter_subset_left) _)
      (wTilde_subset_split d d le_rfl (halfVec_mem_wTilde d)) (halfVec_notMem_sSym_intHull d)
  have hlsp_ge : ((d + 1 : ℕ) : ℕ∞) ≤ lsPlusRank S :=
    le_hierarchyRank_of_mem_not_mem (H := fun t => iterClosure lsPlusClosure t S.polytope)
      (target := S.intHull) (iterClosure_antitone (fun _ => fun _ h => h.1) _)
      (wTilde_subset_lsPlus d d le_rfl (halfVec_mem_wTilde d)) (halfVec_notMem_sSym_intHull d)
  have hsa_ge : ((d + 1 : ℕ) : ℕ∞) ≤ saRank S :=
    le_hierarchyRank_of_mem_not_mem (H := fun t => saSet S t) (target := S.intHull)
      (saSet_antitone S) (halfVec_mem_sSym_sa d) (halfVec_notMem_sSym_intHull d)
  have hlas_ge : (((d * d) / (4 * (2 * d + 1)) + 1 : ℕ) : ℕ∞) ≤ lasRank S :=
    le_hierarchyRank_of_mem_not_mem (H := fun t => lasSet S t) (target := S.intHull)
      (lasSet_antitone S) (halfVec_mem_sSym_las d) (halfVec_notMem_sSym_intHull d)
  have hlas_le : lasRank S ≤ ((2 * d : ℕ) : ℕ∞) := sSym_lasRank_le d hd
  have hsc_le_cg : splitRank S ≤ cgRank S := splitRank_le_cgRank S
  have hls_ge : ((d + 1 : ℕ) : ℕ∞) ≤ lsRank S := hlsp_ge.trans (lsPlusRank_le_lsRank S)
  have hbcc_ge : ((d + 1 : ℕ) : ℕ∞) ≤ bccRank S := hls_ge.trans (lsRank_le_bccRank S)
  exact ⟨le_antisymm hcg_le (hsc_ge.trans hsc_le_cg),
         le_antisymm (hsc_le_cg.trans hcg_le) hsc_ge,
         hbcc_ge, hls_ge, hlsp_ge, hsa_ge, hlas_ge, hlas_le⟩

end Hierarchies.Proofs.MatroidParity
