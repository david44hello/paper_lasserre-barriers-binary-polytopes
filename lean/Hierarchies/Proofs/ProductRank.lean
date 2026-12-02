-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Hierarchies.Proofs.TrackBCommon

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Product Rank Identity Across All Seven Hierarchies (Section 3.2, Claim `C21`)

Proves `rank_H(P₁ × P₂) = max(rank_H(P₁), rank_H(P₂))` across all seven classical hierarchies
(`CG`, `SC`, `BCC`, `LS`, `LS_+`, `SA`, `Las`) whenever both integer hulls are non-empty.
-/

open scoped BigOperators Matrix
open Hierarchies.Proofs.TrackBCommon

noncomputable section

namespace Hierarchies.Proofs.ProductRank

private lemma castAdd_ne_natAdd {n₁ n₂ : ℕ} (i : Fin n₁) (j : Fin n₂) :
    Fin.castAdd n₂ i ≠ Fin.natAdd n₁ j := fun h => by
  have := congr_arg Fin.val h; simp at this; omega

private lemma affineIneq_ext {n : ℕ} {g₁ g₂ : AffineIneq n}
    (hd : g₁.d = g₂.d) (ha : ∀ i, g₁.a i = g₂.a i) : g₁ = g₂ := by
  cases g₁; cases g₂; simp only [AffineIneq.mk.injEq]; exact ⟨hd, funext ha⟩

private lemma disjoint_map_emb {α β : Type*} [DecidableEq α] [DecidableEq β]
    {e : α ↪ β} {I J : Finset α} (h : Disjoint I J) : Disjoint (I.map e) (J.map e) := by
  rw [Finset.disjoint_left] at h ⊢
  intro b hb1 hb2
  obtain ⟨a1, ha1, rfl⟩ := Finset.mem_map.mp hb1
  obtain ⟨a2, ha2, heq⟩ := Finset.mem_map.mp hb2
  exact h ha1 (e.injective heq ▸ ha2)

private lemma sum_powerset_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (J : Finset α) (f : Finset β → ℝ) :
    ∑ K ∈ (J.map e).powerset, f K = ∑ K ∈ J.powerset, f (K.map e) := by
  symm
  refine Finset.sum_bij (fun K _ => K.map e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro K hK; exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hK))
  · intro K₁ _ K₂ _ heq
    ext a
    have := Finset.ext_iff.mp heq (e a)
    simpa [Finset.mem_map] using this
  · intro S hS
    have hSJ : S ⊆ J.map e := Finset.mem_powerset.mp hS
    refine ⟨J.filter fun a => e a ∈ S, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext b
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨_, haS⟩, rfl⟩; exact haS
    · intro hbS
      obtain ⟨a, haJ, rfl⟩ := Finset.mem_map.mp (hSJ hbS)
      exact ⟨a, ⟨haJ, hbS⟩, rfl⟩

/-! ### Projection and pairing maps for `Fin (n₁ + n₂) → ℝ` -/

/-- Left coordinate projection `(Fin (n₁ + n₂) → ℝ) → (Fin n₁ → ℝ)`. -/
def projL {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → ℝ) : Fin n₁ → ℝ :=
  fun i => x (Fin.castAdd n₂ i)

/-- Right coordinate projection `(Fin (n₁ + n₂) → ℝ) → (Fin n₂ → ℝ)`. -/
def projR {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → ℝ) : Fin n₂ → ℝ :=
  fun j => x (Fin.natAdd n₁ j)

/-- Coordinatewise pairing `Fin.addCases` of two vectors. -/
def pairVec {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) : Fin (n₁ + n₂) → ℝ :=
  Fin.addCases x₁ x₂

/-- Set-level Cartesian product in `Fin (n₁ + n₂) → ℝ`. -/
def setProd {n₁ n₂ : ℕ} (A : Set (Fin n₁ → ℝ)) (B : Set (Fin n₂ → ℝ)) :
    Set (Fin (n₁ + n₂) → ℝ) :=
  {x | projL x ∈ A ∧ projR x ∈ B}

@[simp] lemma projL_pairVec {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    projL (pairVec x₁ x₂) = x₁ := by
  ext i; simp [projL, pairVec]

@[simp] lemma projR_pairVec {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    projR (pairVec x₁ x₂) = x₂ := by
  ext j; simp [projR, pairVec]

@[simp] lemma pairVec_proj {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂) → ℝ) :
    pairVec (projL x) (projR x) = x := by
  ext idx; refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;> simp [pairVec, projL, projR]

lemma eval_liftLeft {n₁ n₂ : ℕ} (g : AffineIneq n₁) (x : Fin (n₁ + n₂) → ℝ) :
    (AffineIneq.liftLeft (n₂ := n₂) g).eval x = g.eval (projL x) := by
  simp only [AffineIneq.eval, AffineIneq.liftLeft, projL, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero]

lemma eval_liftRight {n₁ n₂ : ℕ} (g : AffineIneq n₂) (x : Fin (n₁ + n₂) → ℝ) :
    (AffineIneq.liftRight (n₁ := n₁) g).eval x = g.eval (projR x) := by
  simp only [AffineIneq.eval, AffineIneq.liftRight, projR, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add]

lemma prod_polytope_eq {n₁ n₂ : ℕ} (P₁ : Relaxation01 n₁) (P₂ : Relaxation01 n₂) :
    (P₁.prod P₂).polytope = setProd P₁.polytope P₂.polytope := by
  ext x
  simp only [Relaxation01.polytope, Relaxation01.prod, setProd, Set.mem_ofPred_eq,
    List.mem_append, List.mem_map]
  constructor
  · intro ⟨hcube, hineq, heq⟩
    refine ⟨⟨fun i => hcube (Fin.castAdd n₂ i), fun g hg => ?_, fun h hh => ?_⟩,
            ⟨fun j => hcube (Fin.natAdd n₁ j), fun g hg => ?_, fun h hh => ?_⟩⟩
    · rw [← eval_liftLeft (n₂ := n₂)]; exact hineq _ (Or.inl ⟨g, hg, rfl⟩)
    · rw [← eval_liftLeft (n₂ := n₂)]; exact heq _ (Or.inl ⟨h, hh, rfl⟩)
    · rw [← eval_liftRight (n₁ := n₁)]; exact hineq _ (Or.inr ⟨g, hg, rfl⟩)
    · rw [← eval_liftRight (n₁ := n₁)]; exact heq _ (Or.inr ⟨h, hh, rfl⟩)
  · intro ⟨⟨hc1, hi1, he1⟩, ⟨hc2, hi2, he2⟩⟩
    refine ⟨fun idx => Fin.addCases hc1 hc2 idx, ?_, ?_⟩
    · rintro g (⟨g₁, hg₁, rfl⟩ | ⟨g₂, hg₂, rfl⟩)
      · rw [eval_liftLeft]; exact hi1 g₁ hg₁
      · rw [eval_liftRight]; exact hi2 g₂ hg₂
    · rintro h (⟨h₁, hh₁, rfl⟩ | ⟨h₂, hh₂, rfl⟩)
      · rw [eval_liftLeft]; exact he1 h₁ hh₁
      · rw [eval_liftRight]; exact he2 h₂ hh₂

lemma prod_intPoints_eq {n₁ n₂ : ℕ} (P₁ : Relaxation01 n₁) (P₂ : Relaxation01 n₂) :
    (P₁.prod P₂).intPoints = setProd P₁.intPoints P₂.intPoints := by
  ext x
  simp only [Relaxation01.intPoints, prod_polytope_eq, setProd, Set.mem_inter_iff,
    Set.mem_ofPred_eq, binaryCube]
  constructor
  · intro ⟨⟨hp1, hp2⟩, hbin⟩
    exact ⟨⟨hp1, fun i => hbin (Fin.castAdd n₂ i)⟩, ⟨hp2, fun j => hbin (Fin.natAdd n₁ j)⟩⟩
  · intro ⟨⟨hp1, hb1⟩, ⟨hp2, hb2⟩⟩
    exact ⟨⟨hp1, hp2⟩, fun idx => Fin.addCases hb1 hb2 idx⟩

/-- Convex hull of a product equals the product of the convex hulls. -/
lemma convexHull_setProd {n₁ n₂ : ℕ} (A : Set (Fin n₁ → ℝ)) (B : Set (Fin n₂ → ℝ)) :
    convexHull ℝ (setProd A B) = setProd (convexHull ℝ A) (convexHull ℝ B) := by
  let pL : (Fin (n₁ + n₂) → ℝ) →ₗ[ℝ] (Fin n₁ → ℝ) :=
    { toFun := projL, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let pR : (Fin (n₁ + n₂) → ℝ) →ₗ[ℝ] (Fin n₂ → ℝ) :=
    { toFun := projR, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro x ⟨hx1, hx2⟩
      exact ⟨subset_convexHull ℝ A hx1, subset_convexHull ℝ B hx2⟩
    · intro x hx y hy a b ha hb hab
      exact ⟨convex_convexHull ℝ A hx.1 hy.1 ha hb hab,
             convex_convexHull ℝ B hx.2 hy.2 ha hb hab⟩
  · intro x ⟨hx1, hx2⟩
    rw [convexHull_eq] at hx1 hx2
    obtain ⟨ι₁, s₁, w₁, z₁, hw1_0, hw1_1, hz1, hcm1⟩ := hx1
    obtain ⟨ι₂, s₂, w₂, z₂, hw2_0, hw2_1, hz2, hcm2⟩ := hx2
    rw [convexHull_eq]
    refine ⟨ι₁ × ι₂, s₁ ×ˢ s₂, fun p => w₁ p.1 * w₂ p.2, fun p => pairVec (z₁ p.1) (z₂ p.2),
      fun p hp => mul_nonneg (hw1_0 p.1 (Finset.mem_product.mp hp).1) (hw2_0 p.2 (Finset.mem_product.mp hp).2),
      ?_, fun p hp => ?_, ?_⟩
    · rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, hw2_1, mul_one, hw1_1]
    · exact ⟨by simpa using hz1 p.1 (Finset.mem_product.mp hp).1,
             by simpa using hz2 p.2 (Finset.mem_product.mp hp).2⟩
    · have hsum1 : ∑ p ∈ s₁ ×ˢ s₂, w₁ p.1 * w₂ p.2 = 1 := by
        rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, hw2_1, mul_one, hw1_1]
      ext idx
      simp only [Finset.centerMass, hsum1, inv_one, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, one_mul]
      rw [Finset.sum_product]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp only [pairVec, Fin.addCases_left]
        have hcm1i := congr_fun hcm1 i
        simp only [Finset.centerMass, hw1_1, inv_one, one_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, one_mul, projL] at hcm1i
        rw [← hcm1i]
        refine Finset.sum_congr rfl fun a _ => ?_
        have : ∑ b ∈ s₂, w₁ a * w₂ b * z₁ a i = (w₁ a * z₁ a i) * ∑ b ∈ s₂, w₂ b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [this, hw2_1, mul_one]
      · simp only [pairVec, Fin.addCases_right]
        have hcm2j := congr_fun hcm2 j
        simp only [Finset.centerMass, hw2_1, inv_one, one_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, one_mul, projR] at hcm2j
        rw [← hcm2j, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have : ∑ a ∈ s₁, w₁ a * w₂ b * z₂ b j = (w₂ b * z₂ b j) * ∑ a ∈ s₁, w₁ a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [this, hw1_1, mul_one]

lemma prod_intHull_eq {n₁ n₂ : ℕ} (P₁ : Relaxation01 n₁) (P₂ : Relaxation01 n₂) :
    (P₁.prod P₂).intHull = setProd P₁.intHull P₂.intHull := by
  unfold Relaxation01.intHull
  rw [prod_intPoints_eq, convexHull_setProd]

/-! ### Projection properties: `H(A × B) ⊆ H(A) × H(B)` -/

private lemma cgClosure_setProd_sub {n₁ n₂ : ℕ} (A : Set (Fin n₁ → ℝ)) (B : Set (Fin n₂ → ℝ)) :
    cgClosure (setProd A B) ⊆ setProd (cgClosure A) (cgClosure B) := by
  intro x ⟨⟨hx1, hx2⟩, hcg⟩
  refine ⟨⟨hx1, fun c b hb => ?_⟩, ⟨hx2, fun c b hb => ?_⟩⟩
  · have h := hcg (Fin.addCases c (fun _ => 0)) b (fun y hy => by
      have : ∑ idx : Fin (n₁ + n₂), ((Fin.addCases c (fun _ => (0 : ℤ)) idx : ℤ) : ℝ) * y idx =
          ∑ i : Fin n₁, (c i : ℝ) * projL y i := by
        rw [Fin.sum_univ_add]; simp [projL]
      rw [this]; exact hb (projL y) hy.1)
    have : ∑ idx : Fin (n₁ + n₂), ((Fin.addCases c (fun _ => (0 : ℤ)) idx : ℤ) : ℝ) * x idx =
        ∑ i : Fin n₁, (c i : ℝ) * projL x i := by
      rw [Fin.sum_univ_add]; simp [projL]
    rwa [this] at h
  · have h := hcg (Fin.addCases (fun _ => 0) c) b (fun y hy => by
      have : ∑ idx : Fin (n₁ + n₂), ((Fin.addCases (fun _ => (0 : ℤ)) c idx : ℤ) : ℝ) * y idx =
          ∑ j : Fin n₂, (c j : ℝ) * projR y j := by
        rw [Fin.sum_univ_add]; simp [projR]
      rw [this]; exact hb (projR y) hy.2)
    have : ∑ idx : Fin (n₁ + n₂), ((Fin.addCases (fun _ => (0 : ℤ)) c idx : ℤ) : ℝ) * x idx =
        ∑ j : Fin n₂, (c j : ℝ) * projR x j := by
      rw [Fin.sum_univ_add]; simp [projR]
    rwa [this] at h

private lemma splitClosure_setProd_sub {n₁ n₂ : ℕ} (A : Set (Fin n₁ → ℝ)) (B : Set (Fin n₂ → ℝ)) :
    splitClosure (setProd A B) ⊆ setProd (splitClosure A) (splitClosure B) := by
  let pL : (Fin (n₁ + n₂) → ℝ) →ₗ[ℝ] (Fin n₁ → ℝ) :=
    { toFun := projL, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let pR : (Fin (n₁ + n₂) → ℝ) →ₗ[ℝ] (Fin n₂ → ℝ) :=
    { toFun := projR, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  intro x ⟨⟨hx1, hx2⟩, hsc⟩
  simp only [Set.mem_iInter] at hsc
  refine ⟨⟨hx1, ?_⟩, ⟨hx2, ?_⟩⟩
  · simp only [Set.mem_iInter]
    intro π hπ π₀
    let π' : Fin (n₁ + n₂) → ℤ := Fin.addCases π (fun _ => 0)
    have hπ' : π' ≠ 0 := by
      intro h0; apply hπ; ext i
      have := congr_fun h0 (Fin.castAdd n₂ i); simpa [π'] using this
    have hmem := hsc π' hπ' π₀
    have himg : pL x ∈ pL '' convexHull ℝ (setProd A B ∩ splitDisj π' π₀) :=
      ⟨x, hmem, rfl⟩
    rw [LinearMap.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨y, ⟨hyAB, hyd⟩, rfl⟩
    refine ⟨hyAB.1, ?_⟩
    have hdot : ∑ idx : Fin (n₁ + n₂), (π' idx : ℝ) * y idx =
        ∑ i : Fin n₁, (π i : ℝ) * projL y i := by
      rw [Fin.sum_univ_add]; simp [π', projL]
    change (∑ i : Fin n₁, (π i : ℝ) * projL y i ≤ (π₀ : ℝ)) ∨
      ((π₀ : ℝ) + 1 ≤ ∑ i : Fin n₁, (π i : ℝ) * projL y i)
    simp only [splitDisj, Set.mem_ofPred_eq] at hyd
    rwa [hdot] at hyd
  · simp only [Set.mem_iInter]
    intro π hπ π₀
    let π' : Fin (n₁ + n₂) → ℤ := Fin.addCases (fun _ => 0) π
    have hπ' : π' ≠ 0 := by
      intro h0; apply hπ; ext j
      have := congr_fun h0 (Fin.natAdd n₁ j); simpa [π'] using this
    have hmem := hsc π' hπ' π₀
    have himg : pR x ∈ pR '' convexHull ℝ (setProd A B ∩ splitDisj π' π₀) :=
      ⟨x, hmem, rfl⟩
    rw [LinearMap.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨y, ⟨hyAB, hyd⟩, rfl⟩
    refine ⟨hyAB.2, ?_⟩
    have hdot : ∑ idx : Fin (n₁ + n₂), (π' idx : ℝ) * y idx =
        ∑ j : Fin n₂, (π j : ℝ) * projR y j := by
      rw [Fin.sum_univ_add]; simp [π', projR]
    change (∑ j : Fin n₂, (π j : ℝ) * projR y j ≤ (π₀ : ℝ)) ∨
      ((π₀ : ℝ) + 1 ≤ ∑ j : Fin n₂, (π j : ℝ) * projR y j)
    simp only [splitDisj, Set.mem_ofPred_eq] at hyd
    rwa [hdot] at hyd

private lemma bccClosure_setProd_sub {n₁ n₂ : ℕ} (A : Set (Fin n₁ → ℝ)) (B : Set (Fin n₂ → ℝ)) :
    bccClosure (setProd A B) ⊆ setProd (bccClosure A) (bccClosure B) := by
  let pL : (Fin (n₁ + n₂) → ℝ) →ₗ[ℝ] (Fin n₁ → ℝ) :=
    { toFun := projL, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let pR : (Fin (n₁ + n₂) → ℝ) →ₗ[ℝ] (Fin n₂ → ℝ) :=
    { toFun := projR, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  intro x ⟨⟨hx1, hx2⟩, hbcc⟩
  simp only [Set.mem_iInter] at hbcc
  refine ⟨⟨hx1, ?_⟩, ⟨hx2, ?_⟩⟩
  · simp only [Set.mem_iInter]
    intro i
    have himg : pL x ∈ pL '' convexHull ℝ
        ((setProd A B ∩ {y | y (Fin.castAdd n₂ i) = 0}) ∪
         (setProd A B ∩ {y | y (Fin.castAdd n₂ i) = 1})) := ⟨x, hbcc (Fin.castAdd n₂ i), rfl⟩
    rw [LinearMap.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨y, ⟨hyAB, hy0⟩ | ⟨hyAB, hy1⟩, rfl⟩
    · exact Or.inl ⟨hyAB.1, hy0⟩
    · exact Or.inr ⟨hyAB.1, hy1⟩
  · simp only [Set.mem_iInter]
    intro j
    have himg : pR x ∈ pR '' convexHull ℝ
        ((setProd A B ∩ {y | y (Fin.natAdd n₁ j) = 0}) ∪
         (setProd A B ∩ {y | y (Fin.natAdd n₁ j) = 1})) := ⟨x, hbcc (Fin.natAdd n₁ j), rfl⟩
    rw [LinearMap.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨y, ⟨hyAB, hy0⟩ | ⟨hyAB, hy1⟩, rfl⟩
    · exact Or.inl ⟨hyAB.2, hy0⟩
    · exact Or.inr ⟨hyAB.2, hy1⟩

private lemma isLSMatrix_projL {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {x : Fin (n₁ + n₂) → ℝ} {Y : Matrix (Option (Fin (n₁ + n₂))) (Option (Fin (n₁ + n₂))) ℝ}
    (hY : IsLSMatrix (setProd A B) x Y) :
    IsLSMatrix A (projL x) (Y.submatrix (Option.map (Fin.castAdd n₂)) (Option.map (Fin.castAdd n₂))) := by
  refine ⟨fun i => hY.1 (Fin.castAdd n₂ i), ?_, hY.2.2.1,
    fun i => hY.2.2.2.1 (Fin.castAdd n₂ i), ?_, ?_⟩
  · ext a b; exact congr_fun (congr_fun hY.2.1 (Option.map (Fin.castAdd n₂) a)) (Option.map (Fin.castAdd n₂) b)
  · intro i
    obtain ⟨y, hyAB, hy⟩ := hY.2.2.2.2.1 (Fin.castAdd n₂ i)
    exact ⟨projL y, hyAB.1, fun j => hy (Fin.castAdd n₂ j)⟩
  · intro i
    obtain ⟨z, hzAB, hz⟩ := hY.2.2.2.2.2 (Fin.castAdd n₂ i)
    exact ⟨projL z, hzAB.1, fun j => hz (Fin.castAdd n₂ j)⟩

private lemma isLSMatrix_projR {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {x : Fin (n₁ + n₂) → ℝ} {Y : Matrix (Option (Fin (n₁ + n₂))) (Option (Fin (n₁ + n₂))) ℝ}
    (hY : IsLSMatrix (setProd A B) x Y) :
    IsLSMatrix B (projR x) (Y.submatrix (Option.map (Fin.natAdd n₁)) (Option.map (Fin.natAdd n₁))) := by
  refine ⟨fun j => hY.1 (Fin.natAdd n₁ j), ?_, hY.2.2.1,
    fun j => hY.2.2.2.1 (Fin.natAdd n₁ j), ?_, ?_⟩
  · ext a b; exact congr_fun (congr_fun hY.2.1 (Option.map (Fin.natAdd n₁) a)) (Option.map (Fin.natAdd n₁) b)
  · intro j
    obtain ⟨y, hyAB, hy⟩ := hY.2.2.2.2.1 (Fin.natAdd n₁ j)
    exact ⟨projR y, hyAB.2, fun i => hy (Fin.natAdd n₁ i)⟩
  · intro j
    obtain ⟨z, hzAB, hz⟩ := hY.2.2.2.2.2 (Fin.natAdd n₁ j)
    exact ⟨projR z, hzAB.2, fun i => hz (Fin.natAdd n₁ i)⟩

private lemma lsClosure_setProd_sub {n₁ n₂ : ℕ} (A : Set (Fin n₁ → ℝ)) (B : Set (Fin n₂ → ℝ)) :
    lsClosure (setProd A B) ⊆ setProd (lsClosure A) (lsClosure B) := by
  rintro x ⟨⟨hx1, hx2⟩, Y, hY⟩
  exact ⟨⟨hx1, _, isLSMatrix_projL hY⟩, ⟨hx2, _, isLSMatrix_projR hY⟩⟩

private lemma lsPlusClosure_setProd_sub {n₁ n₂ : ℕ} (A : Set (Fin n₁ → ℝ)) (B : Set (Fin n₂ → ℝ)) :
    lsPlusClosure (setProd A B) ⊆ setProd (lsPlusClosure A) (lsPlusClosure B) := by
  rintro x ⟨⟨hx1, hx2⟩, Y, hY, hpsd⟩
  exact ⟨⟨hx1, _, isLSMatrix_projL hY, hpsd.submatrix _⟩,
         ⟨hx2, _, isLSMatrix_projR hY, hpsd.submatrix _⟩⟩

private lemma saSet_prod_sub {n₁ n₂ : ℕ} (P₁ : Relaxation01 n₁) (P₂ : Relaxation01 n₂) (t : ℕ) :
    saSet (P₁.prod P₂) t ⊆ setProd (saSet P₁ t) (saSet P₂ t) := by
  rintro x ⟨y, hy0, hy1, hi, he⟩
  let eL : Fin n₁ ↪ Fin (n₁ + n₂) := Fin.castAddEmb n₂
  let eR : Fin n₂ ↪ Fin (n₁ + n₂) := Fin.natAddEmb n₁
  have hsa_L : ∀ (g : AffineIneq n₁) (I J : Finset (Fin n₁)),
      saExpr g (fun S => y (S.map eL)) I J =
        saExpr (AffineIneq.liftLeft (n₂ := n₂) g) y (I.map eL) (J.map eL) := by
    intro g I J
    unfold saExpr
    rw [sum_powerset_map]
    refine Finset.sum_congr rfl fun K _ => ?_
    simp only [Finset.card_map, AffineIneq.liftLeft]
    congr 1
    have h1 : (I ∪ K).map eL = I.map eL ∪ K.map eL := Finset.map_union I K
    have h2 : ∑ s : Fin (n₁ + n₂), Fin.addCases g.a (fun _ => (0 : ℝ)) s * y (I.map eL ∪ K.map eL ∪ {s}) =
        ∑ s : Fin n₁, g.a s * y ((I ∪ K ∪ {s}).map eL) := by
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Finset.map_union, Finset.map_singleton, eL, Fin.castAddEmb_apply]
    rw [h1, h2]
  have hsa_R : ∀ (g : AffineIneq n₂) (I J : Finset (Fin n₂)),
      saExpr g (fun S => y (S.map eR)) I J =
        saExpr (AffineIneq.liftRight (n₁ := n₁) g) y (I.map eR) (J.map eR) := by
    intro g I J
    unfold saExpr
    rw [sum_powerset_map]
    refine Finset.sum_congr rfl fun K _ => ?_
    simp only [Finset.card_map, AffineIneq.liftRight]
    congr 1
    have h1 : (I ∪ K).map eR = I.map eR ∪ K.map eR := Finset.map_union I K
    have h2 : ∑ s : Fin (n₁ + n₂), Fin.addCases (fun _ => (0 : ℝ)) g.a s * y (I.map eR ∪ K.map eR ∪ {s}) =
        ∑ s : Fin n₂, g.a s * y ((I ∪ K ∪ {s}).map eR) := by
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Finset.map_union, Finset.map_singleton, eR, Fin.natAddEmb_apply]
    rw [h1, h2]
  have hliftL_mem : ∀ g ∈ P₁.allIneqs, AffineIneq.liftLeft (n₂ := n₂) g ∈ (P₁.prod P₂).allIneqs := by
    intro g hg
    simp only [Relaxation01.allIneqs, List.mem_append] at hg
    rcases hg with hbox | hineq
    · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hbox
      obtain ⟨i, rfl | rfl⟩ := hbox
      · have heq : AffineIneq.liftLeft (n₂ := n₂) (AffineIneq.boxLower i) =
            AffineIneq.boxLower (Fin.castAdd n₂ i) := by
          refine affineIneq_ext rfl fun j => ?_
          refine Fin.addCases (fun a => ?_) (fun b => ?_) j
          · simp [AffineIneq.liftLeft, AffineIneq.boxLower, Fin.castAdd_inj]
          · simp [AffineIneq.liftLeft, AffineIneq.boxLower, (castAdd_ne_natAdd i b).symm]
        rw [heq]; exact boxLower_mem_allIneqs _ _
      · have heq : AffineIneq.liftLeft (n₂ := n₂) (AffineIneq.boxUpper i) =
            AffineIneq.boxUpper (Fin.castAdd n₂ i) := by
          refine affineIneq_ext rfl fun j => ?_
          refine Fin.addCases (fun a => ?_) (fun b => ?_) j
          · simp [AffineIneq.liftLeft, AffineIneq.boxUpper, Fin.castAdd_inj]
          · simp [AffineIneq.liftLeft, AffineIneq.boxUpper, (castAdd_ne_natAdd i b).symm]
        rw [heq]; exact boxUpper_mem_allIneqs _ _
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hineq))
  have hliftR_mem : ∀ g ∈ P₂.allIneqs, AffineIneq.liftRight (n₁ := n₁) g ∈ (P₁.prod P₂).allIneqs := by
    intro g hg
    simp only [Relaxation01.allIneqs, List.mem_append] at hg
    rcases hg with hbox | hineq
    · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hbox
      obtain ⟨j, rfl | rfl⟩ := hbox
      · have heq : AffineIneq.liftRight (n₁ := n₁) (AffineIneq.boxLower j) =
            AffineIneq.boxLower (Fin.natAdd n₁ j) := by
          refine affineIneq_ext rfl fun idx => ?_
          refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
          · simp [AffineIneq.liftRight, AffineIneq.boxLower, castAdd_ne_natAdd a j]
          · simp [AffineIneq.liftRight, AffineIneq.boxLower, Fin.natAdd_inj]
        rw [heq]; exact boxLower_mem_allIneqs _ _
      · have heq : AffineIneq.liftRight (n₁ := n₁) (AffineIneq.boxUpper j) =
            AffineIneq.boxUpper (Fin.natAdd n₁ j) := by
          refine affineIneq_ext rfl fun idx => ?_
          refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
          · simp [AffineIneq.liftRight, AffineIneq.boxUpper, castAdd_ne_natAdd a j]
          · simp [AffineIneq.liftRight, AffineIneq.boxUpper, Fin.natAdd_inj]
        rw [heq]; exact boxUpper_mem_allIneqs _ _
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hineq))
  refine ⟨⟨fun S => y (S.map eL), by simpa using hy0, fun i => by simpa [eL, projL] using hy1 (Fin.castAdd n₂ i),
    fun g hg I J hdisj hcard => by
      rw [hsa_L]
      exact hi _ (hliftL_mem g hg) (I.map eL) (J.map eL) (disjoint_map_emb hdisj) (by simpa using hcard),
    fun h hh I J hdisj hcard => by
      rw [hsa_L]
      exact he _ (List.mem_append_left _ (List.mem_map_of_mem hh)) (I.map eL) (J.map eL)
        (disjoint_map_emb hdisj) (by simpa using hcard)⟩,
    ⟨fun S => y (S.map eR), by simpa using hy0, fun j => by simpa [eR, projR] using hy1 (Fin.natAdd n₁ j),
    fun g hg I J hdisj hcard => by
      rw [hsa_R]
      exact hi _ (hliftR_mem g hg) (I.map eR) (J.map eR) (disjoint_map_emb hdisj) (by simpa using hcard),
    fun h hh I J hdisj hcard => by
      rw [hsa_R]
      exact he _ (List.mem_append_right _ (List.mem_map_of_mem hh)) (I.map eR) (J.map eR)
        (disjoint_map_emb hdisj) (by simpa using hcard)⟩⟩

private lemma lasSet_prod_sub {n₁ n₂ : ℕ} (P₁ : Relaxation01 n₁) (P₂ : Relaxation01 n₂) (r : ℕ) :
    lasSet (P₁.prod P₂) r ⊆ setProd (lasSet P₁ r) (lasSet P₂ r) := by
  rintro x ⟨y, hy0, hy1, hM, hi, he⟩
  let eL : Fin n₁ ↪ Fin (n₁ + n₂) := Fin.castAddEmb n₂
  let eR : Fin n₂ ↪ Fin (n₁ + n₂) := Fin.natAddEmb n₁
  let mapL : ∀ k, SubsetsLe n₁ k → SubsetsLe (n₁ + n₂) k := fun _ I => ⟨I.val.map eL, by simp [I.property]⟩
  let mapR : ∀ k, SubsetsLe n₂ k → SubsetsLe (n₁ + n₂) k := fun _ I => ⟨I.val.map eR, by simp [I.property]⟩
  have hlocL : ∀ g : AffineIneq n₁, localizingMatrix r g (fun S => y (S.map eL)) =
      (localizingMatrix r (AffineIneq.liftLeft (n₂ := n₂) g) y).submatrix (mapL r) (mapL r) := by
    intro g; ext I J
    simp only [localizingMatrix, Matrix.submatrix_apply, mapL, AffineIneq.liftLeft, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero, Finset.map_union,
      Finset.map_singleton, eL, Fin.castAddEmb_apply]
  have hlocR : ∀ g : AffineIneq n₂, localizingMatrix r g (fun S => y (S.map eR)) =
      (localizingMatrix r (AffineIneq.liftRight (n₁ := n₁) g) y).submatrix (mapR r) (mapR r) := by
    intro g; ext I J
    simp only [localizingMatrix, Matrix.submatrix_apply, mapR, AffineIneq.liftRight, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add, Finset.map_union,
      Finset.map_singleton, eR, Fin.natAddEmb_apply]
  have hliftL_mem : ∀ g ∈ P₁.allIneqs, AffineIneq.liftLeft (n₂ := n₂) g ∈ (P₁.prod P₂).allIneqs := by
    intro g hg
    simp only [Relaxation01.allIneqs, List.mem_append] at hg
    rcases hg with hbox | hineq
    · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hbox
      obtain ⟨i, rfl | rfl⟩ := hbox
      · have heq : AffineIneq.liftLeft (n₂ := n₂) (AffineIneq.boxLower i) =
            AffineIneq.boxLower (Fin.castAdd n₂ i) := by
          refine affineIneq_ext rfl fun j => ?_
          refine Fin.addCases (fun a => ?_) (fun b => ?_) j
          · simp [AffineIneq.liftLeft, AffineIneq.boxLower, Fin.castAdd_inj]
          · simp [AffineIneq.liftLeft, AffineIneq.boxLower, (castAdd_ne_natAdd i b).symm]
        rw [heq]; exact boxLower_mem_allIneqs _ _
      · have heq : AffineIneq.liftLeft (n₂ := n₂) (AffineIneq.boxUpper i) =
            AffineIneq.boxUpper (Fin.castAdd n₂ i) := by
          refine affineIneq_ext rfl fun j => ?_
          refine Fin.addCases (fun a => ?_) (fun b => ?_) j
          · simp [AffineIneq.liftLeft, AffineIneq.boxUpper, Fin.castAdd_inj]
          · simp [AffineIneq.liftLeft, AffineIneq.boxUpper, (castAdd_ne_natAdd i b).symm]
        rw [heq]; exact boxUpper_mem_allIneqs _ _
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hineq))
  have hliftR_mem : ∀ g ∈ P₂.allIneqs, AffineIneq.liftRight (n₁ := n₁) g ∈ (P₁.prod P₂).allIneqs := by
    intro g hg
    simp only [Relaxation01.allIneqs, List.mem_append] at hg
    rcases hg with hbox | hineq
    · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hbox
      obtain ⟨j, rfl | rfl⟩ := hbox
      · have heq : AffineIneq.liftRight (n₁ := n₁) (AffineIneq.boxLower j) =
            AffineIneq.boxLower (Fin.natAdd n₁ j) := by
          refine affineIneq_ext rfl fun idx => ?_
          refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
          · simp [AffineIneq.liftRight, AffineIneq.boxLower, castAdd_ne_natAdd a j]
          · simp [AffineIneq.liftRight, AffineIneq.boxLower, Fin.natAdd_inj]
        rw [heq]; exact boxLower_mem_allIneqs _ _
      · have heq : AffineIneq.liftRight (n₁ := n₁) (AffineIneq.boxUpper j) =
            AffineIneq.boxUpper (Fin.natAdd n₁ j) := by
          refine affineIneq_ext rfl fun idx => ?_
          refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
          · simp [AffineIneq.liftRight, AffineIneq.boxUpper, castAdd_ne_natAdd a j]
          · simp [AffineIneq.liftRight, AffineIneq.boxUpper, Fin.natAdd_inj]
        rw [heq]; exact boxUpper_mem_allIneqs _ _
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hineq))
  refine ⟨⟨fun S => y (S.map eL), by simpa using hy0, fun i => by simpa [eL, projL] using hy1 (Fin.castAdd n₂ i),
    ?_, fun g hg => by rw [hlocL]; exact (hi _ (hliftL_mem g hg)).submatrix _,
    fun h hh => by rw [hlocL, he _ (List.mem_append_left _ (List.mem_map_of_mem hh))]; rfl⟩,
    ⟨fun S => y (S.map eR), by simpa using hy0, fun j => by simpa [eR, projR] using hy1 (Fin.natAdd n₁ j),
    ?_, fun g hg => by rw [hlocR]; exact (hi _ (hliftR_mem g hg)).submatrix _,
    fun h hh => by rw [hlocR, he _ (List.mem_append_right _ (List.mem_map_of_mem hh))]; rfl⟩⟩
  · have : momentMatrix n₁ r (fun S => y (S.map eL)) = (momentMatrix (n₁ + n₂) r y).submatrix (mapL (r + 1)) (mapL (r + 1)) := by
      ext I J; simp [momentMatrix, mapL, Finset.map_union]
    rw [this]; exact hM.submatrix _
  · have : momentMatrix n₂ r (fun S => y (S.map eR)) = (momentMatrix (n₁ + n₂) r y).submatrix (mapR (r + 1)) (mapR (r + 1)) := by
      ext I J; simp [momentMatrix, mapR, Finset.map_union]
    rw [this]; exact hM.submatrix _

/-! ### Integer-point tensor lifting: `H(A) × {z₂} ⊆ H(A × B)` and `{z₁} × H(B) ⊆ H(A × B)` -/

private lemma cgClosure_liftL {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {z₂ : Fin n₂ → ℝ} (hz₂B : z₂ ∈ B) (hz₂bin : z₂ ∈ binaryCube n₂)
    {x₁ : Fin n₁ → ℝ} (hx₁ : x₁ ∈ cgClosure A) :
    pairVec x₁ z₂ ∈ cgClosure (setProd A B) := by
  classical
  refine ⟨⟨by simpa using hx₁.1, by simpa using hz₂B⟩, fun c b hb => ?_⟩
  let c₁ : Fin n₁ → ℤ := fun i => c (Fin.castAdd n₂ i)
  let c₂ : Fin n₂ → ℤ := fun j => c (Fin.natAdd n₁ j)
  let k₂ : ℤ := ∑ j : Fin n₂, if z₂ j = 1 then c₂ j else 0
  have hk₂ : (k₂ : ℝ) = ∑ j : Fin n₂, (c₂ j : ℝ) * z₂ j := by
    simp only [k₂, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by rcases hz₂bin j with h | h <;> simp [h]
  have hb₁ : ∀ y₁ ∈ A, ∑ i : Fin n₁, (c₁ i : ℝ) * y₁ i ≤ b - (k₂ : ℝ) := by
    intro y₁ hy₁
    have h := hb (pairVec y₁ z₂) ⟨by simpa using hy₁, by simpa using hz₂B⟩
    rw [Fin.sum_univ_add] at h
    simp only [pairVec, Fin.addCases_left, Fin.addCases_right] at h
    linarith
  have h1 := hx₁.2 c₁ (b - (k₂ : ℝ)) hb₁
  rw [Fin.sum_univ_add]
  simp only [pairVec, Fin.addCases_left, Fin.addCases_right]
  have hfl : ⌊b - (k₂ : ℝ)⌋ = ⌊b⌋ - k₂ := Int.floor_sub_intCast b k₂
  rw [hfl, Int.cast_sub] at h1
  linarith

private lemma cgClosure_liftR {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {z₁ : Fin n₁ → ℝ} (hz₁A : z₁ ∈ A) (hz₁bin : z₁ ∈ binaryCube n₁)
    {x₂ : Fin n₂ → ℝ} (hx₂ : x₂ ∈ cgClosure B) :
    pairVec z₁ x₂ ∈ cgClosure (setProd A B) := by
  classical
  refine ⟨⟨by simpa using hz₁A, by simpa using hx₂.1⟩, fun c b hb => ?_⟩
  let c₁ : Fin n₁ → ℤ := fun i => c (Fin.castAdd n₂ i)
  let c₂ : Fin n₂ → ℤ := fun j => c (Fin.natAdd n₁ j)
  let k₁ : ℤ := ∑ i : Fin n₁, if z₁ i = 1 then c₁ i else 0
  have hk₁ : (k₁ : ℝ) = ∑ i : Fin n₁, (c₁ i : ℝ) * z₁ i := by
    simp only [k₁, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by rcases hz₁bin i with h | h <;> simp [h]
  have hb₂ : ∀ y₂ ∈ B, ∑ j : Fin n₂, (c₂ j : ℝ) * y₂ j ≤ b - (k₁ : ℝ) := by
    intro y₂ hy₂
    have h := hb (pairVec z₁ y₂) ⟨by simpa using hz₁A, by simpa using hy₂⟩
    rw [Fin.sum_univ_add] at h
    simp only [pairVec, Fin.addCases_left, Fin.addCases_right] at h
    linarith
  have h2 := hx₂.2 c₂ (b - (k₁ : ℝ)) hb₂
  rw [Fin.sum_univ_add]
  simp only [pairVec, Fin.addCases_left, Fin.addCases_right]
  have hfl : ⌊b - (k₁ : ℝ)⌋ = ⌊b⌋ - k₁ := Int.floor_sub_intCast b k₁
  rw [hfl, Int.cast_sub] at h2
  linarith

private lemma splitClosure_liftL {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {z₂ : Fin n₂ → ℝ} (hz₂B : z₂ ∈ B) (hz₂bin : z₂ ∈ binaryCube n₂)
    {x₁ : Fin n₁ → ℝ} (hx₁ : x₁ ∈ splitClosure A) :
    pairVec x₁ z₂ ∈ splitClosure (setProd A B) := by
  classical
  refine ⟨⟨by simpa using hx₁.1, by simpa using hz₂B⟩, ?_⟩
  simp only [Set.mem_iInter]
  intro π _ π₀
  let π₁ : Fin n₁ → ℤ := fun i => π (Fin.castAdd n₂ i)
  let π₂ : Fin n₂ → ℤ := fun j => π (Fin.natAdd n₁ j)
  let k₂ : ℤ := ∑ j : Fin n₂, if z₂ j = 1 then π₂ j else 0
  have hk₂ : (k₂ : ℝ) = ∑ j : Fin n₂, (π₂ j : ℝ) * z₂ j := by
    simp only [k₂, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by rcases hz₂bin j with h | h <;> simp [h]
  by_cases hπ₁ : π₁ = 0
  · apply subset_convexHull ℝ
    refine ⟨⟨by simpa using hx₁.1, by simpa using hz₂B⟩, ?_⟩
    have hdot : ∑ idx : Fin (n₁ + n₂), (π idx : ℝ) * pairVec x₁ z₂ idx = (k₂ : ℝ) := by
      rw [Fin.sum_univ_add]
      have h0 : ∑ i : Fin n₁, (π (Fin.castAdd n₂ i) : ℝ) * pairVec x₁ z₂ (Fin.castAdd n₂ i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => by
          have : π (Fin.castAdd n₂ i) = 0 := congr_fun hπ₁ i
          simp [this]
      rw [h0, zero_add, hk₂]
      simp [pairVec, π₂]
    simp only [splitDisj, Set.mem_ofPred_eq, hdot]
    rcases le_or_gt k₂ π₀ with hle | hgt
    · left; exact_mod_cast hle
    · right; have hge : π₀ + 1 ≤ k₂ := by omega
      have hgeR : ((π₀ + 1 : ℤ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hge
      push_cast at hgeR; exact hgeR
  · have hmem := (Set.mem_iInter.mp ((Set.mem_iInter.mp ((Set.mem_iInter.mp hx₁.2) π₁)) hπ₁)) (π₀ - k₂)
    -- Affine lift y₁ ↦ pairVec y₁ z₂ sends convexHull (A ∩ D(π₁, π₀ - k₂)) into convexHull (A×B ∩ D(π, π₀))
    let fAff : (Fin n₁ → ℝ) →ᵃ[ℝ] (Fin (n₁ + n₂) → ℝ) :=
      { toFun := fun y₁ => pairVec y₁ z₂
        linear := { toFun := fun y₁ => pairVec y₁ 0,
                    map_add' := fun u v => by ext idx; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) idx <;> simp [pairVec],
                    map_smul' := fun c u => by ext idx; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) idx <;> simp [pairVec] }
        map_vadd' := fun p v => by ext idx; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) idx <;> simp [pairVec] }
    have himg : fAff x₁ ∈ fAff '' convexHull ℝ (A ∩ splitDisj π₁ (π₀ - k₂)) := ⟨x₁, hmem, rfl⟩
    rw [AffineMap.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨y₁, ⟨hy₁A, hyd⟩, rfl⟩
    refine ⟨⟨by simpa [fAff] using hy₁A, by simpa [fAff] using hz₂B⟩, ?_⟩
    have hdot : ∑ idx : Fin (n₁ + n₂), (π idx : ℝ) * pairVec y₁ z₂ idx =
        (∑ i : Fin n₁, (π₁ i : ℝ) * y₁ i) + (k₂ : ℝ) := by
      rw [Fin.sum_univ_add]; simp [pairVec, π₁, π₂, hk₂]
    simp only [splitDisj, Set.mem_ofPred_eq, fAff, AffineMap.coe_mk, hdot] at hyd ⊢
    rcases hyd with hle | hge
    · left; push_cast at hle; linarith
    · right; push_cast at hge; linarith

private lemma splitClosure_liftR {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {z₁ : Fin n₁ → ℝ} (hz₁A : z₁ ∈ A) (hz₁bin : z₁ ∈ binaryCube n₁)
    {x₂ : Fin n₂ → ℝ} (hx₂ : x₂ ∈ splitClosure B) :
    pairVec z₁ x₂ ∈ splitClosure (setProd A B) := by
  classical
  refine ⟨⟨by simpa using hz₁A, by simpa using hx₂.1⟩, ?_⟩
  simp only [Set.mem_iInter]
  intro π _ π₀
  let π₁ : Fin n₁ → ℤ := fun i => π (Fin.castAdd n₂ i)
  let π₂ : Fin n₂ → ℤ := fun j => π (Fin.natAdd n₁ j)
  let k₁ : ℤ := ∑ i : Fin n₁, if z₁ i = 1 then π₁ i else 0
  have hk₁ : (k₁ : ℝ) = ∑ i : Fin n₁, (π₁ i : ℝ) * z₁ i := by
    simp only [k₁, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by rcases hz₁bin i with h | h <;> simp [h]
  by_cases hπ₂ : π₂ = 0
  · apply subset_convexHull ℝ
    refine ⟨⟨by simpa using hz₁A, by simpa using hx₂.1⟩, ?_⟩
    have hdot : ∑ idx : Fin (n₁ + n₂), (π idx : ℝ) * pairVec z₁ x₂ idx = (k₁ : ℝ) := by
      rw [Fin.sum_univ_add]
      have h0 : ∑ j : Fin n₂, (π (Fin.natAdd n₁ j) : ℝ) * pairVec z₁ x₂ (Fin.natAdd n₁ j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => by
          have : π (Fin.natAdd n₁ j) = 0 := congr_fun hπ₂ j
          simp [this]
      rw [h0, add_zero, hk₁]
      simp [pairVec, π₁]
    simp only [splitDisj, Set.mem_ofPred_eq, hdot]
    rcases le_or_gt k₁ π₀ with hle | hgt
    · left; exact_mod_cast hle
    · right; have hge : π₀ + 1 ≤ k₁ := by omega
      have hgeR : ((π₀ + 1 : ℤ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hge
      push_cast at hgeR; exact hgeR
  · have hmem := (Set.mem_iInter.mp ((Set.mem_iInter.mp ((Set.mem_iInter.mp hx₂.2) π₂)) hπ₂)) (π₀ - k₁)
    let fAff : (Fin n₂ → ℝ) →ᵃ[ℝ] (Fin (n₁ + n₂) → ℝ) :=
      { toFun := fun y₂ => pairVec z₁ y₂
        linear := { toFun := fun y₂ => pairVec 0 y₂,
                    map_add' := fun u v => by ext idx; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) idx <;> simp [pairVec],
                    map_smul' := fun c u => by ext idx; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) idx <;> simp [pairVec] }
        map_vadd' := fun p v => by ext idx; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) idx <;> simp [pairVec] }
    have himg : fAff x₂ ∈ fAff '' convexHull ℝ (B ∩ splitDisj π₂ (π₀ - k₁)) := ⟨x₂, hmem, rfl⟩
    rw [AffineMap.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨y₂, ⟨hy₂B, hyd⟩, rfl⟩
    refine ⟨⟨by simpa [fAff] using hz₁A, by simpa [fAff] using hy₂B⟩, ?_⟩
    have hdot : ∑ idx : Fin (n₁ + n₂), (π idx : ℝ) * pairVec z₁ y₂ idx =
        (k₁ : ℝ) + ∑ j : Fin n₂, (π₂ j : ℝ) * y₂ j := by
      rw [Fin.sum_univ_add]; simp [pairVec, π₁, π₂, hk₁]
    simp only [splitDisj, Set.mem_ofPred_eq, fAff, AffineMap.coe_mk, hdot] at hyd ⊢
    rcases hyd with hle | hge
    · left; push_cast at hle; linarith
    · right; push_cast at hge; linarith

private lemma bccClosure_liftL {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {z₂ : Fin n₂ → ℝ} (hz₂B : z₂ ∈ B) (hz₂bin : z₂ ∈ binaryCube n₂)
    {x₁ : Fin n₁ → ℝ} (hx₁ : x₁ ∈ bccClosure A) :
    pairVec x₁ z₂ ∈ bccClosure (setProd A B) := by
  refine ⟨⟨by simpa using hx₁.1, by simpa using hz₂B⟩, ?_⟩
  simp only [Set.mem_iInter]
  intro idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
  · have hmem := Set.mem_iInter.mp hx₁.2 i
    let fAff : (Fin n₁ → ℝ) →ᵃ[ℝ] (Fin (n₁ + n₂) → ℝ) :=
      { toFun := fun y₁ => pairVec y₁ z₂
        linear := { toFun := fun y₁ => pairVec y₁ 0,
                    map_add' := fun u v => by ext k; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k <;> simp [pairVec],
                    map_smul' := fun c u => by ext k; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k <;> simp [pairVec] }
        map_vadd' := fun p v => by ext k; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k <;> simp [pairVec] }
    have himg : fAff x₁ ∈ fAff '' convexHull ℝ ((A ∩ {y | y i = 0}) ∪ (A ∩ {y | y i = 1})) :=
      ⟨x₁, hmem, rfl⟩
    rw [AffineMap.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨y₁, ⟨hy₁A, hy0⟩ | ⟨hy₁A, hy1⟩, rfl⟩
    · exact Or.inl ⟨⟨by simpa [fAff] using hy₁A, by simpa [fAff] using hz₂B⟩, by simpa [fAff, pairVec] using hy0⟩
    · exact Or.inr ⟨⟨by simpa [fAff] using hy₁A, by simpa [fAff] using hz₂B⟩, by simpa [fAff, pairVec] using hy1⟩
  · apply subset_convexHull ℝ
    rcases hz₂bin j with h0 | h1
    · exact Or.inl ⟨⟨by simpa using hx₁.1, by simpa using hz₂B⟩, by simpa [pairVec] using h0⟩
    · exact Or.inr ⟨⟨by simpa using hx₁.1, by simpa using hz₂B⟩, by simpa [pairVec] using h1⟩

private lemma bccClosure_liftR {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {z₁ : Fin n₁ → ℝ} (hz₁A : z₁ ∈ A) (hz₁bin : z₁ ∈ binaryCube n₁)
    {x₂ : Fin n₂ → ℝ} (hx₂ : x₂ ∈ bccClosure B) :
    pairVec z₁ x₂ ∈ bccClosure (setProd A B) := by
  refine ⟨⟨by simpa using hz₁A, by simpa using hx₂.1⟩, ?_⟩
  simp only [Set.mem_iInter]
  intro idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
  · apply subset_convexHull ℝ
    rcases hz₁bin i with h0 | h1
    · exact Or.inl ⟨⟨by simpa using hz₁A, by simpa using hx₂.1⟩, by simpa [pairVec] using h0⟩
    · exact Or.inr ⟨⟨by simpa using hz₁A, by simpa using hx₂.1⟩, by simpa [pairVec] using h1⟩
  · have hmem := Set.mem_iInter.mp hx₂.2 j
    let fAff : (Fin n₂ → ℝ) →ᵃ[ℝ] (Fin (n₁ + n₂) → ℝ) :=
      { toFun := fun y₂ => pairVec z₁ y₂
        linear := { toFun := fun y₂ => pairVec 0 y₂,
                    map_add' := fun u v => by ext k; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k <;> simp [pairVec],
                    map_smul' := fun c u => by ext k; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k <;> simp [pairVec] }
        map_vadd' := fun p v => by ext k; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k <;> simp [pairVec] }
    have himg : fAff x₂ ∈ fAff '' convexHull ℝ ((B ∩ {y | y j = 0}) ∪ (B ∩ {y | y j = 1})) :=
      ⟨x₂, hmem, rfl⟩
    rw [AffineMap.image_convexHull] at himg
    refine convexHull_mono ?_ himg
    rintro _ ⟨y₂, ⟨hy₂B, hy0⟩ | ⟨hy₂B, hy1⟩, rfl⟩
    · exact Or.inl ⟨⟨by simpa [fAff] using hz₁A, by simpa [fAff] using hy₂B⟩, by simpa [fAff, pairVec] using hy0⟩
    · exact Or.inr ⟨⟨by simpa [fAff] using hz₁A, by simpa [fAff] using hy₂B⟩, by simpa [fAff, pairVec] using hy1⟩

/-- Congruence lift matrix for `LS` and `LS_+`: maps `Y₁` on `Option (Fin n₁)` to `L * Y₁ * Lᵀ`
on `Option (Fin (n₁ + n₂))` by tensoring with a fixed binary point `z₂`. -/
private def lsLiftMatL {n₁ n₂ : ℕ} (z₂ : Fin n₂ → ℝ) :
    Matrix (Option (Fin (n₁ + n₂))) (Option (Fin n₁)) ℝ := fun a b =>
  match a, b with
  | none, none => 1
  | some idx, b =>
    Fin.addCases
      (fun i => if b = some i then 1 else 0)
      (fun j => if b = none then z₂ j else 0)
      idx
  | none, some _ => 0

private def lsLiftMatR {n₁ n₂ : ℕ} (z₁ : Fin n₁ → ℝ) :
    Matrix (Option (Fin (n₁ + n₂))) (Option (Fin n₂)) ℝ := fun a b =>
  match a, b with
  | none, none => 1
  | some idx, b =>
    Fin.addCases
      (fun i => if b = none then z₁ i else 0)
      (fun j => if b = some j then 1 else 0)
      idx
  | none, some _ => 0

private lemma isLSMatrix_liftL {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {x₁ : Fin n₁ → ℝ} (hx₁A : x₁ ∈ A) {z₂ : Fin n₂ → ℝ} (hz₂B : z₂ ∈ B) (hz₂bin : z₂ ∈ binaryCube n₂)
    {Y₁ : Matrix (Option (Fin n₁)) (Option (Fin n₁)) ℝ} (hY₁ : IsLSMatrix A x₁ Y₁) :
    IsLSMatrix (setProd A B) (pairVec x₁ z₂) (lsLiftMatL (n₁ := n₁) z₂ * Y₁ * (lsLiftMatL (n₁ := n₁) z₂)ᵀ) := by
  let L : Matrix (Option (Fin (n₁ + n₂))) (Option (Fin n₁)) ℝ := lsLiftMatL (n₁ := n₁) z₂
  let Y : Matrix (Option (Fin (n₁ + n₂))) (Option (Fin (n₁ + n₂))) ℝ := L * Y₁ * Lᵀ
  change IsLSMatrix (setProd A B) (pairVec x₁ z₂) Y
  have hY1_symm : ∀ a b, Y₁ a b = Y₁ b a := fun a b => hY₁.2.1.apply b a
  have hLY : ∀ a b, (L * Y₁) a b = match a with
      | none => Y₁ none b
      | some idx => Fin.addCases (fun i => Y₁ (some i) b) (fun j => z₂ j * Y₁ none b) idx := by
    intro a b
    rw [Matrix.mul_apply, Fintype.sum_option]
    cases a with
    | none => simp [L, lsLiftMatL]
    | some idx =>
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp [L, lsLiftMatL, Finset.sum_ite_eq']
      · simp [L, lsLiftMatL]
  have hY_val : ∀ a b, Y a b = match a, b with
      | none, none => 1
      | none, some idx => Fin.addCases (fun i => x₁ i) (fun j => z₂ j) idx
      | some idx, none => Fin.addCases (fun i => x₁ i) (fun j => z₂ j) idx
      | some idx₁, some idx₂ =>
        Fin.addCases
          (fun i₁ => Fin.addCases (fun i₂ => Y₁ (some i₁) (some i₂)) (fun j₂ => x₁ i₁ * z₂ j₂) idx₂)
          (fun j₁ => Fin.addCases (fun i₂ => z₂ j₁ * x₁ i₂) (fun j₂ => z₂ j₁ * z₂ j₂) idx₂)
          idx₁ := by
    intro a b
    change (L * Y₁ * Lᵀ) a b = _
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [hLY, Matrix.transpose_apply]
    cases a with
    | none =>
      cases b with
      | none => simp [L, lsLiftMatL, hY₁.2.2.1]
      | some idx =>
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · simp [L, lsLiftMatL, Finset.sum_ite_eq', (hY₁.2.2.2.1 i).1]
        · simp [L, lsLiftMatL, hY₁.2.2.1]
    | some idx₁ =>
      cases b with
      | none =>
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx₁
        · simp [L, lsLiftMatL, hY1_symm (some i) none, (hY₁.2.2.2.1 i).1]
        · simp [L, lsLiftMatL, hY₁.2.2.1]
      | some idx₂ =>
        refine Fin.addCases (fun i₁ => ?_) (fun j₁ => ?_) idx₁ <;>
          refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) idx₂
        · simp [L, lsLiftMatL, Finset.sum_ite_eq']
        · simp [L, lsLiftMatL, hY1_symm (some i₁) none, (hY₁.2.2.2.1 i₁).1]
        · simp [L, lsLiftMatL, Finset.sum_ite_eq', (hY₁.2.2.2.1 i₂).1]
        · simp [L, lsLiftMatL, hY₁.2.2.1]
  refine ⟨fun idx => Fin.addCases (fun i => by simpa [pairVec] using hY₁.1 i)
      (fun j => by simp only [pairVec, Fin.addCases_right]; rcases hz₂bin j with h | h <;> simp [h]) idx,
    ?_, by rw [hY_val], ?_, ?_, ?_⟩
  · ext a b
    rw [Matrix.transpose_apply, hY_val, hY_val]
    cases a <;> cases b <;> try rfl
    rename_i idx₁ idx₂
    refine Fin.addCases (fun i₁ => ?_) (fun j₁ => ?_) idx₁ <;>
      refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) idx₂ <;>
      simp [hY1_symm, mul_comm]
  · intro idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · exact ⟨by simp [hY_val, pairVec], by simp [hY_val, pairVec, (hY₁.2.2.2.1 i).2]⟩
    · exact ⟨by simp [hY_val, pairVec], by simp only [hY_val, Fin.addCases_right, pairVec]; rcases hz₂bin j with h | h <;> simp [h]⟩
  · intro idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · obtain ⟨y₁, hy₁A, hy₁⟩ := hY₁.2.2.2.2.1 i
      refine ⟨pairVec y₁ z₂, ⟨by simpa using hy₁A, by simpa using hz₂B⟩, fun idx' => ?_⟩
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) idx'
      · simp [hY_val, pairVec, hy₁ i']
      · simp [hY_val, pairVec, mul_comm]
    · refine ⟨pairVec x₁ z₂, ⟨by simpa using hx₁A, by simpa using hz₂B⟩, fun idx' => ?_⟩
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) idx'
      · simp [hY_val, pairVec, mul_comm]
      · simp [hY_val, pairVec, mul_comm]
  · intro idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · obtain ⟨w₁, hw₁A, hw₁⟩ := hY₁.2.2.2.2.2 i
      refine ⟨pairVec w₁ z₂, ⟨by simpa using hw₁A, by simpa using hz₂B⟩, fun idx' => ?_⟩
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) idx'
      · have h1 := hw₁ i'
        rw [hY1_symm (some i') none, (hY₁.2.2.2.1 i').1] at h1
        simp [hY_val, pairVec, h1]
      · simp only [hY_val, Fin.addCases_left, Fin.addCases_right, pairVec]; ring
    · refine ⟨pairVec x₁ z₂, ⟨by simpa using hx₁A, by simpa using hz₂B⟩, fun idx' => ?_⟩
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) idx'
      · simp only [hY_val, Fin.addCases_left, Fin.addCases_right, pairVec]; ring
      · simp only [hY_val, Fin.addCases_right, pairVec]; ring

private lemma isLSMatrix_liftR {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {z₁ : Fin n₁ → ℝ} (hz₁A : z₁ ∈ A) (hz₁bin : z₁ ∈ binaryCube n₁) {x₂ : Fin n₂ → ℝ} (hx₂B : x₂ ∈ B)
    {Y₂ : Matrix (Option (Fin n₂)) (Option (Fin n₂)) ℝ} (hY₂ : IsLSMatrix B x₂ Y₂) :
    IsLSMatrix (setProd A B) (pairVec z₁ x₂) (lsLiftMatR (n₂ := n₂) z₁ * Y₂ * (lsLiftMatR (n₂ := n₂) z₁)ᵀ) := by
  let L : Matrix (Option (Fin (n₁ + n₂))) (Option (Fin n₂)) ℝ := lsLiftMatR (n₂ := n₂) z₁
  let Y : Matrix (Option (Fin (n₁ + n₂))) (Option (Fin (n₁ + n₂))) ℝ := L * Y₂ * Lᵀ
  change IsLSMatrix (setProd A B) (pairVec z₁ x₂) Y
  have hY2_symm : ∀ a b, Y₂ a b = Y₂ b a := fun a b => hY₂.2.1.apply b a
  have hLY : ∀ a b, (L * Y₂) a b = match a with
      | none => Y₂ none b
      | some idx => Fin.addCases (fun i => z₁ i * Y₂ none b) (fun j => Y₂ (some j) b) idx := by
    intro a b
    rw [Matrix.mul_apply, Fintype.sum_option]
    cases a with
    | none => simp [L, lsLiftMatR]
    | some idx =>
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp [L, lsLiftMatR]
      · simp [L, lsLiftMatR, Finset.sum_ite_eq']
  have hY_val : ∀ a b, Y a b = match a, b with
      | none, none => 1
      | none, some idx => Fin.addCases (fun i => z₁ i) (fun j => x₂ j) idx
      | some idx, none => Fin.addCases (fun i => z₁ i) (fun j => x₂ j) idx
      | some idx₁, some idx₂ =>
        Fin.addCases
          (fun i₁ => Fin.addCases (fun i₂ => z₁ i₁ * z₁ i₂) (fun j₂ => z₁ i₁ * x₂ j₂) idx₂)
          (fun j₁ => Fin.addCases (fun i₂ => x₂ j₁ * z₁ i₂) (fun j₂ => Y₂ (some j₁) (some j₂)) idx₂)
          idx₁ := by
    intro a b
    change (L * Y₂ * Lᵀ) a b = _
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [hLY, Matrix.transpose_apply]
    cases a with
    | none =>
      cases b with
      | none => simp [L, lsLiftMatR, hY₂.2.2.1]
      | some idx =>
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · simp [L, lsLiftMatR, hY₂.2.2.1]
        · simp [L, lsLiftMatR, Finset.sum_ite_eq', (hY₂.2.2.2.1 j).1]
    | some idx₁ =>
      cases b with
      | none =>
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx₁
        · simp [L, lsLiftMatR, hY₂.2.2.1]
        · simp [L, lsLiftMatR, hY2_symm (some j) none, (hY₂.2.2.2.1 j).1]
      | some idx₂ =>
        refine Fin.addCases (fun i₁ => ?_) (fun j₁ => ?_) idx₁ <;>
          refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) idx₂
        · simp [L, lsLiftMatR, hY₂.2.2.1]
        · simp [L, lsLiftMatR, Finset.sum_ite_eq', (hY₂.2.2.2.1 j₂).1]
        · simp [L, lsLiftMatR, hY2_symm (some j₁) none, (hY₂.2.2.2.1 j₁).1]
        · simp [L, lsLiftMatR, Finset.sum_ite_eq']
  refine ⟨fun idx => Fin.addCases (fun i => by simp only [pairVec, Fin.addCases_left]; rcases hz₁bin i with h | h <;> simp [h])
      (fun j => by simpa [pairVec] using hY₂.1 j) idx,
    ?_, by rw [hY_val], ?_, ?_, ?_⟩
  · ext a b
    rw [Matrix.transpose_apply, hY_val, hY_val]
    cases a <;> cases b <;> try rfl
    rename_i idx₁ idx₂
    refine Fin.addCases (fun i₁ => ?_) (fun j₁ => ?_) idx₁ <;>
      refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) idx₂ <;>
      simp [hY2_symm, mul_comm]
  · intro idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · exact ⟨by simp [hY_val, pairVec], by simp only [hY_val, Fin.addCases_left, pairVec]; rcases hz₁bin i with h | h <;> simp [h]⟩
    · exact ⟨by simp [hY_val, pairVec], by simp [hY_val, pairVec, (hY₂.2.2.2.1 j).2]⟩
  · intro idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · refine ⟨pairVec z₁ x₂, ⟨by simpa using hz₁A, by simpa using hx₂B⟩, fun idx' => ?_⟩
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) idx'
      · simp [hY_val, pairVec, mul_comm]
      · simp [hY_val, pairVec, mul_comm]
    · obtain ⟨y₂, hy₂B, hy₂⟩ := hY₂.2.2.2.2.1 j
      refine ⟨pairVec z₁ y₂, ⟨by simpa using hz₁A, by simpa using hy₂B⟩, fun idx' => ?_⟩
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) idx'
      · simp [hY_val, pairVec, mul_comm]
      · simp [hY_val, pairVec, hy₂ j']
  · intro idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · refine ⟨pairVec z₁ x₂, ⟨by simpa using hz₁A, by simpa using hx₂B⟩, fun idx' => ?_⟩
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) idx'
      · simp only [hY_val, Fin.addCases_left, pairVec]; ring
      · simp only [hY_val, Fin.addCases_left, Fin.addCases_right, pairVec]; ring
    · obtain ⟨w₂, hw₂B, hw₂⟩ := hY₂.2.2.2.2.2 j
      refine ⟨pairVec z₁ w₂, ⟨by simpa using hz₁A, by simpa using hw₂B⟩, fun idx' => ?_⟩
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) idx'
      · simp only [hY_val, Fin.addCases_left, Fin.addCases_right, pairVec]; ring
      · have h2 := hw₂ j'
        rw [hY2_symm (some j') none, (hY₂.2.2.2.1 j').1] at h2
        simp [hY_val, pairVec, h2]

private lemma lsClosure_liftL {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {z₂ : Fin n₂ → ℝ} (hz₂B : z₂ ∈ B) (hz₂bin : z₂ ∈ binaryCube n₂)
    {x₁ : Fin n₁ → ℝ} (hx₁ : x₁ ∈ lsClosure A) :
    pairVec x₁ z₂ ∈ lsClosure (setProd A B) :=
  let ⟨hx₁A, Y₁, hY₁⟩ := hx₁
  ⟨⟨by simpa using hx₁A, by simpa using hz₂B⟩, _, isLSMatrix_liftL hx₁A hz₂B hz₂bin hY₁⟩

private lemma lsClosure_liftR {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {z₁ : Fin n₁ → ℝ} (hz₁A : z₁ ∈ A) (hz₁bin : z₁ ∈ binaryCube n₁)
    {x₂ : Fin n₂ → ℝ} (hx₂ : x₂ ∈ lsClosure B) :
    pairVec z₁ x₂ ∈ lsClosure (setProd A B) :=
  let ⟨hx₂B, Y₂, hY₂⟩ := hx₂
  ⟨⟨by simpa using hz₁A, by simpa using hx₂B⟩, _, isLSMatrix_liftR hz₁A hz₁bin hx₂B hY₂⟩

private lemma lsPlusClosure_liftL {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {z₂ : Fin n₂ → ℝ} (hz₂B : z₂ ∈ B) (hz₂bin : z₂ ∈ binaryCube n₂)
    {x₁ : Fin n₁ → ℝ} (hx₁ : x₁ ∈ lsPlusClosure A) :
    pairVec x₁ z₂ ∈ lsPlusClosure (setProd A B) := by
  obtain ⟨hx₁A, Y₁, hY₁, hpsd₁⟩ := hx₁
  refine ⟨⟨by simpa using hx₁A, by simpa using hz₂B⟩, _, isLSMatrix_liftL hx₁A hz₂B hz₂bin hY₁, ?_⟩
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hpsd₁.mul_mul_conjTranspose_same (lsLiftMatL (n₁ := n₁) z₂)

private lemma lsPlusClosure_liftR {n₁ n₂ : ℕ} {A : Set (Fin n₁ → ℝ)} {B : Set (Fin n₂ → ℝ)}
    {z₁ : Fin n₁ → ℝ} (hz₁A : z₁ ∈ A) (hz₁bin : z₁ ∈ binaryCube n₁)
    {x₂ : Fin n₂ → ℝ} (hx₂ : x₂ ∈ lsPlusClosure B) :
    pairVec z₁ x₂ ∈ lsPlusClosure (setProd A B) := by
  obtain ⟨hx₂B, Y₂, hY₂, hpsd₂⟩ := hx₂
  refine ⟨⟨by simpa using hz₁A, by simpa using hx₂B⟩, _, isLSMatrix_liftR hz₁A hz₁bin hx₂B hY₂, ?_⟩
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hpsd₂.mul_mul_conjTranspose_same (lsLiftMatR (n₂ := n₂) z₁)

/-! ### Moment tensoring for `SA` and `Las` -/

private def splitL {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂))) : Finset (Fin n₁) :=
  Finset.univ.filter fun i => Fin.castAdd n₂ i ∈ S

private def splitR {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂))) : Finset (Fin n₂) :=
  Finset.univ.filter fun j => Fin.natAdd n₁ j ∈ S

private lemma splitL_union {n₁ n₂ : ℕ} (A B : Finset (Fin (n₁ + n₂))) :
    splitL (A ∪ B) = splitL A ∪ splitL B := by
  ext i; simp [splitL]

private lemma splitR_union {n₁ n₂ : ℕ} (A B : Finset (Fin (n₁ + n₂))) :
    splitR (A ∪ B) = splitR A ∪ splitR B := by
  ext j; simp [splitR]

private lemma prod_binary_union {n : ℕ} {z : Fin n → ℝ} (hz : z ∈ binaryCube n)
    (A B : Finset (Fin n)) :
    (∏ i ∈ A, z i) * (∏ i ∈ B, z i) = ∏ i ∈ A ∪ B, z i := by
  classical
  have hsq : ∀ i : Fin n, z i * z i = z i := fun i => by rcases hz i with h | h <;> simp [h]
  rw [← Finset.prod_union_inter]
  have hinter : (∏ i ∈ A ∩ B, z i) * (∏ i ∈ A ∩ B, z i) = ∏ i ∈ A ∩ B, z i := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hsq i
  calc (∏ i ∈ A ∪ B, z i) * (∏ i ∈ A ∩ B, z i)
      = (∏ i ∈ (A ∪ B) \ (A ∩ B), z i) * (∏ i ∈ A ∩ B, z i) * (∏ i ∈ A ∩ B, z i) := by
        rw [Finset.prod_sdiff Finset.inter_subset_union]
    _ = (∏ i ∈ (A ∪ B) \ (A ∩ B), z i) * ((∏ i ∈ A ∩ B, z i) * (∏ i ∈ A ∩ B, z i)) := by ring
    _ = (∏ i ∈ (A ∪ B) \ (A ∩ B), z i) * (∏ i ∈ A ∩ B, z i) := by rw [hinter]
    _ = ∏ i ∈ A ∪ B, z i := Finset.prod_sdiff Finset.inter_subset_union

private lemma saExpr_tensorL {n₁ n₂ : ℕ} (y₁ : Finset (Fin n₁) → ℝ)
    {z₂ : Fin n₂ → ℝ} (hz₂bin : z₂ ∈ binaryCube n₂)
    (I J : Finset (Fin (n₁ + n₂))) :
    let y : Finset (Fin (n₁ + n₂)) → ℝ := fun S => y₁ (splitL S) * ∏ j ∈ splitR S, z₂ j
    (∀ g : AffineIneq n₁,
      saExpr (AffineIneq.liftLeft (n₂ := n₂) g) y I J =
        (∏ j ∈ splitR I, z₂ j) * (∏ j ∈ splitR J, (1 - z₂ j)) * saExpr g y₁ (splitL I) (splitL J)) ∧
    (∀ g : AffineIneq n₂,
      saExpr (AffineIneq.liftRight (n₁ := n₁) g) y I J =
        g.eval z₂ * (∏ j ∈ splitR I, z₂ j) * (∏ j ∈ splitR J, (1 - z₂ j)) *
          (∑ K₁ ∈ (splitL J).powerset, (-1 : ℝ) ^ K₁.card * y₁ (splitL I ∪ K₁))) := by
  classical
  intro y
  -- Decompose K ∈ J.powerset as (K₁, K₂) ∈ (splitL J).powerset × (splitR J).powerset
  let eJ : (Finset (Fin n₁) × Finset (Fin n₂)) → Finset (Fin (n₁ + n₂)) := fun p =>
    p.1.map (Fin.castAddEmb n₂) ∪ p.2.map (Fin.natAddEmb n₁)
  have hsum_J : ∀ (F : Finset (Fin n₁) → Finset (Fin n₂) → ℝ),
      ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * F (splitL K) (splitR K) =
        ∑ K₁ ∈ (splitL J).powerset, ∑ K₂ ∈ (splitR J).powerset,
          (-1 : ℝ) ^ K₁.card * (-1 : ℝ) ^ K₂.card * F K₁ K₂ := by
    intro F
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun K _ => (splitL K, splitR K)) ?_ ?_ ?_ ?_
    · intro K hK
      have hKJ : K ⊆ J := Finset.mem_powerset.mp hK
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKJ (Finset.mem_filter.mp hi).2⟩,
         Finset.mem_powerset.mpr fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKJ (Finset.mem_filter.mp hj).2⟩⟩
    · intro K₁ _ K₂ _ heq
      have h1 := congr_arg Prod.fst heq
      have h2 := congr_arg Prod.snd heq
      ext idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · have := Finset.ext_iff.mp h1 i; simpa [splitL] using this
      · have := Finset.ext_iff.mp h2 j; simpa [splitR] using this
    · intro ⟨K₁, K₂⟩ hK
      obtain ⟨hK1, hK2⟩ := Finset.mem_product.mp hK
      have hK1J := Finset.mem_powerset.mp hK1
      have hK2J := Finset.mem_powerset.mp hK2
      refine ⟨eJ (K₁, K₂), Finset.mem_powerset.mpr ?_, ?_⟩
      · intro idx hidx
        simp only [eJ, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at hidx
        rcases hidx with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · exact (Finset.mem_filter.mp (hK1J hi)).2
        · exact (Finset.mem_filter.mp (hK2J hj)).2
      · apply Prod.ext
        · ext i; simp only [eJ, splitL, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
          constructor
          · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
            · exact (Fin.castAdd_inj.mp h) ▸ ha
            · exact absurd h.symm (castAdd_ne_natAdd i b)
          · intro hi; exact Or.inl ⟨i, hi, rfl⟩
        · ext j; simp only [eJ, splitR, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
          constructor
          · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
            · exact absurd h (castAdd_ne_natAdd a j)
            · exact (Fin.ext (by have := congr_arg Fin.val h; simp at this; omega)) ▸ hb
          · intro hj; exact Or.inr ⟨j, hj, rfl⟩
    · intro K _
      have hcard : K.card = (splitL K).card + (splitR K).card := by
        have hEq : K = eJ (splitL K, splitR K) := by
          ext idx; refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
          · simp only [eJ, splitL, splitR, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
              Fin.natAddEmb_apply, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hi; exact Or.inl ⟨i, hi, rfl⟩
            · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
              · exact (Fin.castAdd_inj.mp h) ▸ ha
              · exact absurd h.symm (castAdd_ne_natAdd i b)
          · simp only [eJ, splitL, splitR, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
              Fin.natAddEmb_apply, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hj; exact Or.inr ⟨j, hj, rfl⟩
            · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
              · exact absurd h (castAdd_ne_natAdd a j)
              · exact (Fin.ext (by have := congr_arg Fin.val h; simp at this; omega)) ▸ hb
        have hdisj : Disjoint ((splitL K).map (Fin.castAddEmb n₂)) ((splitR K).map (Fin.natAddEmb n₁)) := by
          rw [Finset.disjoint_left]; intro idx h1 h2
          simp only [Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at h1 h2
          obtain ⟨i, _, rfl⟩ := h1; obtain ⟨j, _, he⟩ := h2
          exact castAdd_ne_natAdd i j he.symm
        conv_lhs => rw [hEq]
        simp [eJ, Finset.card_union_of_disjoint hdisj]
      rw [hcard, pow_add]
  have hprod_J2 : ∑ K₂ ∈ (splitR J).powerset, (-1 : ℝ) ^ K₂.card * ∏ j ∈ K₂, z₂ j =
      ∏ j ∈ splitR J, (1 - z₂ j) := by
    have h1 := Finset.prod_add (fun j => -z₂ j) (fun _ : Fin n₂ => (1 : ℝ)) (splitR J)
    have hsub : ∏ j ∈ splitR J, (1 - z₂ j) = ∏ j ∈ splitR J, (-z₂ j + 1) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [hsub, h1]
    refine Finset.sum_congr rfl fun K₂ _ => by simp [Finset.prod_neg]
  constructor
  · intro g
    unfold saExpr
    have hrewrite : ∀ K : Finset (Fin (n₁ + n₂)),
        (AffineIneq.liftLeft (n₂ := n₂) g).d * y (I ∪ K) -
          ∑ s : Fin (n₁ + n₂), (AffineIneq.liftLeft (n₂ := n₂) g).a s * y (I ∪ K ∪ {s}) =
        (∏ j ∈ splitR I, z₂ j) * (∏ j ∈ splitR K, z₂ j) *
          (g.d * y₁ (splitL I ∪ splitL K) - ∑ s : Fin n₁, g.a s * y₁ (splitL I ∪ splitL K ∪ {s})) := by
      intro K
      simp only [AffineIneq.liftLeft, y, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
        zero_mul, Finset.sum_const_zero, add_zero]
      have hsL : ∀ s : Fin n₁, splitL (I ∪ K ∪ {Fin.castAdd n₂ s}) = splitL I ∪ splitL K ∪ {s} := by
        intro s; ext i; simp [splitL, Fin.castAdd_inj]
      have hsR : ∀ s : Fin n₁, splitR (I ∪ K ∪ {Fin.castAdd n₂ s}) = splitR I ∪ splitR K := by
        intro s; ext j; simp [splitR, (castAdd_ne_natAdd _ _).symm]
      simp_rw [hsL, hsR, splitL_union, splitR_union, ← prod_binary_union hz₂bin]
      rw [mul_sub, Finset.mul_sum]
      congr 1; ring
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hrewrite]
    rw [hsum_J (fun K₁ K₂ => (∏ j ∈ splitR I, z₂ j) * (∏ j ∈ K₂, z₂ j) *
      (g.d * y₁ (splitL I ∪ K₁) - ∑ s : Fin n₁, g.a s * y₁ (splitL I ∪ K₁ ∪ {s})))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K₁ _ => ?_
    have : ∑ K₂ ∈ (splitR J).powerset,
        (-1 : ℝ) ^ K₁.card * (-1 : ℝ) ^ K₂.card *
          ((∏ j ∈ splitR I, z₂ j) * (∏ j ∈ K₂, z₂ j) *
            (g.d * y₁ (splitL I ∪ K₁) - ∑ s : Fin n₁, g.a s * y₁ (splitL I ∪ K₁ ∪ {s}))) =
        (∏ j ∈ splitR I, z₂ j) * (∑ K₂ ∈ (splitR J).powerset, (-1 : ℝ) ^ K₂.card * ∏ j ∈ K₂, z₂ j) *
          ((-1 : ℝ) ^ K₁.card * (g.d * y₁ (splitL I ∪ K₁) - ∑ s : Fin n₁, g.a s * y₁ (splitL I ∪ K₁ ∪ {s}))) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun K₂ _ => by ring
    rw [this, hprod_J2]
  · intro g
    unfold saExpr
    have hrewrite : ∀ K : Finset (Fin (n₁ + n₂)),
        (AffineIneq.liftRight (n₁ := n₁) g).d * y (I ∪ K) -
          ∑ s : Fin (n₁ + n₂), (AffineIneq.liftRight (n₁ := n₁) g).a s * y (I ∪ K ∪ {s}) =
        g.eval z₂ * (∏ j ∈ splitR I, z₂ j) * (∏ j ∈ splitR K, z₂ j) * y₁ (splitL I ∪ splitL K) := by
      intro K
      simp only [AffineIneq.liftRight, AffineIneq.eval, y, Fin.sum_univ_add, Fin.addCases_left,
        Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add]
      have hsL : ∀ s : Fin n₂, splitL (I ∪ K ∪ {Fin.natAdd n₁ s}) = splitL I ∪ splitL K := by
        intro s; ext i; simp [splitL, castAdd_ne_natAdd]
      have hsR : ∀ s : Fin n₂, splitR (I ∪ K ∪ {Fin.natAdd n₁ s}) = splitR I ∪ splitR K ∪ {s} := by
        intro s; ext j; simp [splitR, Fin.natAdd_inj]
      simp_rw [hsL, hsR, splitL_union, splitR_union]
      have hprod_s : ∀ s : Fin n₂, ∏ j ∈ splitR I ∪ splitR K ∪ {s}, z₂ j =
          (∏ j ∈ splitR I, z₂ j) * (∏ j ∈ splitR K, z₂ j) * z₂ s := fun s => by
        rw [← prod_binary_union hz₂bin, ← prod_binary_union hz₂bin, Finset.prod_singleton]
      simp_rw [hprod_s, ← prod_binary_union hz₂bin]
      have hsum : ∑ s : Fin n₂, g.a s * (y₁ (splitL I ∪ splitL K) * ((∏ j ∈ splitR I, z₂ j) * (∏ j ∈ splitR K, z₂ j) * z₂ s)) =
          (∑ s : Fin n₂, g.a s * z₂ s) * ((∏ j ∈ splitR I, z₂ j) * (∏ j ∈ splitR K, z₂ j) * y₁ (splitL I ∪ splitL K)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [hsum]; ring
    simp_rw [hrewrite]
    rw [hsum_J (fun K₁ K₂ => g.eval z₂ * (∏ j ∈ splitR I, z₂ j) * (∏ j ∈ K₂, z₂ j) * y₁ (splitL I ∪ K₁))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K₁ _ => ?_
    have : ∑ K₂ ∈ (splitR J).powerset,
        (-1 : ℝ) ^ K₁.card * (-1 : ℝ) ^ K₂.card *
          (g.eval z₂ * (∏ j ∈ splitR I, z₂ j) * (∏ j ∈ K₂, z₂ j) * y₁ (splitL I ∪ K₁)) =
        g.eval z₂ * (∏ j ∈ splitR I, z₂ j) *
          (∑ K₂ ∈ (splitR J).powerset, (-1 : ℝ) ^ K₂.card * ∏ j ∈ K₂, z₂ j) *
          ((-1 : ℝ) ^ K₁.card * y₁ (splitL I ∪ K₁)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun K₂ _ => by ring
    rw [this, hprod_J2]

private lemma saSet_liftL {n₁ n₂ : ℕ} {P₁ : Relaxation01 n₁} {P₂ : Relaxation01 n₂}
    {z₂ : Fin n₂ → ℝ} (hz₂ : z₂ ∈ P₂.intPoints) {t : ℕ}
    {x₁ : Fin n₁ → ℝ} (hx₁ : x₁ ∈ saSet P₁ t) :
    pairVec x₁ z₂ ∈ saSet (P₁.prod P₂) t := by
  classical
  obtain ⟨y₁, hy0, hy1, hi, he⟩ := hx₁
  let y : Finset (Fin (n₁ + n₂)) → ℝ := fun S => y₁ (splitL S) * ∏ j ∈ splitR S, z₂ j
  have hz₂nn : ∀ j, 0 ≤ z₂ j ∧ 0 ≤ 1 - z₂ j := fun j => ⟨(hz₂.1.1 j).1, by linarith [(hz₂.1.1 j).2]⟩
  have hdisj_L : ∀ {I J : Finset (Fin (n₁ + n₂))}, Disjoint I J → Disjoint (splitL I) (splitL J) := by
    intro I J hdisj
    rw [Finset.disjoint_left] at hdisj ⊢
    intro i hiI hiJ
    exact hdisj (Finset.mem_filter.mp hiI).2 (Finset.mem_filter.mp hiJ).2
  have hcard_L : ∀ S : Finset (Fin (n₁ + n₂)), (splitL S).card ≤ S.card := by
    intro S
    have hsub : (splitL S).map (Fin.castAddEmb n₂) ⊆ S := by
      intro idx hidx
      simp only [Finset.mem_map, Fin.castAddEmb_apply, splitL, Finset.mem_filter, Finset.mem_univ,
        true_and] at hidx
      obtain ⟨i, hi, rfl⟩ := hidx; exact hi
    simpa using Finset.card_le_card hsub
  have hy1_const_nn : ∀ I₁ J₁ : Finset (Fin n₁), Disjoint I₁ J₁ → I₁.card + J₁.card ≤ t →
      0 ≤ ∑ K₁ ∈ J₁.powerset, (-1 : ℝ) ^ K₁.card * y₁ (I₁ ∪ K₁) := by
    intro I₁ J₁ hdisj hcard
    by_cases hn1 : n₁ = 0
    · subst hn1
      have hI : I₁ = ∅ := Subsingleton.elim _ _
      have hJ : J₁ = ∅ := Subsingleton.elim _ _
      simp [hI, hJ, hy0]
    · have h0 := hi (AffineIneq.boxLower ⟨0, Nat.pos_of_ne_zero hn1⟩) (boxLower_mem_allIneqs P₁ _) I₁ J₁ hdisj hcard
      have h1 := hi (AffineIneq.boxUpper ⟨0, Nat.pos_of_ne_zero hn1⟩) (boxUpper_mem_allIneqs P₁ _) I₁ J₁ hdisj hcard
      have hsum : saExpr (AffineIneq.boxLower ⟨0, Nat.pos_of_ne_zero hn1⟩) y₁ I₁ J₁ +
          saExpr (AffineIneq.boxUpper ⟨0, Nat.pos_of_ne_zero hn1⟩) y₁ I₁ J₁ =
          ∑ K₁ ∈ J₁.powerset, (-1 : ℝ) ^ K₁.card * y₁ (I₁ ∪ K₁) := by
        unfold saExpr
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun K₁ _ => ?_
        simp only [AffineIneq.boxLower, AffineIneq.boxUpper, zero_mul, zero_sub, one_mul,
          ite_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_neg]
        ring
      linarith
  refine ⟨y, by simp [y, splitL, splitR, hy0], fun idx => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · have hL : splitL {Fin.castAdd n₂ i} = {i} := by ext a; simp [splitL, Fin.castAdd_inj]
      have hR : splitR {Fin.castAdd n₂ i} = ∅ := by ext b; simp [splitR, (castAdd_ne_natAdd _ _).symm]
      simp [y, hL, hR, hy1 i, pairVec]
    · have hL : splitL {Fin.natAdd n₁ j} = ∅ := by ext a; simp [splitL, castAdd_ne_natAdd]
      have hR : splitR {Fin.natAdd n₁ j} = {j} := by ext b; simp [splitR, Fin.natAdd_inj]
      simp [y, hL, hR, hy0, pairVec]
  · intro g hg I J hdisj hcard
    have hcardL : (splitL I).card + (splitL J).card ≤ t := by
      have := hcard_L I; have := hcard_L J; omega
    have hdisjL := hdisj_L hdisj
    have hprod_nn : 0 ≤ (∏ j ∈ splitR I, z₂ j) * (∏ j ∈ splitR J, (1 - z₂ j)) :=
      mul_nonneg (Finset.prod_nonneg fun j _ => (hz₂nn j).1) (Finset.prod_nonneg fun j _ => (hz₂nn j).2)
    have hten := saExpr_tensorL y₁ hz₂.2 I J
    simp only [Relaxation01.allIneqs, Relaxation01.prod, List.mem_append, List.mem_map] at hg
    rcases hg with hbox | (⟨g₁, hg₁, rfl⟩ | ⟨g₂, hg₂, rfl⟩)
    · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hbox
      obtain ⟨idx, rfl | rfl⟩ := hbox
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · have heq : AffineIneq.boxLower (Fin.castAdd n₂ i) =
              AffineIneq.liftLeft (n₂ := n₂) (AffineIneq.boxLower i) := by
            refine affineIneq_ext rfl fun k => ?_
            refine Fin.addCases (fun a => ?_) (fun b => ?_) k
            · simp [AffineIneq.liftLeft, AffineIneq.boxLower, Fin.castAdd_inj]
            · simp [AffineIneq.liftLeft, AffineIneq.boxLower, (castAdd_ne_natAdd i b).symm]
          rw [heq, hten.1]
          exact mul_nonneg hprod_nn (hi _ (boxLower_mem_allIneqs P₁ i) _ _ hdisjL hcardL)
        · have heq : AffineIneq.boxLower (Fin.natAdd n₁ j) =
              AffineIneq.liftRight (n₁ := n₁) (AffineIneq.boxLower j) := by
            refine affineIneq_ext rfl fun k => ?_
            refine Fin.addCases (fun a => ?_) (fun b => ?_) k
            · simp [AffineIneq.liftRight, AffineIneq.boxLower, castAdd_ne_natAdd a j]
            · simp [AffineIneq.liftRight, AffineIneq.boxLower, Fin.natAdd_inj]
          rw [heq, hten.2]
          have hge : 0 ≤ (AffineIneq.boxLower j).eval z₂ := by simp [AffineIneq.eval, AffineIneq.boxLower, (hz₂nn j).1]
          have h1 := hy1_const_nn (splitL I) (splitL J) hdisjL hcardL
          have h2 : 0 ≤ (AffineIneq.boxLower j).eval z₂ * (∏ j ∈ splitR I, z₂ j) * (∏ j ∈ splitR J, (1 - z₂ j)) := by
            rw [mul_assoc]; exact mul_nonneg hge hprod_nn
          exact mul_nonneg h2 h1
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · have heq : AffineIneq.boxUpper (Fin.castAdd n₂ i) =
              AffineIneq.liftLeft (n₂ := n₂) (AffineIneq.boxUpper i) := by
            refine affineIneq_ext rfl fun k => ?_
            refine Fin.addCases (fun a => ?_) (fun b => ?_) k
            · simp [AffineIneq.liftLeft, AffineIneq.boxUpper, Fin.castAdd_inj]
            · simp [AffineIneq.liftLeft, AffineIneq.boxUpper, (castAdd_ne_natAdd i b).symm]
          rw [heq, hten.1]
          exact mul_nonneg hprod_nn (hi _ (boxUpper_mem_allIneqs P₁ i) _ _ hdisjL hcardL)
        · have heq : AffineIneq.boxUpper (Fin.natAdd n₁ j) =
              AffineIneq.liftRight (n₁ := n₁) (AffineIneq.boxUpper j) := by
            refine affineIneq_ext rfl fun k => ?_
            refine Fin.addCases (fun a => ?_) (fun b => ?_) k
            · simp [AffineIneq.liftRight, AffineIneq.boxUpper, castAdd_ne_natAdd a j]
            · simp [AffineIneq.liftRight, AffineIneq.boxUpper, Fin.natAdd_inj]
          rw [heq, hten.2]
          have hge : 0 ≤ (AffineIneq.boxUpper j).eval z₂ := by
            simp only [AffineIneq.eval, AffineIneq.boxUpper, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            exact (hz₂nn j).2
          have h1 := hy1_const_nn (splitL I) (splitL J) hdisjL hcardL
          have h2 : 0 ≤ (AffineIneq.boxUpper j).eval z₂ * (∏ j ∈ splitR I, z₂ j) * (∏ j ∈ splitR J, (1 - z₂ j)) := by
            rw [mul_assoc]; exact mul_nonneg hge hprod_nn
          exact mul_nonneg h2 h1
    · rw [hten.1]
      exact mul_nonneg hprod_nn (hi _ (List.mem_append_right _ hg₁) _ _ hdisjL hcardL)
    · rw [hten.2]
      have hge := hz₂.1.2.1 g₂ hg₂
      have h1 := hy1_const_nn (splitL I) (splitL J) hdisjL hcardL
      have h2 : 0 ≤ g₂.eval z₂ * (∏ j ∈ splitR I, z₂ j) * (∏ j ∈ splitR J, (1 - z₂ j)) := by
        rw [mul_assoc]; exact mul_nonneg hge hprod_nn
      exact mul_nonneg h2 h1
  · intro h hh I J hdisj hcard
    have hcardL : (splitL I).card + (splitL J).card ≤ t := by
      have := hcard_L I; have := hcard_L J; omega
    have hten := saExpr_tensorL y₁ hz₂.2 I J
    simp only [Relaxation01.prod, List.mem_append, List.mem_map] at hh
    rcases hh with ⟨h₁, hh₁, rfl⟩ | ⟨h₂, hh₂, rfl⟩
    · rw [hten.1, he h₁ hh₁ _ _ (hdisj_L hdisj) hcardL, mul_zero]
    · rw [hten.2, hz₂.1.2.2 h₂ hh₂]; ring

private lemma lasSet_liftL {n₁ n₂ : ℕ} {P₁ : Relaxation01 n₁} {P₂ : Relaxation01 n₂}
    {z₂ : Fin n₂ → ℝ} (hz₂ : z₂ ∈ P₂.intPoints) {r : ℕ}
    {x₁ : Fin n₁ → ℝ} (hx₁ : x₁ ∈ lasSet P₁ r) :
    pairVec x₁ z₂ ∈ lasSet (P₁.prod P₂) r := by
  classical
  obtain ⟨y₁, hy0, hy1, hM₁, hi, he⟩ := hx₁
  let y : Finset (Fin (n₁ + n₂)) → ℝ := fun S => y₁ (splitL S) * ∏ j ∈ splitR S, z₂ j
  have hcard_L : ∀ S : Finset (Fin (n₁ + n₂)), (splitL S).card ≤ S.card := by
    intro S
    have hsub : (splitL S).map (Fin.castAddEmb n₂) ⊆ S := by
      intro idx hidx
      simp only [Finset.mem_map, Fin.castAddEmb_apply, splitL, Finset.mem_filter, Finset.mem_univ,
        true_and] at hidx
      obtain ⟨i, hi, rfl⟩ := hidx; exact hi
    simpa using Finset.card_le_card hsub
  -- Congruence matrix C_k : SubsetsLe (n₁ + n₂) k → SubsetsLe n₁ k → ℝ
  let C : ∀ k : ℕ, Matrix (SubsetsLe (n₁ + n₂) k) (SubsetsLe n₁ k) ℝ := fun k I A =>
    if A.val = splitL I.val then ∏ j ∈ splitR I.val, z₂ j else 0
  have hcong : ∀ (k : ℕ) (M : Matrix (SubsetsLe n₁ k) (SubsetsLe n₁ k) ℝ)
      (I J : SubsetsLe (n₁ + n₂) k),
      (C k * M * (C k)ᵀ) I J =
        (∏ j ∈ splitR (I.val ∪ J.val), z₂ j) *
          M ⟨splitL I.val, (hcard_L I.val).trans I.property⟩
            ⟨splitL J.val, (hcard_L J.val).trans J.property⟩ := by
    intro k M I J
    let IL : SubsetsLe n₁ k := ⟨splitL I.val, (hcard_L I.val).trans I.property⟩
    let JL : SubsetsLe n₁ k := ⟨splitL J.val, (hcard_L J.val).trans J.property⟩
    have hCM : ∀ B : SubsetsLe n₁ k, (C k * M) I B = (∏ j ∈ splitR I.val, z₂ j) * M IL B := by
      intro B
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single IL]
      · simp [C, IL]
      · intro A _ hA; simp [C, show A.val ≠ splitL I.val from fun h => hA (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ IL) h
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single JL]
    · rw [Matrix.transpose_apply]
      simp only [hCM, C, JL, ite_true, splitR_union, ← prod_binary_union hz₂.2]
      ring
    · intro B _ hB
      rw [Matrix.transpose_apply]
      simp [C, show B.val ≠ splitL J.val from fun h => hB (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ JL) h
  have hM_eq : momentMatrix (n₁ + n₂) r y = C (r + 1) * momentMatrix n₁ r y₁ * (C (r + 1))ᵀ := by
    ext I J; rw [hcong]; simp [momentMatrix, y, splitL_union, mul_comm]
  have hlocL_eq : ∀ g : AffineIneq n₁,
      localizingMatrix r (AffineIneq.liftLeft (n₂ := n₂) g) y =
        C r * localizingMatrix r g y₁ * (C r)ᵀ := by
    intro g; ext I J; rw [hcong]
    simp only [localizingMatrix, AffineIneq.liftLeft, y, Fin.sum_univ_add, Fin.addCases_left,
      Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero]
    have hsL : ∀ s : Fin n₁, splitL (I.val ∪ J.val ∪ {Fin.castAdd n₂ s}) = splitL I.val ∪ splitL J.val ∪ {s} := by
      intro s; ext i; simp [splitL, Fin.castAdd_inj]
    have hsR : ∀ s : Fin n₁, splitR (I.val ∪ J.val ∪ {Fin.castAdd n₂ s}) = splitR (I.val ∪ J.val) := by
      intro s; ext j; simp [splitR, (castAdd_ne_natAdd _ _).symm]
    simp_rw [hsL, hsR, splitL_union]
    rw [mul_sub, Finset.mul_sum]; congr 1; ring
    refine Finset.sum_congr rfl fun s _ => by ring
  have hlocR_eq : ∀ g : AffineIneq n₂,
      localizingMatrix r (AffineIneq.liftRight (n₁ := n₁) g) y =
        g.eval z₂ • (momentMatrix (n₁ + n₂) r y).submatrix
          (fun I : SubsetsLe (n₁ + n₂) r => ⟨I.val, Nat.le_succ_of_le I.property⟩)
          (fun I : SubsetsLe (n₁ + n₂) r => ⟨I.val, Nat.le_succ_of_le I.property⟩) := by
    intro g; ext I J
    simp only [localizingMatrix, AffineIneq.liftRight, AffineIneq.eval, Matrix.smul_apply,
      Matrix.submatrix_apply, smul_eq_mul, momentMatrix, y, Fin.sum_univ_add, Fin.addCases_left,
      Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add]
    have hsL : ∀ s : Fin n₂, splitL (I.val ∪ J.val ∪ {Fin.natAdd n₁ s}) = splitL (I.val ∪ J.val) := by
      intro s; ext i; simp [splitL, castAdd_ne_natAdd]
    have hsR : ∀ s : Fin n₂, splitR (I.val ∪ J.val ∪ {Fin.natAdd n₁ s}) = splitR (I.val ∪ J.val) ∪ {s} := by
      intro s; ext j; simp [splitR, Fin.natAdd_inj]
    simp_rw [hsL, hsR]
    have hprod_s : ∀ s : Fin n₂, ∏ j ∈ splitR (I.val ∪ J.val) ∪ {s}, z₂ j =
        (∏ j ∈ splitR (I.val ∪ J.val), z₂ j) * z₂ s := fun s => by
      rw [← prod_binary_union hz₂.2, Finset.prod_singleton]
    simp_rw [hprod_s]
    have hsum : ∑ s : Fin n₂, g.a s * (y₁ (splitL (I.val ∪ J.val)) * ((∏ j ∈ splitR (I.val ∪ J.val), z₂ j) * z₂ s)) =
        (∑ s : Fin n₂, g.a s * z₂ s) * (y₁ (splitL (I.val ∪ J.val)) * ∏ j ∈ splitR (I.val ∪ J.val), z₂ j) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsum]; ring
  have hM_psd : (momentMatrix (n₁ + n₂) r y).PosSemidef := by
    rw [hM_eq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM₁.mul_mul_conjTranspose_same (C (r + 1))
  refine ⟨y, by simp [y, splitL, splitR, hy0], fun idx => ?_, hM_psd, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · have hL : splitL {Fin.castAdd n₂ i} = {i} := by ext a; simp [splitL, Fin.castAdd_inj]
      have hR : splitR {Fin.castAdd n₂ i} = ∅ := by ext b; simp [splitR, (castAdd_ne_natAdd _ _).symm]
      simp [y, hL, hR, hy1 i, pairVec]
    · have hL : splitL {Fin.natAdd n₁ j} = ∅ := by ext a; simp [splitL, castAdd_ne_natAdd]
      have hR : splitR {Fin.natAdd n₁ j} = {j} := by ext b; simp [splitR, Fin.natAdd_inj]
      simp [y, hL, hR, hy0, pairVec]
  · intro g hg
    simp only [Relaxation01.allIneqs, Relaxation01.prod, List.mem_append, List.mem_map] at hg
    rcases hg with hbox | (⟨g₁, hg₁, rfl⟩ | ⟨g₂, hg₂, rfl⟩)
    · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hbox
      obtain ⟨idx, rfl | rfl⟩ := hbox
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · have heq : AffineIneq.boxLower (Fin.castAdd n₂ i) =
              AffineIneq.liftLeft (n₂ := n₂) (AffineIneq.boxLower i) := by
            refine affineIneq_ext rfl fun k => ?_
            refine Fin.addCases (fun a => ?_) (fun b => ?_) k
            · simp [AffineIneq.liftLeft, AffineIneq.boxLower, Fin.castAdd_inj]
            · simp [AffineIneq.liftLeft, AffineIneq.boxLower, (castAdd_ne_natAdd i b).symm]
          rw [heq, hlocL_eq]
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (hi _ (boxLower_mem_allIneqs P₁ i)).mul_mul_conjTranspose_same (C r)
        · have heq : AffineIneq.boxLower (Fin.natAdd n₁ j) =
              AffineIneq.liftRight (n₁ := n₁) (AffineIneq.boxLower j) := by
            refine affineIneq_ext rfl fun k => ?_
            refine Fin.addCases (fun a => ?_) (fun b => ?_) k
            · simp [AffineIneq.liftRight, AffineIneq.boxLower, castAdd_ne_natAdd a j]
            · simp [AffineIneq.liftRight, AffineIneq.boxLower, Fin.natAdd_inj]
          rw [heq, hlocR_eq]
          exact (hM_psd.submatrix _).smul (by simp [AffineIneq.eval, AffineIneq.boxLower, (hz₂.1.1 j).1])
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · have heq : AffineIneq.boxUpper (Fin.castAdd n₂ i) =
              AffineIneq.liftLeft (n₂ := n₂) (AffineIneq.boxUpper i) := by
            refine affineIneq_ext rfl fun k => ?_
            refine Fin.addCases (fun a => ?_) (fun b => ?_) k
            · simp [AffineIneq.liftLeft, AffineIneq.boxUpper, Fin.castAdd_inj]
            · simp [AffineIneq.liftLeft, AffineIneq.boxUpper, (castAdd_ne_natAdd i b).symm]
          rw [heq, hlocL_eq]
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (hi _ (boxUpper_mem_allIneqs P₁ i)).mul_mul_conjTranspose_same (C r)
        · have heq : AffineIneq.boxUpper (Fin.natAdd n₁ j) =
              AffineIneq.liftRight (n₁ := n₁) (AffineIneq.boxUpper j) := by
            refine affineIneq_ext rfl fun k => ?_
            refine Fin.addCases (fun a => ?_) (fun b => ?_) k
            · simp [AffineIneq.liftRight, AffineIneq.boxUpper, castAdd_ne_natAdd a j]
            · simp [AffineIneq.liftRight, AffineIneq.boxUpper, Fin.natAdd_inj]
          rw [heq, hlocR_eq]
          exact (hM_psd.submatrix _).smul (by
            simp only [AffineIneq.eval, AffineIneq.boxUpper, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            linarith [(hz₂.1.1 j).2])
    · rw [hlocL_eq]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hi _ (List.mem_append_right _ hg₁)).mul_mul_conjTranspose_same (C r)
    · rw [hlocR_eq]
      exact (hM_psd.submatrix _).smul (hz₂.1.2.1 g₂ hg₂)
  · intro h hh
    simp only [Relaxation01.prod, List.mem_append, List.mem_map] at hh
    rcases hh with ⟨h₁, hh₁, rfl⟩ | ⟨h₂, hh₂, rfl⟩
    · rw [hlocL_eq, he h₁ hh₁, Matrix.mul_zero, Matrix.zero_mul]
    · rw [hlocR_eq, hz₂.1.2.2 h₂ hh₂, zero_smul]

/-- Symmetry transport for `saSet` and `lasSet` via swapping factors `(P₁.prod P₂)` ↔ `(P₂.prod P₁)`. -/
private def swapFin (n₁ n₂ : ℕ) : Fin (n₁ + n₂) ≃ Fin (n₂ + n₁) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin n₁) (Fin n₂))).trans finSumFinEquiv

private lemma saSet_liftR {n₁ n₂ : ℕ} {P₁ : Relaxation01 n₁} {P₂ : Relaxation01 n₂}
    {z₁ : Fin n₁ → ℝ} (hz₁ : z₁ ∈ P₁.intPoints) {t : ℕ}
    {x₂ : Fin n₂ → ℝ} (hx₂ : x₂ ∈ saSet P₂ t) :
    pairVec z₁ x₂ ∈ saSet (P₁.prod P₂) t := by
  classical
  have hL := saSet_liftL (P₁ := P₂) (P₂ := P₁) hz₁ hx₂
  obtain ⟨y, hy0, hy1, hi, he⟩ := hL
  let e : Fin (n₁ + n₂) ≃ Fin (n₂ + n₁) := swapFin n₁ n₂
  let y' : Finset (Fin (n₁ + n₂)) → ℝ := fun S => y (S.map e.toEmbedding)
  have he_cast : ∀ i : Fin n₁, e (Fin.castAdd n₂ i) = Fin.natAdd n₂ i := fun i => by
    simp [e, swapFin]
  have he_nat : ∀ j : Fin n₂, e (Fin.natAdd n₁ j) = Fin.castAdd n₁ j := fun j => by
    simp [e, swapFin]
  have hsa_e : ∀ (g : AffineIneq (n₁ + n₂)) (I J : Finset (Fin (n₁ + n₂))),
      saExpr g y' I J =
        saExpr { d := g.d, a := fun idx => g.a (e.symm idx) } y
          (I.map e.toEmbedding) (J.map e.toEmbedding) := by
    intro g I J
    unfold saExpr
    rw [sum_powerset_map]
    refine Finset.sum_congr rfl fun K _ => ?_
    simp only [Finset.card_map, y']
    congr 1
    rw [Finset.map_union]
    have hsum : ∑ s : Fin (n₁ + n₂), g.a s * y ((I ∪ K ∪ {s}).map e.toEmbedding) =
        ∑ s' : Fin (n₂ + n₁), g.a (e.symm s') * y (I.map e.toEmbedding ∪ K.map e.toEmbedding ∪ {s'}) := by
      refine (Equiv.sum_comp e.symm (fun s => g.a s * y ((I ∪ K ∪ {s}).map e.toEmbedding))).symm.trans ?_
      refine Finset.sum_congr rfl fun s' _ => ?_
      congr 2; ext a; simp [Finset.mem_map, e.apply_symm_apply]
    rw [hsum]
  have hmap_ineq : ∀ g ∈ (P₁.prod P₂).allIneqs,
      (AffineIneq.mk g.d (fun idx => g.a (e.symm idx)) : AffineIneq (n₂ + n₁)) ∈ (P₂.prod P₁).allIneqs := by
    intro g hg
    simp only [Relaxation01.allIneqs, Relaxation01.prod, List.mem_append, List.mem_map] at hg
    rcases hg with hbox | (⟨g₁, hg₁, rfl⟩ | ⟨g₂, hg₂, rfl⟩)
    · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hbox
      obtain ⟨idx, rfl | rfl⟩ := hbox
      · have heq : (AffineIneq.mk (AffineIneq.boxLower idx).d (fun k => (AffineIneq.boxLower idx).a (e.symm k)) :
            AffineIneq (n₂ + n₁)) = AffineIneq.boxLower (e idx) :=
          affineIneq_ext rfl fun k => by simp [AffineIneq.boxLower, e.symm_apply_eq]
        rw [heq]; exact boxLower_mem_allIneqs _ _
      · have heq : (AffineIneq.mk (AffineIneq.boxUpper idx).d (fun k => (AffineIneq.boxUpper idx).a (e.symm k)) :
            AffineIneq (n₂ + n₁)) = AffineIneq.boxUpper (e idx) :=
          affineIneq_ext rfl fun k => by simp [AffineIneq.boxUpper, e.symm_apply_eq]
        rw [heq]; exact boxUpper_mem_allIneqs _ _
    · have heq : (AffineIneq.mk (AffineIneq.liftLeft (n₂ := n₂) g₁).d
            (fun k => (AffineIneq.liftLeft (n₂ := n₂) g₁).a (e.symm k)) : AffineIneq (n₂ + n₁)) =
          AffineIneq.liftRight (n₁ := n₂) g₁ := by
        refine affineIneq_ext rfl fun k => ?_
        refine Fin.addCases (fun j => ?_) (fun i => ?_) k
        · have : e.symm (Fin.castAdd n₁ j) = Fin.natAdd n₁ j := e.symm_apply_eq.mpr (he_nat j).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
        · have : e.symm (Fin.natAdd n₂ i) = Fin.castAdd n₂ i := e.symm_apply_eq.mpr (he_cast i).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
      rw [heq]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hg₁))
    · have heq : (AffineIneq.mk (AffineIneq.liftRight (n₁ := n₁) g₂).d
            (fun k => (AffineIneq.liftRight (n₁ := n₁) g₂).a (e.symm k)) : AffineIneq (n₂ + n₁)) =
          AffineIneq.liftLeft (n₂ := n₁) g₂ := by
        refine affineIneq_ext rfl fun k => ?_
        refine Fin.addCases (fun j => ?_) (fun i => ?_) k
        · have : e.symm (Fin.castAdd n₁ j) = Fin.natAdd n₁ j := e.symm_apply_eq.mpr (he_nat j).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
        · have : e.symm (Fin.natAdd n₂ i) = Fin.castAdd n₂ i := e.symm_apply_eq.mpr (he_cast i).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
      rw [heq]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hg₂))
  refine ⟨y', by simpa [y'] using hy0, fun idx => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp [y', he_cast i, hy1, pairVec]
    · simp [y', he_nat j, hy1, pairVec]
  · intro g hg I J hdisj hcard
    rw [hsa_e]
    exact hi _ (hmap_ineq g hg) _ _ (disjoint_map_emb hdisj) (by simpa using hcard)
  · intro h hh I J hdisj hcard
    rw [hsa_e]
    simp only [Relaxation01.prod, List.mem_append, List.mem_map] at hh
    rcases hh with ⟨h₁, hh₁, rfl⟩ | ⟨h₂, hh₂, rfl⟩
    · have heq : (AffineIneq.mk (AffineIneq.liftLeft (n₂ := n₂) h₁).d
            (fun k => (AffineIneq.liftLeft (n₂ := n₂) h₁).a (e.symm k)) : AffineIneq (n₂ + n₁)) =
          AffineIneq.liftRight (n₁ := n₂) h₁ := by
        refine affineIneq_ext rfl fun k => ?_
        refine Fin.addCases (fun j => ?_) (fun i => ?_) k
        · have : e.symm (Fin.castAdd n₁ j) = Fin.natAdd n₁ j := e.symm_apply_eq.mpr (he_nat j).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
        · have : e.symm (Fin.natAdd n₂ i) = Fin.castAdd n₂ i := e.symm_apply_eq.mpr (he_cast i).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
      rw [heq]
      exact he _ (List.mem_append_right _ (List.mem_map_of_mem hh₁)) _ _
        (disjoint_map_emb hdisj) (by simpa using hcard)
    · have heq : (AffineIneq.mk (AffineIneq.liftRight (n₁ := n₁) h₂).d
            (fun k => (AffineIneq.liftRight (n₁ := n₁) h₂).a (e.symm k)) : AffineIneq (n₂ + n₁)) =
          AffineIneq.liftLeft (n₂ := n₁) h₂ := by
        refine affineIneq_ext rfl fun k => ?_
        refine Fin.addCases (fun j => ?_) (fun i => ?_) k
        · have : e.symm (Fin.castAdd n₁ j) = Fin.natAdd n₁ j := e.symm_apply_eq.mpr (he_nat j).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
        · have : e.symm (Fin.natAdd n₂ i) = Fin.castAdd n₂ i := e.symm_apply_eq.mpr (he_cast i).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
      rw [heq]
      exact he _ (List.mem_append_left _ (List.mem_map_of_mem hh₂)) _ _
        (disjoint_map_emb hdisj) (by simpa using hcard)

private lemma lasSet_liftR {n₁ n₂ : ℕ} {P₁ : Relaxation01 n₁} {P₂ : Relaxation01 n₂}
    {z₁ : Fin n₁ → ℝ} (hz₁ : z₁ ∈ P₁.intPoints) {r : ℕ}
    {x₂ : Fin n₂ → ℝ} (hx₂ : x₂ ∈ lasSet P₂ r) :
    pairVec z₁ x₂ ∈ lasSet (P₁.prod P₂) r := by
  classical
  have hL := lasSet_liftL (P₁ := P₂) (P₂ := P₁) hz₁ hx₂
  obtain ⟨y, hy0, hy1, hM, hi, he⟩ := hL
  let e : Fin (n₁ + n₂) ≃ Fin (n₂ + n₁) := swapFin n₁ n₂
  let y' : Finset (Fin (n₁ + n₂)) → ℝ := fun S => y (S.map e.toEmbedding)
  let mapE : ∀ k, SubsetsLe (n₁ + n₂) k → SubsetsLe (n₂ + n₁) k := fun _ I =>
    ⟨I.val.map e.toEmbedding, by simp [I.property]⟩
  have he_cast : ∀ i : Fin n₁, e (Fin.castAdd n₂ i) = Fin.natAdd n₂ i := fun i => by simp [e, swapFin]
  have he_nat : ∀ j : Fin n₂, e (Fin.natAdd n₁ j) = Fin.castAdd n₁ j := fun j => by simp [e, swapFin]
  have hloc_e : ∀ g : AffineIneq (n₁ + n₂),
      localizingMatrix r g y' =
        (localizingMatrix r (AffineIneq.mk g.d (fun idx => g.a (e.symm idx))) y).submatrix (mapE r) (mapE r) := by
    intro g; ext I J
    simp only [localizingMatrix, Matrix.submatrix_apply, mapE, y']
    rw [Finset.map_union]
    congr 1
    refine (Equiv.sum_comp e.symm (fun s => g.a s * y ((I.val ∪ J.val ∪ {s}).map e.toEmbedding))).symm.trans ?_
    refine Finset.sum_congr rfl fun s' _ => ?_
    congr 2; ext a; simp [Finset.mem_map, e.apply_symm_apply]
  have hmap_ineq : ∀ g ∈ (P₁.prod P₂).allIneqs,
      (AffineIneq.mk g.d (fun idx => g.a (e.symm idx)) : AffineIneq (n₂ + n₁)) ∈ (P₂.prod P₁).allIneqs := by
    intro g hg
    simp only [Relaxation01.allIneqs, Relaxation01.prod, List.mem_append, List.mem_map] at hg
    rcases hg with hbox | (⟨g₁, hg₁, rfl⟩ | ⟨g₂, hg₂, rfl⟩)
    · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hbox
      obtain ⟨idx, rfl | rfl⟩ := hbox
      · have heq : (AffineIneq.mk (AffineIneq.boxLower idx).d (fun k => (AffineIneq.boxLower idx).a (e.symm k)) :
            AffineIneq (n₂ + n₁)) = AffineIneq.boxLower (e idx) :=
          affineIneq_ext rfl fun k => by simp [AffineIneq.boxLower, e.symm_apply_eq]
        rw [heq]; exact boxLower_mem_allIneqs _ _
      · have heq : (AffineIneq.mk (AffineIneq.boxUpper idx).d (fun k => (AffineIneq.boxUpper idx).a (e.symm k)) :
            AffineIneq (n₂ + n₁)) = AffineIneq.boxUpper (e idx) :=
          affineIneq_ext rfl fun k => by simp [AffineIneq.boxUpper, e.symm_apply_eq]
        rw [heq]; exact boxUpper_mem_allIneqs _ _
    · have heq : (AffineIneq.mk (AffineIneq.liftLeft (n₂ := n₂) g₁).d
            (fun k => (AffineIneq.liftLeft (n₂ := n₂) g₁).a (e.symm k)) : AffineIneq (n₂ + n₁)) =
          AffineIneq.liftRight (n₁ := n₂) g₁ := by
        refine affineIneq_ext rfl fun k => ?_
        refine Fin.addCases (fun j => ?_) (fun i => ?_) k
        · have : e.symm (Fin.castAdd n₁ j) = Fin.natAdd n₁ j := e.symm_apply_eq.mpr (he_nat j).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
        · have : e.symm (Fin.natAdd n₂ i) = Fin.castAdd n₂ i := e.symm_apply_eq.mpr (he_cast i).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
      rw [heq]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hg₁))
    · have heq : (AffineIneq.mk (AffineIneq.liftRight (n₁ := n₁) g₂).d
            (fun k => (AffineIneq.liftRight (n₁ := n₁) g₂).a (e.symm k)) : AffineIneq (n₂ + n₁)) =
          AffineIneq.liftLeft (n₂ := n₁) g₂ := by
        refine affineIneq_ext rfl fun k => ?_
        refine Fin.addCases (fun j => ?_) (fun i => ?_) k
        · have : e.symm (Fin.castAdd n₁ j) = Fin.natAdd n₁ j := e.symm_apply_eq.mpr (he_nat j).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
        · have : e.symm (Fin.natAdd n₂ i) = Fin.castAdd n₂ i := e.symm_apply_eq.mpr (he_cast i).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
      rw [heq]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hg₂))
  refine ⟨y', by simpa [y'] using hy0, fun idx => ?_, ?_,
    fun g hg => by rw [hloc_e]; exact (hi _ (hmap_ineq g hg)).submatrix _, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp [y', he_cast i, hy1, pairVec]
    · simp [y', he_nat j, hy1, pairVec]
  · have : momentMatrix (n₁ + n₂) r y' = (momentMatrix (n₂ + n₁) r y).submatrix (mapE (r + 1)) (mapE (r + 1)) := by
      ext I J; simp [momentMatrix, mapE, y', Finset.map_union]
    rw [this]; exact hM.submatrix _
  · intro h hh
    rw [hloc_e]
    simp only [Relaxation01.prod, List.mem_append, List.mem_map] at hh
    rcases hh with ⟨h₁, hh₁, rfl⟩ | ⟨h₂, hh₂, rfl⟩
    · have heq : (AffineIneq.mk (AffineIneq.liftLeft (n₂ := n₂) h₁).d
            (fun k => (AffineIneq.liftLeft (n₂ := n₂) h₁).a (e.symm k)) : AffineIneq (n₂ + n₁)) =
          AffineIneq.liftRight (n₁ := n₂) h₁ := by
        refine affineIneq_ext rfl fun k => ?_
        refine Fin.addCases (fun j => ?_) (fun i => ?_) k
        · have : e.symm (Fin.castAdd n₁ j) = Fin.natAdd n₁ j := e.symm_apply_eq.mpr (he_nat j).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
        · have : e.symm (Fin.natAdd n₂ i) = Fin.castAdd n₂ i := e.symm_apply_eq.mpr (he_cast i).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
      rw [heq, he _ (List.mem_append_right _ (List.mem_map_of_mem hh₁))]; rfl
    · have heq : (AffineIneq.mk (AffineIneq.liftRight (n₁ := n₁) h₂).d
            (fun k => (AffineIneq.liftRight (n₁ := n₁) h₂).a (e.symm k)) : AffineIneq (n₂ + n₁)) =
          AffineIneq.liftLeft (n₂ := n₁) h₂ := by
        refine affineIneq_ext rfl fun k => ?_
        refine Fin.addCases (fun j => ?_) (fun i => ?_) k
        · have : e.symm (Fin.castAdd n₁ j) = Fin.natAdd n₁ j := e.symm_apply_eq.mpr (he_nat j).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
        · have : e.symm (Fin.natAdd n₂ i) = Fin.castAdd n₂ i := e.symm_apply_eq.mpr (he_cast i).symm
          simp [AffineIneq.liftLeft, AffineIneq.liftRight, this]
      rw [heq, he _ (List.mem_append_left _ (List.mem_map_of_mem hh₂))]; rfl

/-! ### Generic product-rank assembler and Claim `C21` (`lem_product_rank`) -/

/-- Clean helper for `hierarchyRank H (setProd T₁ T₂) = max (hierarchyRank H₁ T₁) (hierarchyRank H₂ T₂)`. -/
private lemma hierarchyRank_prod_eq' {n₁ n₂ : ℕ}
    {H₁ : ℕ → Set (Fin n₁ → ℝ)} {H₂ : ℕ → Set (Fin n₂ → ℝ)} {H : ℕ → Set (Fin (n₁ + n₂) → ℝ)}
    {T₁ : Set (Fin n₁ → ℝ)} {T₂ : Set (Fin n₂ → ℝ)}
    {z₁ : Fin n₁ → ℝ} {z₂ : Fin n₂ → ℝ}
    (hanti₁ : ∀ {s t}, s ≤ t → H₁ t ⊆ H₁ s) (hanti₂ : ∀ {s t}, s ≤ t → H₂ t ⊆ H₂ s)
    (hsub₁ : ∀ t, T₁ ⊆ H₁ t) (hsub₂ : ∀ t, T₂ ⊆ H₂ t) (hsub : ∀ t, setProd T₁ T₂ ⊆ H t)
    (hproj : ∀ t, H t ⊆ setProd (H₁ t) (H₂ t))
    (hliftL : ∀ t, ∀ x₁ ∈ H₁ t, pairVec x₁ z₂ ∈ H t)
    (hliftR : ∀ t, ∀ x₂ ∈ H₂ t, pairVec z₁ x₂ ∈ H t) :
    hierarchyRank H (setProd T₁ T₂) = max (hierarchyRank H₁ T₁) (hierarchyRank H₂ T₂) := by
  apply le_antisymm
  · -- Upper bound: hierarchyRank H ≤ max r₁ r₂
    cases h1 : hierarchyRank H₁ T₁ with
    | top => simp
    | coe t₁ =>
      cases h2 : hierarchyRank H₂ T₂ with
      | top => simp
      | coe t₂ =>
        -- Extract witness t₁' ≤ t₁ with H₁ t₁' = T₁ (hence H₁ (max t₁ t₂) = T₁)
        have hreach : ∀ {m : ℕ} {G : ℕ → Set (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {k : ℕ},
            (∀ {s t}, s ≤ t → G t ⊆ G s) → (∀ t, U ⊆ G t) → hierarchyRank G U = (k : ℕ∞) → G k = U := by
          intro m G U k hanti hU hr
          have hex : ∃ t : ℕ, G t = U ∧ t ≤ k := by
            by_contra hall
            push Not at hall
            have hge : ((k + 1 : ℕ) : ℕ∞) ≤ hierarchyRank G U := by
              unfold hierarchyRank
              refine le_iInf₂ fun t ht => ?_
              have hgt : k < t := hall t ht
              exact_mod_cast (show k + 1 ≤ t by omega)
            rw [hr] at hge
            have : k + 1 ≤ k := by exact_mod_cast hge
            omega
          obtain ⟨t, htU, htk⟩ := hex
          exact Set.Subset.antisymm ((hanti htk).trans htU.le) (hU k)
        have hG1 : H₁ (max t₁ t₂) = T₁ :=
          Set.Subset.antisymm ((hanti₁ (le_max_left t₁ t₂)).trans (hreach hanti₁ hsub₁ h1).le) (hsub₁ _)
        have hG2 : H₂ (max t₁ t₂) = T₂ :=
          Set.Subset.antisymm ((hanti₂ (le_max_right t₁ t₂)).trans (hreach hanti₂ hsub₂ h2).le) (hsub₂ _)
        have hG : H (max t₁ t₂) = setProd T₁ T₂ :=
          Set.Subset.antisymm ((hproj (max t₁ t₂)).trans (by rw [hG1, hG2])) (hsub _)
        have hle : hierarchyRank H (setProd T₁ T₂) ≤ ((max t₁ t₂ : ℕ) : ℕ∞) :=
          hierarchyRank_le_of_eq hG
        have hmax : ((max t₁ t₂ : ℕ) : ℕ∞) = max (t₁ : ℕ∞) (t₂ : ℕ∞) := by
          rcases le_total t₁ t₂ with h | h
          · rw [max_eq_right h, max_eq_right (Nat.cast_le.mpr h)]
          · rw [max_eq_left h, max_eq_left (Nat.cast_le.mpr h)]
        rwa [hmax] at hle
  · -- Lower bound: max r₁ r₂ ≤ hierarchyRank H
    rw [max_le_iff]
    constructor
    · unfold hierarchyRank
      refine le_iInf₂ fun t ht => ?_
      have h1 : H₁ t = T₁ := Set.Subset.antisymm (fun x₁ hx₁ => by
        have hmem : pairVec x₁ z₂ ∈ setProd T₁ T₂ := ht ▸ hliftL t x₁ hx₁
        simpa using hmem.1) (hsub₁ t)
      exact iInf₂_le t h1
    · unfold hierarchyRank
      refine le_iInf₂ fun t ht => ?_
      have h2 : H₂ t = T₂ := Set.Subset.antisymm (fun x₂ hx₂ => by
        have hmem : pairVec z₁ x₂ ∈ setProd T₁ T₂ := ht ▸ hliftR t x₂ hx₂
        simpa using hmem.2) (hsub₂ t)
      exact iInf₂_le t h2

/-- Complete proof of Claim `C21` (`lem_product_rank`). -/
theorem lem_product_rank {n₁ n₂ : ℕ} (P₁ : Relaxation01 n₁) (P₂ : Relaxation01 n₂)
    (h₁ : P₁.intHull.Nonempty) (h₂ : P₂.intHull.Nonempty) :
    cgRank (P₁.prod P₂) = max (cgRank P₁) (cgRank P₂) ∧
    splitRank (P₁.prod P₂) = max (splitRank P₁) (splitRank P₂) ∧
    bccRank (P₁.prod P₂) = max (bccRank P₁) (bccRank P₂) ∧
    lsRank (P₁.prod P₂) = max (lsRank P₁) (lsRank P₂) ∧
    lsPlusRank (P₁.prod P₂) = max (lsPlusRank P₁) (lsPlusRank P₂) ∧
    saRank (P₁.prod P₂) = max (saRank P₁) (saRank P₂) ∧
    lasRank (P₁.prod P₂) = max (lasRank P₁) (lasRank P₂) := by
  -- Extract binary integer points z₁ ∈ P₁.intPoints, z₂ ∈ P₂.intPoints
  have h1pts : P₁.intPoints.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : P₁.intHull = ∅ := by simp [Relaxation01.intHull, hemp]
    exact h₁.ne_empty this
  have h2pts : P₂.intPoints.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : P₂.intHull = ∅ := by simp [Relaxation01.intHull, hemp]
    exact h₂.ne_empty this
  obtain ⟨z₁, hz₁⟩ := h1pts
  obtain ⟨z₂, hz₂⟩ := h2pts
  -- Helper for iterated operators
  have hiter_rank : ∀ (H : ∀ {m : ℕ}, Set (Fin m → ℝ) → Set (Fin m → ℝ)),
      (∀ {m : ℕ} (A : Set (Fin m → ℝ)), H A ⊆ A) →
      (∀ {m : ℕ} {A B : Set (Fin m → ℝ)}, A ⊆ B → H A ⊆ H B) →
      (∀ {m : ℕ} (P : Relaxation01 m) (t : ℕ), P.intHull ⊆ iterClosure H t P.polytope) →
      (∀ (A : Set (Fin n₁ → ℝ)) (B : Set (Fin n₂ → ℝ)), H (setProd A B) ⊆ setProd (H A) (H B)) →
      (∀ (A : Set (Fin n₁ → ℝ)) (B : Set (Fin n₂ → ℝ)), z₂ ∈ B → ∀ x₁ ∈ H A, pairVec x₁ z₂ ∈ H (setProd A B)) →
      (∀ (A : Set (Fin n₁ → ℝ)) (B : Set (Fin n₂ → ℝ)), z₁ ∈ A → ∀ x₂ ∈ H B, pairVec z₁ x₂ ∈ H (setProd A B)) →
      hierarchyRank (fun t => iterClosure H t (P₁.prod P₂).polytope) (P₁.prod P₂).intHull =
        max (hierarchyRank (fun t => iterClosure H t P₁.polytope) P₁.intHull)
            (hierarchyRank (fun t => iterClosure H t P₂.polytope) P₂.intHull) := by
    intro H hsub hmono hint hproj hliftL hliftR
    rw [prod_intHull_eq]
    refine hierarchyRank_prod_eq' (z₁ := z₁) (z₂ := z₂)
      (iterClosure_antitone hsub _) (iterClosure_antitone hsub _)
      (hint P₁) (hint P₂) (by intro t; rw [← prod_intHull_eq]; exact hint (P₁.prod P₂) t)
      ?_ ?_ ?_
    · intro t
      induction t with
      | zero => rw [iterClosure, iterClosure, iterClosure, prod_polytope_eq]
      | succ t ih => exact (hmono ih).trans (hproj _ _)
    · intro t
      induction t with
      | zero => intro x₁ hx₁; rw [iterClosure] at hx₁ ⊢; rw [prod_polytope_eq]; exact ⟨by simpa using hx₁, by simpa using hz₂.1⟩
      | succ t ih =>
        intro x₁ hx₁
        have hAB_sub : setProd (iterClosure H t P₁.polytope) {z₂} ⊆ iterClosure H t (P₁.prod P₂).polytope := by
          intro w ⟨hw1, hw2⟩
          have hwz : projR w = z₂ := hw2
          rw [← pairVec_proj w, hwz]
          exact ih (projL w) hw1
        exact hmono hAB_sub (hliftL (iterClosure H t P₁.polytope) {z₂} rfl x₁ hx₁)
    · intro t
      induction t with
      | zero => intro x₂ hx₂; rw [iterClosure] at hx₂ ⊢; rw [prod_polytope_eq]; exact ⟨by simpa using hz₁.1, by simpa using hx₂⟩
      | succ t ih =>
        intro x₂ hx₂
        have hAB_sub : setProd {z₁} (iterClosure H t P₂.polytope) ⊆ iterClosure H t (P₁.prod P₂).polytope := by
          intro w ⟨hw1, hw2⟩
          have hwz : projL w = z₁ := hw1
          rw [← pairVec_proj w, hwz]
          exact ih (projR w) hw2
        exact hmono hAB_sub (hliftR {z₁} (iterClosure H t P₂.polytope) rfl x₂ hx₂)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hiter_rank (fun A => cgClosure A) (fun _ => Set.inter_subset_left) (fun h => cgClosure_mono h)
      intHull_subset_cgClosure cgClosure_setProd_sub
      (fun _ _ hz₂B _ hx₁ => cgClosure_liftL hz₂B hz₂.2 hx₁)
      (fun _ _ hz₁A _ hx₂ => cgClosure_liftR hz₁A hz₁.2 hx₂)
  · exact hiter_rank (fun A => splitClosure A) (fun _ => Set.inter_subset_left) (fun h => splitClosure_mono h)
      intHull_subset_splitClosure splitClosure_setProd_sub
      (fun _ _ hz₂B _ hx₁ => splitClosure_liftL hz₂B hz₂.2 hx₁)
      (fun _ _ hz₁A _ hx₂ => splitClosure_liftR hz₁A hz₁.2 hx₂)
  · exact hiter_rank (fun A => bccClosure A) (fun _ => Set.inter_subset_left) (fun h => bccClosure_mono h)
      intHull_subset_bccClosure bccClosure_setProd_sub
      (fun _ _ hz₂B _ hx₁ => bccClosure_liftL hz₂B hz₂.2 hx₁)
      (fun _ _ hz₁A _ hx₂ => bccClosure_liftR hz₁A hz₁.2 hx₂)
  · exact hiter_rank (fun A => lsClosure A) (fun _ _ h => h.1) (fun h => lsClosure_mono h)
      intHull_subset_lsClosure lsClosure_setProd_sub
      (fun _ _ hz₂B _ hx₁ => lsClosure_liftL hz₂B hz₂.2 hx₁)
      (fun _ _ hz₁A _ hx₂ => lsClosure_liftR hz₁A hz₁.2 hx₂)
  · exact hiter_rank (fun A => lsPlusClosure A) (fun _ _ h => h.1) (fun h => lsPlusClosure_mono h)
      intHull_subset_lsPlusClosure lsPlusClosure_setProd_sub
      (fun _ _ hz₂B _ hx₁ => lsPlusClosure_liftL hz₂B hz₂.2 hx₁)
      (fun _ _ hz₁A _ hx₂ => lsPlusClosure_liftR hz₁A hz₁.2 hx₂)
  · unfold saRank
    rw [prod_intHull_eq]
    exact hierarchyRank_prod_eq' (z₁ := z₁) (z₂ := z₂)
      (saSet_antitone P₁) (saSet_antitone P₂)
      (intHull_subset_saSet P₁) (intHull_subset_saSet P₂)
      (by intro t; rw [← prod_intHull_eq]; exact intHull_subset_saSet (P₁.prod P₂) t)
      (saSet_prod_sub P₁ P₂)
      (fun t x₁ hx₁ => saSet_liftL hz₂ hx₁)
      (fun t x₂ hx₂ => saSet_liftR hz₁ hx₂)
  · unfold lasRank
    rw [prod_intHull_eq]
    exact hierarchyRank_prod_eq' (z₁ := z₁) (z₂ := z₂)
      (lasSet_antitone P₁) (lasSet_antitone P₂)
      (intHull_subset_lasSet P₁) (intHull_subset_lasSet P₂)
      (by intro t; rw [← prod_intHull_eq]; exact intHull_subset_lasSet (P₁.prod P₂) t)
      (lasSet_prod_sub P₁ P₂)
      (fun t x₁ hx₁ => lasSet_liftL hz₂ hx₁)
      (fun t x₂ hx₂ => lasSet_liftR hz₁ hx₂)

end Hierarchies.Proofs.ProductRank
