-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Hierarchies.Defs.Operators

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Hierarchy Properties, Laurent Inclusions, Rank Monotonicity, and `W₀(c)` Protection

Proves Section 2.1 and Lemma 2.1(b) from Lean's three standard axioms alone:
- `thm_las_zero_proved`: `Las_0(P) = P` and `SA_0(P) = P`
- `thm_las_subset_lsplus_and_sa_proved`: `Las_t(P) ⊆ N_+^{(t)}(P) ∩ SA_t(P)`
- `thm_hierarchy_inclusions_proved`: elementary inclusions and `P_I ⊆ H_t(P)` for all 7 hierarchies
- `thm_rank_monotonicity_proved`: global rank monotonicity among all 7 hierarchies
- `thm_cone_lift_int_hull_proved`: `(Q(P))_I = {0}` whenever `P_I = ∅`
- `lem_kraw_compress_b_proved`: unified `W₀(c)` six-hierarchy protection on `P` and `Q(P)`
-/

open scoped BigOperators

namespace Hierarchies.Proofs

/-! ## Section 1: PSD Matrix Helpers (reusable across Track A and Track B) -/

lemma posSemidef_iff_sum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    M.PosSemidef ↔ M.IsSymm ∧ ∀ u : ι → ℝ, 0 ≤ ∑ i : ι, ∑ j : ι, u i * M i j * u j := by
  constructor
  · rintro ⟨hH, hquad⟩
    refine ⟨?_, fun u => ?_⟩
    · ext i j
      have := congrFun (congrFun hH i) j
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
    · have h := hquad (Finsupp.equivFunOnFinite.symm u)
      simpa [Finsupp.sum_fintype, star_trivial] using h
  · rintro ⟨hS, hquad⟩
    refine ⟨?_, fun u => ?_⟩
    · ext i j
      have := congrFun (congrFun hS i) j
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
    · simpa [Finsupp.sum_fintype, star_trivial] using hquad u

lemma linear_nonneg_eq_zero {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ 2 * t * a + b) : a = 0 := by
  by_contra ha
  have h1 := h (-(b + 1) / (2 * a))
  have h2 : 2 * (-(b + 1) / (2 * a)) * a + b = -1 := by
    field_simp
    ring
  linarith

lemma posSemidef_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {i : ι} (hi : M i i = 0) (j : ι) : M i j = 0 := by
  rw [posSemidef_iff_sum] at hM
  rcases hM with ⟨hsym, hquad⟩
  have hji : M j i = M i j := by
    have := congrFun (congrFun hsym i) j
    simpa [Matrix.transpose_apply] using this
  refine linear_nonneg_eq_zero (b := M j j) fun t => ?_
  have hq := hquad (fun k => (if k = i then t else 0) + (if k = j then 1 else 0))
  have hexp : (∑ a : ι, ∑ b : ι,
      ((if a = i then t else 0) + (if a = j then 1 else 0)) * M a b *
      ((if b = i then t else 0) + (if b = j then 1 else 0))) =
      t ^ 2 * M i i + 2 * t * M i j + M j j := by
    have hsplit : ∀ a b : ι,
        ((if a = i then t else 0) + (if a = j then 1 else 0)) * M a b *
        ((if b = i then t else 0) + (if b = j then 1 else 0)) =
        ((if a = i then t else 0) * M a b * (if b = i then t else 0) +
         (if a = i then t else 0) * M a b * (if b = j then 1 else 0)) +
        ((if a = j then 1 else 0) * M a b * (if b = i then t else 0) +
         (if a = j then 1 else 0) * M a b * (if b = j then 1 else 0)) := by
      intro a b; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp [hji]
    ring
  rw [hexp, hi] at hq
  linarith

lemma posSemidef_null_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {a b : ι} (hab : M a a - 2 * M a b + M b b = 0) (j : ι) :
    M a j = M b j := by
  rw [posSemidef_iff_sum] at hM
  rcases hM with ⟨hsym, hquad⟩
  have hsym' : ∀ x y : ι, M y x = M x y := fun x y => by
    have := congrFun (congrFun hsym x) y
    simpa [Matrix.transpose_apply] using this
  suffices h : M a j - M b j = 0 by linarith
  refine linear_nonneg_eq_zero (b := M j j) fun t => ?_
  have hq := hquad (fun k =>
    (if k = a then t else 0) + (if k = b then -t else 0) + (if k = j then 1 else 0))
  have hexp : (∑ x : ι, ∑ y : ι,
      ((if x = a then t else 0) + (if x = b then -t else 0) + (if x = j then 1 else 0)) * M x y *
      ((if y = a then t else 0) + (if y = b then -t else 0) + (if y = j then 1 else 0))) =
      t ^ 2 * (M a a - 2 * M a b + M b b) + 2 * t * (M a j - M b j) + M j j := by
    have hsplit : ∀ x y : ι,
        ((if x = a then t else 0) + (if x = b then -t else 0) + (if x = j then 1 else 0)) * M x y *
        ((if y = a then t else 0) + (if y = b then -t else 0) + (if y = j then 1 else 0)) =
        (((if x = a then t else 0) * M x y * (if y = a then t else 0) +
          (if x = a then t else 0) * M x y * (if y = b then -t else 0)) +
         ((if x = a then t else 0) * M x y * (if y = j then 1 else 0) +
          (if x = b then -t else 0) * M x y * (if y = a then t else 0))) +
        (((if x = b then -t else 0) * M x y * (if y = b then -t else 0) +
          (if x = b then -t else 0) * M x y * (if y = j then 1 else 0)) +
         ((if x = j then 1 else 0) * M x y * (if y = a then t else 0) +
          ((if x = j then 1 else 0) * M x y * (if y = b then -t else 0) +
           (if x = j then 1 else 0) * M x y * (if y = j then 1 else 0)))) := by
      intro x y; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp [hsym' a b, hsym' a j, hsym' b j]
    ring
  rw [hexp, hab] at hq
  linarith

lemma posSemidef_of_sum_rank_one {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (w : κ → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) (f : κ → ι → ℝ) :
    (Matrix.of fun i j : ι => ∑ k ∈ s, w k * f k i * f k j).PosSemidef := by
  rw [posSemidef_iff_sum]
  refine ⟨?_, fun u => ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  · have h : (∑ i : ι, ∑ j : ι, u i * (∑ k ∈ s, w k * f k i * f k j) * u j) =
        ∑ k ∈ s, w k * (∑ i : ι, u i * f k i) ^ 2 := by
      calc
        ∑ i : ι, ∑ j : ι, u i * (∑ k ∈ s, w k * f k i * f k j) * u j
          = ∑ i : ι, ∑ j : ι, ∑ k ∈ s, w k * (u i * f k i) * (u j * f k j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k ∈ s, ∑ i : ι, ∑ j : ι, w k * (u i * f k i) * (u j * f k j) := by
            trans ∑ i : ι, ∑ k ∈ s, ∑ j : ι, w k * (u i * f k i) * (u j * f k j)
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ k ∈ s, w k * (∑ i : ι, u i * f k i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
    simp only [Matrix.of_apply]
    rw [h]
    exact Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (sq_nonneg _)

lemma posSemidef_congruence {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {M : Matrix ι₂ ι₂ ℝ} (hM : M.PosSemidef) (B : Matrix ι₁ ι₂ ℝ) :
    (B * M * B.transpose).PosSemidef := by
  rw [posSemidef_iff_sum] at hM ⊢
  rcases hM with ⟨hsym, hquad⟩
  refine ⟨?_, fun u => ?_⟩
  · simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, hsym.eq]
  · let v : ι₂ → ℝ := fun a => ∑ i : ι₁, u i * B i a
    have h : (∑ i : ι₁, ∑ j : ι₁, u i * (B * M * B.transpose) i j * u j) =
        ∑ a : ι₂, ∑ b : ι₂, v a * M a b * v b := by
      calc
        ∑ i : ι₁, ∑ j : ι₁, u i * (B * M * B.transpose) i j * u j
          = ∑ i : ι₁, ∑ j : ι₁, ∑ a : ι₂, ∑ b : ι₂,
              (u i * B i a) * M a b * (u j * B j b) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
            rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a : ι₂, ∑ b : ι₂, ∑ i : ι₁, ∑ j : ι₁,
              (u i * B i a) * M a b * (u j * B j b) := by
            trans ∑ i : ι₁, ∑ a : ι₂, ∑ b : ι₂, ∑ j : ι₁,
                (u i * B i a) * M a b * (u j * B j b)
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : ι₂, ∑ b : ι₂, v a * M a b * v b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp only [v]
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
    rw [h]
    exact hquad v

lemma posSemidef_smul {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  rw [posSemidef_iff_sum] at hM ⊢
  refine ⟨?_, fun u => ?_⟩
  · ext i j
    have := congrFun (congrFun hM.1 i) j
    simpa [Matrix.transpose_apply, Matrix.smul_apply] using congrArg (c * ·) this
  · have h : (∑ i : ι, ∑ j : ι, u i * (c • M) i j * u j) =
        c * ∑ i : ι, ∑ j : ι, u i * M i j * u j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [Matrix.smul_apply]; ring
    rw [h]
    exact mul_nonneg hc (hM.2 u)

/-! ## Section 2: Basic `AffineIneq` and `Relaxation01` utilities -/

lemma eval_boxLower {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    (AffineIneq.boxLower i).eval x = x i := by
  simp [AffineIneq.eval, AffineIneq.boxLower]

lemma eval_boxUpper {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    (AffineIneq.boxUpper i).eval x = 1 - x i := by
  simp [AffineIneq.eval, AffineIneq.boxUpper]

lemma mem_boxIneqs_iff {n : ℕ} (g : AffineIneq n) :
    g ∈ AffineIneq.boxIneqs n ↔ ∃ i : Fin n, g = AffineIneq.boxLower i ∨ g = AffineIneq.boxUpper i := by
  simp [AffineIneq.boxIneqs]

lemma boxLower_mem_allIneqs {n : ℕ} (P : Relaxation01 n) (i : Fin n) :
    AffineIneq.boxLower i ∈ P.allIneqs := by
  rw [Relaxation01.allIneqs, List.mem_append, mem_boxIneqs_iff]
  exact Or.inl ⟨i, Or.inl rfl⟩

lemma boxUpper_mem_allIneqs {n : ℕ} (P : Relaxation01 n) (i : Fin n) :
    AffineIneq.boxUpper i ∈ P.allIneqs := by
  rw [Relaxation01.allIneqs, List.mem_append, mem_boxIneqs_iff]
  exact Or.inl ⟨i, Or.inr rfl⟩

lemma mem_polytope_iff_allIneqs {n : ℕ} (P : Relaxation01 n) (x : Fin n → ℝ) :
    x ∈ P.polytope ↔ (∀ g ∈ P.allIneqs, 0 ≤ g.eval x) ∧ (∀ h ∈ P.eqs, h.eval x = 0) := by
  constructor
  · rintro ⟨hbox, hineq, heq⟩
    refine ⟨fun g hg => ?_, heq⟩
    rw [Relaxation01.allIneqs, List.mem_append] at hg
    rcases hg with hg | hg
    · rw [mem_boxIneqs_iff] at hg
      rcases hg with ⟨i, rfl | rfl⟩
      · rw [eval_boxLower]; exact (hbox i).1
      · rw [eval_boxUpper]; linarith [(hbox i).2]
    · exact hineq g hg
  · rintro ⟨hall, heq⟩
    refine ⟨fun i => ?_, fun g hg => hall g (List.mem_append_right _ hg), heq⟩
    have h1 := hall _ (boxLower_mem_allIneqs P i)
    have h2 := hall _ (boxUpper_mem_allIneqs P i)
    rw [eval_boxLower] at h1
    rw [eval_boxUpper] at h2
    exact ⟨h1, by linarith⟩

lemma eval_convex_comb {n : ℕ} (g : AffineIneq n) (a b : ℝ) (hab : a + b = 1)
    (x y : Fin n → ℝ) :
    g.eval (a • x + b • y) = a * g.eval x + b * g.eval y := by
  simp only [AffineIneq.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, g.a i * (a * x i + b * y i) =
      a * (∑ i : Fin n, g.a i * x i) + b * (∑ i : Fin n, g.a i * y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  calc
    g.d - (a * ∑ i, g.a i * x i + b * ∑ i, g.a i * y i)
      = (a + b) * g.d - (a * ∑ i, g.a i * x i + b * ∑ i, g.a i * y i) := by rw [hab, one_mul]
    _ = a * (g.d - ∑ i, g.a i * x i) + b * (g.d - ∑ i, g.a i * y i) := by ring

lemma polytope_convex {n : ℕ} (P : Relaxation01 n) : Convex ℝ P.polytope := by
  intro x hx y hy a b ha hb hab
  rw [mem_polytope_iff_allIneqs] at hx hy ⊢
  refine ⟨fun g hg => ?_, fun h hh => ?_⟩
  · rw [eval_convex_comb g a b hab x y]
    exact add_nonneg (mul_nonneg ha (hx.1 g hg)) (mul_nonneg hb (hy.1 g hg))
  · rw [eval_convex_comb h a b hab x y, hx.2 h hh, hy.2 h hh]
    ring

lemma intHull_subset_polytope {n : ℕ} (P : Relaxation01 n) : P.intHull ⊆ P.polytope :=
  convexHull_min (fun _ hx => hx.1) (polytope_convex P)

lemma eval_coneDom {n : ℕ} (i : Fin n) (x : Fin (n + 1) → ℝ) :
    (AffineIneq.coneDom i).eval x = x 0 - x i.succ := by
  simp [AffineIneq.eval, AffineIneq.coneDom, Fin.sum_univ_succ]; ring

lemma eval_coneHomog {n : ℕ} (g : AffineIneq n) (x : Fin (n + 1) → ℝ) :
    (AffineIneq.coneHomog g).eval x = g.d * x 0 - ∑ i : Fin n, g.a i * x i.succ := by
  simp [AffineIneq.eval, AffineIneq.coneHomog, Fin.sum_univ_succ]; ring

lemma eval_coneHomog_cons_one {n : ℕ} (g : AffineIneq n) (x : Fin n → ℝ) :
    (AffineIneq.coneHomog g).eval (Fin.cons 1 x) = g.eval x := by
  rw [eval_coneHomog]; simp [AffineIneq.eval]

lemma zero_mem_coneLift_polytope {n : ℕ} (P : Relaxation01 n) :
    (0 : Fin (n + 1) → ℝ) ∈ P.coneLift.polytope := by
  refine ⟨fun _ => ⟨le_refl 0, zero_le_one⟩, fun g hg => ?_, fun h hh => ?_⟩
  · simp only [Relaxation01.coneLift, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨i, _, rfl⟩ | ⟨g', _, rfl⟩
    · simp [eval_coneDom]
    · simp [eval_coneHomog]
  · simp only [Relaxation01.coneLift, List.mem_map] at hh
    rcases hh with ⟨h', _, rfl⟩
    simp [eval_coneHomog]

lemma cons_one_mem_coneLift_polytope {n : ℕ} (P : Relaxation01 n) {x : Fin n → ℝ}
    (hx : x ∈ P.polytope) : Fin.cons 1 x ∈ P.coneLift.polytope := by
  refine ⟨fun k => ?_, fun g hg => ?_, fun h hh => ?_⟩
  · refine Fin.cases ?_ ?_ k
    · simp
    · intro i; simpa using hx.1 i
  · simp only [Relaxation01.coneLift, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨i, _, rfl⟩ | ⟨g', hg', rfl⟩
    · rw [eval_coneDom]; simp; exact (hx.1 i).2
    · rw [eval_coneHomog_cons_one]; exact hx.2.1 g' hg'
  · simp only [Relaxation01.coneLift, List.mem_map] at hh
    rcases hh with ⟨h', hh', rfl⟩
    rw [eval_coneHomog_cons_one]; exact hx.2.2 h' hh'

/-! ## Section 3: General `hierarchyRank` and `iterClosure` helpers -/

lemma iterClosure_mono {n : ℕ} {H : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    (hH : ∀ S T, S ⊆ T → H S ⊆ H T) :
    ∀ t {S T : Set (Fin n → ℝ)}, S ⊆ T → iterClosure H t S ⊆ iterClosure H t T
  | 0, _, _, hST => hST
  | t + 1, _, _, hST => hH _ _ (iterClosure_mono hH t hST)

lemma iterClosure_subset_of_subset {n : ℕ} {H₁ H₂ : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    (hH₁ : ∀ S T, S ⊆ T → H₁ S ⊆ H₁ T)
    (h12 : ∀ S, H₁ S ⊆ H₂ S) :
    ∀ t (P : Set (Fin n → ℝ)), iterClosure H₁ t P ⊆ iterClosure H₂ t P
  | 0, _ => Set.Subset.rfl
  | t + 1, P => (hH₁ _ _ (iterClosure_subset_of_subset hH₁ h12 t P)).trans (h12 _)

lemma iterClosure_antitone {n : ℕ} {H : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    (hsub : ∀ S, H S ⊆ S) (P : Set (Fin n → ℝ)) :
    ∀ {s t : ℕ}, s ≤ t → iterClosure H t P ⊆ iterClosure H s P := by
  intro s t hst
  induction hst with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => exact (hsub _).trans ih

lemma hierarchyRank_le_of_eq {n : ℕ} (H : ℕ → Set (Fin n → ℝ))
    (target : Set (Fin n → ℝ)) {t : ℕ} (ht : H t = target) :
    hierarchyRank H target ≤ (t : ℕ∞) :=
  iInf₂_le t ht

lemma le_hierarchyRank_of_forall_ne {n : ℕ} (H : ℕ → Set (Fin n → ℝ))
    (target : Set (Fin n → ℝ)) {k : ℕ} (hk : ∀ t < k, H t ≠ target) :
    (k : ℕ∞) ≤ hierarchyRank H target := by
  refine le_iInf₂ fun t ht => ?_
  by_contra hlt
  push_neg at hlt
  exact hk t (WithTop.coe_lt_coe.mp hlt) ht

lemma le_hierarchyRank_of_antitone_ne {n : ℕ} (H : ℕ → Set (Fin n → ℝ))
    (target : Set (Fin n → ℝ))
    (hanti : ∀ {s t : ℕ}, s ≤ t → H t ⊆ H s)
    (htarg : ∀ t, target ⊆ H t)
    {k : ℕ} (hk : H k ≠ target) :
    ((k + 1 : ℕ) : ℕ∞) ≤ hierarchyRank H target := by
  refine le_hierarchyRank_of_forall_ne H target fun t ht heq => hk ?_
  exact Set.Subset.antisymm ((hanti (Nat.lt_succ_iff.mp ht)).trans heq.subset) (htarg k)

lemma hierarchyRank_mono {n : ℕ} {H₁ H₂ : ℕ → Set (Fin n → ℝ)} {target : Set (Fin n → ℝ)}
    (hsub : ∀ t, H₁ t ⊆ H₂ t) (htarg : ∀ t, target ⊆ H₁ t) :
    hierarchyRank H₁ target ≤ hierarchyRank H₂ target := by
  refine le_iInf₂ fun t ht => ?_
  exact iInf₂_le t (Set.Subset.antisymm ((hsub t).trans ht.subset) (htarg t))

lemma exists_eq_of_hierarchyRank_le {n : ℕ} {H : ℕ → Set (Fin n → ℝ)} {target : Set (Fin n → ℝ)}
    {r : ℕ} (hr : hierarchyRank H target ≤ (r : ℕ∞)) :
    ∃ t ≤ r, H t = target := by
  by_contra h
  push_neg at h
  have hge : ((r + 1 : ℕ) : ℕ∞) ≤ hierarchyRank H target :=
    le_hierarchyRank_of_forall_ne H target fun t ht => h t (Nat.lt_succ_iff.mp ht)
  have hlt : (r : ℕ∞) < ((r + 1 : ℕ) : ℕ∞) := WithTop.coe_lt_coe.mpr (Nat.lt_succ_self r)
  exact not_lt_of_ge (hge.trans hr) hlt

/-! ## Section 4: `CG`, `SC`, `BCC`, `LS`, `LS_+` monotonicity and inclusions -/

lemma cgClosure_subset {n : ℕ} (P : Set (Fin n → ℝ)) : cgClosure P ⊆ P := fun _ h => h.1

lemma cgClosure_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q) :
    cgClosure P ⊆ cgClosure Q := by
  rintro x ⟨hxP, hxC⟩
  exact ⟨hPQ hxP, fun c b hb => hxC c b (fun y hy => hb y (hPQ hy))⟩

lemma splitClosure_subset {n : ℕ} (P : Set (Fin n → ℝ)) : splitClosure P ⊆ P := fun _ h => h.1

lemma splitClosure_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q) :
    splitClosure P ⊆ splitClosure Q := by
  rintro x ⟨hxP, hxS⟩
  refine ⟨hPQ hxP, ?_⟩
  simp only [Set.mem_iInter] at hxS ⊢
  intro π hπ π₀
  exact convexHull_mono (Set.inter_subset_inter_left _ hPQ) (hxS π hπ π₀)

lemma bccClosure_subset {n : ℕ} (P : Set (Fin n → ℝ)) : bccClosure P ⊆ P := fun _ h => h.1

lemma bccClosure_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q) :
    bccClosure P ⊆ bccClosure Q := by
  rintro x ⟨hxP, hxB⟩
  refine ⟨hPQ hxP, ?_⟩
  simp only [Set.mem_iInter] at hxB ⊢
  intro i
  exact convexHull_mono (Set.union_subset_union
    (Set.inter_subset_inter_left _ hPQ) (Set.inter_subset_inter_left _ hPQ)) (hxB i)

lemma isLSMatrix_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q)
    {x : Fin n → ℝ} {Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ}
    (hY : IsLSMatrix P x Y) : IsLSMatrix Q x Y := by
  rcases hY with ⟨hbox, hsym, h00, hdiag, h1, h0⟩
  exact ⟨hbox, hsym, h00, hdiag,
    fun i => let ⟨y, hyP, hy⟩ := h1 i; ⟨y, hPQ hyP, hy⟩,
    fun i => let ⟨z, hzP, hz⟩ := h0 i; ⟨z, hPQ hzP, hz⟩⟩

lemma lsClosure_subset {n : ℕ} (P : Set (Fin n → ℝ)) : lsClosure P ⊆ P := fun _ h => h.1

lemma lsClosure_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q) :
    lsClosure P ⊆ lsClosure Q := by
  rintro x ⟨hxP, Y, hY⟩
  exact ⟨hPQ hxP, Y, isLSMatrix_mono hPQ hY⟩

lemma lsPlusClosure_subset {n : ℕ} (P : Set (Fin n → ℝ)) : lsPlusClosure P ⊆ P := fun _ h => h.1

lemma lsPlusClosure_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q) :
    lsPlusClosure P ⊆ lsPlusClosure Q := by
  rintro x ⟨hxP, Y, hY, hpsd⟩
  exact ⟨hPQ hxP, Y, isLSMatrix_mono hPQ hY, hpsd⟩

lemma lsPlusClosure_subset_lsClosure {n : ℕ} (P : Set (Fin n → ℝ)) :
    lsPlusClosure P ⊆ lsClosure P := by
  rintro x ⟨hxP, Y, hY, _⟩
  exact ⟨hxP, Y, hY⟩

lemma splitClosure_subset_cgClosure {n : ℕ} (P : Set (Fin n → ℝ)) :
    splitClosure P ⊆ cgClosure P := by
  rintro x ⟨hxP, hxS⟩
  refine ⟨hxP, fun c b hb => ?_⟩
  by_cases hc : c = 0
  · subst hc
    have h0b : (0 : ℝ) ≤ b := by simpa using hb x hxP
    have h0r : (0 : ℝ) ≤ (⌊b⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0b
    simpa using h0r
  · simp only [Set.mem_iInter] at hxS
    have hxconv := hxS c hc ⌊b⌋
    have hsub : P ∩ splitDisj c ⌊b⌋ ⊆ {y : Fin n → ℝ | (∑ i, (c i : ℝ) * y i) ≤ (⌊b⌋ : ℝ)} := by
      rintro y ⟨hyP, hle | hge⟩
      · exact hle
      · exfalso
        have h1 : (∑ i, (c i : ℝ) * y i) ≤ b := hb y hyP
        have h2 : b < (⌊b⌋ : ℝ) + 1 := Int.lt_floor_add_one b
        linarith
    have hconv : Convex ℝ {y : Fin n → ℝ | (∑ i, (c i : ℝ) * y i) ≤ (⌊b⌋ : ℝ)} := by
      intro u hu v hv a₁ a₂ ha₁ ha₂ ha12
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
      have hsum : ∑ i : Fin n, (c i : ℝ) * (a₁ * u i + a₂ * v i) =
          a₁ * (∑ i, (c i : ℝ) * u i) + a₂ * (∑ i, (c i : ℝ) * v i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      calc
        a₁ * (∑ i, (c i : ℝ) * u i) + a₂ * (∑ i, (c i : ℝ) * v i)
          ≤ a₁ * (⌊b⌋ : ℝ) + a₂ * (⌊b⌋ : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha₁) (mul_le_mul_of_nonneg_left hv ha₂)
        _ = (a₁ + a₂) * (⌊b⌋ : ℝ) := by ring
        _ = (⌊b⌋ : ℝ) := by rw [ha12, one_mul]
    exact convexHull_min hsub hconv hxconv

lemma lsClosure_subset_bccClosure {n : ℕ} (P : Set (Fin n → ℝ)) :
    lsClosure P ⊆ bccClosure P := by
  rintro x ⟨hxP, Y, hbox, hsym, _, hdiag, h1, h0⟩
  refine ⟨hxP, ?_⟩
  simp only [Set.mem_iInter]
  intro i
  rcases h1 i with ⟨y, hyP, hy⟩
  rcases h0 i with ⟨z, hzP, hz⟩
  have hY0j : ∀ j : Fin n, Y (some j) none = x j := by
    intro j
    have := congrFun (congrFun hsym none) (some j)
    simpa [Matrix.transpose_apply, (hdiag j).1] using this
  by_cases hxi0 : x i = 0
  · have hxz : x = z := by
      funext j
      have hzj := hz j; have hyj := hy j
      rw [hxi0, zero_mul] at hyj
      rw [hY0j j, hyj, hxi0] at hzj
      linarith
    rw [hxz]
    exact subset_convexHull ℝ _ (Or.inl ⟨hzP, by rw [← hxz]; exact hxi0⟩)
  · by_cases hxi1 : x i = 1
    · have hxy : x = y := by
        funext j
        have hzj := hz j; have hyj := hy j
        rw [hxi1, one_mul] at hyj
        rw [hY0j j, hyj, hxi1, sub_self, zero_mul] at hzj
        linarith
      rw [hxy]
      exact subset_convexHull ℝ _ (Or.inr ⟨hyP, by rw [← hxy]; exact hxi1⟩)
    · have hyi1 : y i = 1 := by
        have := hy i; rw [(hdiag i).2] at this
        exact mul_left_cancel₀ hxi0 (by linarith)
      have hzi0 : z i = 0 := by
        have := hz i; rw [hY0j i, (hdiag i).2, sub_self] at this
        exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hxi1)) (by linarith)
      have hcomb : x = (1 - x i) • z + (x i) • y := by
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hzj := hz j; have hyj := hy j; rw [hY0j j, hyj] at hzj; linarith
      rw [hcomb]
      have hz_mem : z ∈ convexHull ℝ ((P ∩ {u | u i = 0}) ∪ (P ∩ {u | u i = 1})) :=
        subset_convexHull ℝ _ (Or.inl ⟨hzP, hzi0⟩)
      have hy_mem : y ∈ convexHull ℝ ((P ∩ {u | u i = 0}) ∪ (P ∩ {u | u i = 1})) :=
        subset_convexHull ℝ _ (Or.inr ⟨hyP, hyi1⟩)
      exact convex_convexHull ℝ _ hz_mem hy_mem (by linarith [(hbox i).2]) (hbox i).1 (by ring)

lemma splitClosure_convex {n : ℕ} {P : Set (Fin n → ℝ)} (hP : Convex ℝ P) :
    Convex ℝ (splitClosure P) :=
  hP.inter (convex_iInter fun _ => convex_iInter fun _ => convex_iInter fun _ => convex_convexHull ℝ _)

lemma intPoints_subset_splitClosure {n : ℕ} {P : Set (Fin n → ℝ)} :
    P ∩ binaryCube n ⊆ splitClosure P := by
  rintro z ⟨hzP, hzB⟩
  refine ⟨hzP, ?_⟩
  simp only [Set.mem_iInter]
  intro π _ π₀
  refine subset_convexHull ℝ _ ⟨hzP, ?_⟩
  have hint : ∃ m : ℤ, (∑ i : Fin n, (π i : ℝ) * z i) = (m : ℝ) := by
    refine ⟨∑ i : Fin n, π i * (if z i = 1 then 1 else 0), ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hzB i with h0 | h1
    · simp [h0]
    · simp [h1]
  rcases hint with ⟨m, hm⟩
  simp only [splitDisj, Set.mem_setOf_eq, hm]
  rcases le_or_gt m π₀ with hle | hgt
  · left; exact_mod_cast hle
  · right; have : π₀ + 1 ≤ m := hgt; exact_mod_cast this

lemma intHull_subset_iterClosure_split {n : ℕ} (P : Relaxation01 n) (t : ℕ) :
    P.intHull ⊆ iterClosure splitClosure t P.polytope := by
  induction t with
  | zero => exact intHull_subset_polytope P
  | succ t ih =>
    have hconv : Convex ℝ (iterClosure splitClosure t P.polytope) := by
      clear ih
      induction t with
      | zero => exact polytope_convex P
      | succ k ihk => exact splitClosure_convex ihk
    refine convexHull_min ?_ (splitClosure_convex hconv)
    intro z hz
    exact intPoints_subset_splitClosure ⟨ih (subset_convexHull ℝ _ hz), hz.2⟩

lemma intHull_subset_iterClosure_cg {n : ℕ} (P : Relaxation01 n) (t : ℕ) :
    P.intHull ⊆ iterClosure cgClosure t P.polytope :=
  (intHull_subset_iterClosure_split P t).trans
    (iterClosure_subset_of_subset (fun _ _ h => splitClosure_mono h)
      (fun S => splitClosure_subset_cgClosure S) t P.polytope)

/-! ## Section 5: `Las_0 = SA_0 = P`, `P_I ⊆ Las_t`, and Laurent Inclusions (`C01`–`C05`) -/

lemma saSet_antitone {n : ℕ} (P : Relaxation01 n) {s t : ℕ} (hst : s ≤ t) :
    saSet P t ⊆ saSet P s := by
  rintro x ⟨y, hy0, hy1, hineq, heq⟩
  exact ⟨y, hy0, hy1,
    fun g hg I J hdisj hcard => hineq g hg I J hdisj (hcard.trans hst),
    fun h hh I J hdisj hcard => heq h hh I J hdisj (hcard.trans hst)⟩

lemma posSemidef_submatrix_lift {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {M : Matrix ι₂ ι₂ ℝ} (hM : M.PosSemidef) (f : ι₁ → ι₂) :
    (M.submatrix f f).PosSemidef := by
  classical
  let B : Matrix ι₁ ι₂ ℝ := fun a b => if b = f a then 1 else 0
  have heq : M.submatrix f f = B * M * B.transpose := by
    ext a b
    change M (f a) (f b) =
      ∑ k : ι₂, (∑ l : ι₂, (if l = f a then (1 : ℝ) else 0) * M l k) *
        (if k = f b then (1 : ℝ) else 0)
    simp
  rw [heq]
  exact posSemidef_congruence hM B

lemma lasSet_antitone {n : ℕ} (P : Relaxation01 n) {s t : ℕ} (hst : s ≤ t) :
    lasSet P t ⊆ lasSet P s := by
  rintro x ⟨y, hy0, hy1, hM, hL, hE⟩
  let emb1 : SubsetsLe n (s + 1) → SubsetsLe n (t + 1) :=
    fun I => ⟨I.val, I.property.trans (Nat.add_le_add_right hst 1)⟩
  let emb0 : SubsetsLe n s → SubsetsLe n t :=
    fun I => ⟨I.val, I.property.trans hst⟩
  refine ⟨y, hy0, hy1, ?_, fun g hg => ?_, fun h hh => ?_⟩
  · exact posSemidef_submatrix_lift hM emb1
  · exact posSemidef_submatrix_lift (hL g hg) emb0
  · ext I J
    have := congrFun (congrFun (hE h hh) (emb0 I)) (emb0 J)
    simpa [localizingMatrix, emb0] using this

/-- Product-moment PSD matrix on `Option (Fin n)` / `SubsetsLe n 1` for `x ∈ [0, 1]^n`. -/
lemma momentMatrix_zero_posSemidef {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ unitCube n) :
    (momentMatrix n 0 (fun S => ∏ i ∈ S, x i)).PosSemidef := by
  classical
  rw [posSemidef_iff_sum]
  refine ⟨?_, fun u => ?_⟩
  · ext I J; simp [momentMatrix, Finset.union_comm]
  · let S0 : SubsetsLe n 1 := ⟨∅, by simp⟩
    let Si : Fin n → SubsetsLe n 1 := fun i => ⟨{i}, by simp⟩
    have huniv : ∀ I : SubsetsLe n 1, I = S0 ∨ ∃ i : Fin n, I = Si i := by
      intro ⟨s, hs⟩
      by_cases hs0 : s = ∅
      · left; exact Subtype.ext hs0
      · right
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs0
        refine ⟨i, Subtype.ext ?_⟩
        ext j
        simp only [Si, Finset.mem_singleton]
        constructor
        · intro hj; exact Finset.card_le_one.mp hs j hj i hi
        · rintro rfl; exact hi
    have hsum_split : ∀ (f : SubsetsLe n 1 → ℝ),
        (∑ I : SubsetsLe n 1, f I) = f S0 + ∑ i : Fin n, f (Si i) := by
      intro f
      have hdisj : Disjoint ({S0} : Finset (SubsetsLe n 1)) (Finset.univ.image Si) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_image]
        rintro ⟨i, _, hi⟩
        have := congrArg Subtype.val hi
        simp [Si, S0] at this
      have hcov : ({S0} : Finset (SubsetsLe n 1)) ∪ Finset.univ.image Si = Finset.univ := by
        ext I; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and, iff_true]
        rcases huniv I with rfl | ⟨i, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, rfl⟩
      rw [← hcov, Finset.sum_union hdisj, Finset.sum_singleton]
      congr 1
      rw [Finset.sum_image]
      intro i _ j _ hij
      have := congrArg Subtype.val hij
      simpa [Si] using this
    simp_rw [hsum_split]
    have hprod_pair : ∀ i j : Fin n,
        ∏ k ∈ ({i} ∪ {j} : Finset (Fin n)), x k =
          if i = j then x i else x i * x j := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · have hpair : ({i} ∪ {j} : Finset (Fin n)) = {i, j} := by ext k; simp
        rw [hpair, Finset.prod_pair hij, if_neg hij]
    let u0 : ℝ := u S0
    let ui : Fin n → ℝ := fun i => u (Si i)
    have hexp :
        u0 * momentMatrix n 0 (fun S => ∏ k ∈ S, x k) S0 S0 * u0 +
        (∑ j : Fin n, u0 * momentMatrix n 0 (fun S => ∏ k ∈ S, x k) S0 (Si j) * ui j) +
        ∑ i : Fin n, (ui i * momentMatrix n 0 (fun S => ∏ k ∈ S, x k) (Si i) S0 * u0 +
          ∑ j : Fin n, ui i * momentMatrix n 0 (fun S => ∏ k ∈ S, x k) (Si i) (Si j) * ui j) =
        (u0 + ∑ i : Fin n, ui i * x i) ^ 2 +
        ∑ i : Fin n, (ui i) ^ 2 * (x i * (1 - x i)) := by
      have hm00 : momentMatrix n 0 (fun S => ∏ k ∈ S, x k) S0 S0 = 1 := by
        simp [momentMatrix, S0]
      have hm0j : ∀ j, momentMatrix n 0 (fun S => ∏ k ∈ S, x k) S0 (Si j) = x j := fun j => by
        simp [momentMatrix, S0, Si]
      have hmi0 : ∀ i, momentMatrix n 0 (fun S => ∏ k ∈ S, x k) (Si i) S0 = x i := fun i => by
        simp [momentMatrix, S0, Si]
      have hmij : ∀ i j, momentMatrix n 0 (fun S => ∏ k ∈ S, x k) (Si i) (Si j) =
          if i = j then x i else x i * x j := fun i j => by
        simpa [momentMatrix, Si] using hprod_pair i j
      simp_rw [hm00, hm0j, hmi0, hmij]
      have hdiag : ∀ i : Fin n,
          (∑ j : Fin n, ui i * (if i = j then x i else x i * x j) * ui j) =
          (ui i) ^ 2 * (x i * (1 - x i)) +
          ∑ j : Fin n, (ui i * x i) * (ui j * x j) := by
        intro i
        have hdiff : ∀ j : Fin n,
            ui i * (if i = j then x i else x i * x j) * ui j =
            (if i = j then (ui i) ^ 2 * (x i * (1 - x i)) else 0) +
            (ui i * x i) * (ui j * x j) := by
          intro j
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]; ring
        simp_rw [hdiff, Finset.sum_add_distrib]
        simp
      simp_rw [hdiag, Finset.sum_add_distrib]
      have hsq : (u0 + ∑ i : Fin n, ui i * x i) ^ 2 =
          u0 * 1 * u0 +
          (∑ j : Fin n, u0 * x j * ui j) +
          (∑ i : Fin n, ui i * x i * u0) +
          ∑ i : Fin n, ∑ j : Fin n, (ui i * x i) * (ui j * x j) := by
        have h1 : (∑ i : Fin n, ui i * x i) ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n, (ui i * x i) * (ui j * x j) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        have h2 : 2 * u0 * ∑ i : Fin n, ui i * x i =
            (∑ j : Fin n, u0 * x j * ui j) + (∑ i : Fin n, ui i * x i * u0) := by
          rw [two_mul, add_mul, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
        rw [add_sq, h1, h2]
        ring
      linarith
    change u0 * momentMatrix n 0 (fun S => ∏ k ∈ S, x k) S0 S0 * u0 +
        (∑ j : Fin n, u0 * momentMatrix n 0 (fun S => ∏ k ∈ S, x k) S0 (Si j) * ui j) +
        ∑ i : Fin n, (ui i * momentMatrix n 0 (fun S => ∏ k ∈ S, x k) (Si i) S0 * u0 +
          ∑ j : Fin n, ui i * momentMatrix n 0 (fun S => ∏ k ∈ S, x k) (Si i) (Si j) * ui j) ≥ 0
    rw [hexp]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (hx i).1 (by linarith [(hx i).2])))

/-- C01: `Las_0(P) = P` and `SA_0(P) = P`. -/
theorem thm_las_zero_proved {n : ℕ} (P : Relaxation01 n) :
    lasSet P 0 = P.polytope ∧ saSet P 0 = P.polytope := by
  have hsa : saSet P 0 = P.polytope := by
    ext x
    rw [mem_polytope_iff_allIneqs]
    constructor
    · rintro ⟨y, hy0, hy1, hineq, heq⟩
      have heval : ∀ g : AffineIneq n, saExpr g y ∅ ∅ = g.eval x := by
        intro g
        simp [saExpr, AffineIneq.eval, hy0, hy1]
      exact ⟨fun g hg => by simpa [heval] using hineq g hg ∅ ∅ (by simp) (by simp),
        fun h hh => by simpa [heval] using heq h hh ∅ ∅ (by simp) (by simp)⟩
    · rintro ⟨hineq, heq⟩
      refine ⟨fun S => ∏ i ∈ S, x i, by simp, fun i => by simp,
        fun g hg I J _ hcard => ?_, fun h hh I J _ hcard => ?_⟩
      · have hI : I = ∅ := Finset.card_eq_zero.mp (by omega)
        have hJ : J = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hI; subst hJ
        simpa [saExpr, AffineIneq.eval] using hineq g hg
      · have hI : I = ∅ := Finset.card_eq_zero.mp (by omega)
        have hJ : J = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hI; subst hJ
        simpa [saExpr, AffineIneq.eval] using heq h hh
  have hlas : lasSet P 0 = P.polytope := by
    ext x
    constructor
    · rintro ⟨y, hy0, hy1, _, hL, hE⟩
      rw [mem_polytope_iff_allIneqs]
      let S0 : SubsetsLe n 0 := ⟨∅, le_refl 0⟩
      have hloc : ∀ g : AffineIneq n, localizingMatrix 0 g y S0 S0 = g.eval x := by
        intro g; simp [localizingMatrix, S0, AffineIneq.eval, hy0, hy1]
      refine ⟨fun g hg => ?_, fun h hh => ?_⟩
      · have hq := ((posSemidef_iff_sum _).mp (hL g hg)).2 (fun _ => 1)
        have hsub : ∀ I : SubsetsLe n 0, I = S0 := fun ⟨s, hs⟩ =>
          Subtype.ext (Finset.card_eq_zero.mp (Nat.le_zero.mp hs))
        have hsum : (∑ I : SubsetsLe n 0, ∑ J : SubsetsLe n 0,
            (1 : ℝ) * localizingMatrix 0 g y I J * 1) = localizingMatrix 0 g y S0 S0 := by
          rw [Finset.sum_eq_single S0 (fun I _ hI => (hI (hsub I)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
          rw [Finset.sum_eq_single S0 (fun J _ hJ => (hJ (hsub J)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
          ring
        rw [hsum, hloc] at hq
        exact hq
      · have := congrFun (congrFun (hE h hh) S0) S0
        simpa [hloc] using this
    · intro hx
      have hx' := (mem_polytope_iff_allIneqs P x).mp hx
      refine ⟨fun S => ∏ i ∈ S, x i, by simp, fun i => by simp,
        momentMatrix_zero_posSemidef hx.1, fun g hg => ?_, fun h hh => ?_⟩
      · rw [posSemidef_iff_sum]
        refine ⟨?_, fun u => ?_⟩
        · ext I J; simp [localizingMatrix, Finset.union_comm]
        · let S0 : SubsetsLe n 0 := ⟨∅, le_refl 0⟩
          have hsub : ∀ I : SubsetsLe n 0, I = S0 := fun ⟨s, hs⟩ =>
            Subtype.ext (Finset.card_eq_zero.mp (Nat.le_zero.mp hs))
          rw [Finset.sum_eq_single S0 (fun I _ hI => (hI (hsub I)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
          rw [Finset.sum_eq_single S0 (fun J _ hJ => (hJ (hsub J)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
          have hloc : localizingMatrix 0 g (fun S => ∏ i ∈ S, x i) S0 S0 = g.eval x := by
            simp [localizingMatrix, S0, AffineIneq.eval]
          rw [hloc]
          have hge : 0 ≤ g.eval x := hx'.1 g hg
          have : u S0 * g.eval x * u S0 = (u S0) ^ 2 * g.eval x := by ring
          rw [this]
          exact mul_nonneg (sq_nonneg _) hge
      · ext I J
        have hI : I.val = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp I.property)
        have hJ : J.val = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp J.property)
        simpa [localizingMatrix, hI, hJ, AffineIneq.eval] using hx'.2 h hh
  exact ⟨hlas, hsa⟩

lemma insert_left_inj {α : Type*} [DecidableEq α] {a : α} {s t : Finset α}
    (hs : a ∉ s) (ht : a ∉ t) (h : insert a s = insert a t) : s = t := by
  have h1 := congrArg (fun u => Finset.erase u a) h
  simpa [Finset.erase_insert hs, Finset.erase_insert ht] using h1

/-- Combinatorial square-idempotence identity for Boolean indicators. -/
lemma sum_powerset_double_union {n : ℕ} (F : Finset (Fin n) → ℝ) (I J : Finset (Fin n)) :
    ∑ K₁ ∈ J.powerset, ∑ K₂ ∈ J.powerset,
        ((-1 : ℝ) ^ K₁.card) * ((-1 : ℝ) ^ K₂.card) * F ((I ∪ K₁) ∪ (I ∪ K₂)) =
      ∑ K ∈ J.powerset, ((-1 : ℝ) ^ K.card) * F (I ∪ K) := by
  induction J using Finset.induction_on generalizing I with
  | empty => simp
  | @insert a J ha ih =>
    have hsplit : ∀ (G : Finset (Fin n) → ℝ),
        ∑ K ∈ (insert a J).powerset, G K =
          ∑ K ∈ J.powerset, G K + ∑ K ∈ J.powerset, G (insert a K) := by
      intro G
      rw [Finset.powerset_insert, Finset.sum_union]
      · congr 1
        rw [Finset.sum_image]
        intro s hs t ht hst
        exact insert_left_inj (fun h => ha (Finset.mem_powerset.mp hs h))
          (fun h => ha (Finset.mem_powerset.mp ht h)) hst
      · rw [Finset.disjoint_left]
        intro s hs hmem
        rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hs (Finset.mem_insert_self a t))
    rw [hsplit]
    have h1 : ∀ K₁ ∈ J.powerset,
        ∑ K₂ ∈ (insert a J).powerset,
          ((-1 : ℝ) ^ K₁.card) * ((-1 : ℝ) ^ K₂.card) * F ((I ∪ K₁) ∪ (I ∪ K₂)) =
        ∑ K₂ ∈ J.powerset,
          ((-1 : ℝ) ^ K₁.card) * ((-1 : ℝ) ^ K₂.card) * F ((I ∪ K₁) ∪ (I ∪ K₂)) -
        ∑ K₂ ∈ J.powerset,
          ((-1 : ℝ) ^ K₁.card) * ((-1 : ℝ) ^ K₂.card) * F ((insert a I ∪ K₁) ∪ (insert a I ∪ K₂)) := by
      intro K₁ _
      rw [hsplit, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun K₂ hK₂ => ?_
      have haK₂ : a ∉ K₂ := fun h => ha (Finset.mem_powerset.mp hK₂ h)
      rw [Finset.card_insert_of_notMem haK₂, pow_succ]
      have hunion : (I ∪ K₁) ∪ (I ∪ insert a K₂) = (insert a I ∪ K₁) ∪ (insert a I ∪ K₂) := by
        ext x; simp [or_left_comm, or_comm, or_assoc]
      rw [hunion]; ring
    have h2 : ∀ K₁ ∈ J.powerset,
        ∑ K₂ ∈ (insert a J).powerset,
          ((-1 : ℝ) ^ (insert a K₁).card) * ((-1 : ℝ) ^ K₂.card) *
            F ((I ∪ insert a K₁) ∪ (I ∪ K₂)) = 0 := by
      intro K₁ _
      rw [hsplit]
      have hcancel : ∑ K₂ ∈ J.powerset,
          ((-1 : ℝ) ^ (insert a K₁).card) * ((-1 : ℝ) ^ (insert a K₂).card) *
            F ((I ∪ insert a K₁) ∪ (I ∪ insert a K₂)) =
        -(∑ K₂ ∈ J.powerset,
          ((-1 : ℝ) ^ (insert a K₁).card) * ((-1 : ℝ) ^ K₂.card) *
            F ((I ∪ insert a K₁) ∪ (I ∪ K₂))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun K₂ hK₂ => ?_
        have haK₂ : a ∉ K₂ := fun h => ha (Finset.mem_powerset.mp hK₂ h)
        rw [Finset.card_insert_of_notMem haK₂, pow_succ]
        have hunion : (I ∪ insert a K₁) ∪ (I ∪ insert a K₂) = (I ∪ insert a K₁) ∪ (I ∪ K₂) := by
          ext x; simp [or_left_comm, or_comm, or_assoc]
        rw [hunion]; ring
      rw [hcancel, add_neg_cancel]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero,
      Finset.sum_sub_distrib, ih I, ih (insert a I)]
    rw [hsplit, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun K hK => ?_
    have haK : a ∉ K := fun h => ha (Finset.mem_powerset.mp hK h)
    rw [Finset.card_insert_of_notMem haK, pow_succ]
    have hunion : insert a I ∪ K = I ∪ insert a K := by
      ext x; simp [or_left_comm, or_comm]
    rw [hunion]; ring

lemma lasSet_subset_saSet {n : ℕ} (P : Relaxation01 n) (t : ℕ) :
    lasSet P t ⊆ saSet P t := by
  classical
  rintro x ⟨y, hy0, hy1, _, hL, hE⟩
  have hquad_sa : ∀ (g : AffineIneq n) (I J : Finset (Fin n)),
      Disjoint I J → I.card + J.card ≤ t →
      let u : SubsetsLe n t → ℝ := fun S =>
        ∑ K ∈ J.powerset, if S.val = I ∪ K then (-1 : ℝ) ^ K.card else 0
      (∑ A : SubsetsLe n t, ∑ B : SubsetsLe n t,
          u A * localizingMatrix t g y A B * u B) = saExpr g y I J := by
    intro g I J hdisj hcard u
    let F : Finset (Fin n) → ℝ := fun S => g.d * y S - ∑ s : Fin n, g.a s * y (S ∪ {s})
    have hcard_mem : ∀ K ∈ J.powerset, (I ∪ K).card ≤ t := fun K hK =>
      (Finset.card_union_le I K).trans
        ((Nat.add_le_add_left (Finset.card_le_card (Finset.mem_powerset.mp hK)) I.card).trans hcard)
    have hsum_u : ∀ (G : SubsetsLe n t → ℝ),
        (∑ A : SubsetsLe n t, u A * G A) =
        ∑ K ∈ J.powerset, if hK : K ∈ J.powerset then
          ((-1 : ℝ) ^ K.card) * G ⟨I ∪ K, hcard_mem K hK⟩ else 0 := by
      intro G
      simp only [u, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K hK => ?_
      rw [dif_pos hK]
      rw [Finset.sum_eq_single ⟨I ∪ K, hcard_mem K hK⟩]
      · simp
      · intro A _ hne
        have hval : A.val ≠ I ∪ K := fun h => hne (Subtype.ext h)
        simp [hval]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    have h1 : (∑ A : SubsetsLe n t, ∑ B : SubsetsLe n t, u A * localizingMatrix t g y A B * u B) =
        ∑ K₁ ∈ J.powerset, ∑ K₂ ∈ J.powerset,
          ((-1 : ℝ) ^ K₁.card) * ((-1 : ℝ) ^ K₂.card) * F ((I ∪ K₁) ∪ (I ∪ K₂)) := by
      have hstep1 := hsum_u (fun A => ∑ B : SubsetsLe n t, localizingMatrix t g y A B * u B)
      have hre : (∑ A : SubsetsLe n t, ∑ B : SubsetsLe n t, u A * localizingMatrix t g y A B * u B) =
          ∑ A : SubsetsLe n t, u A * ∑ B : SubsetsLe n t, localizingMatrix t g y A B * u B := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => by ring
      rw [hre, hstep1]
      refine Finset.sum_congr rfl fun K₁ hK₁ => ?_
      rw [dif_pos hK₁]
      have hre2 : (∑ B : SubsetsLe n t, localizingMatrix t g y ⟨I ∪ K₁, hcard_mem K₁ hK₁⟩ B * u B) =
          ∑ B : SubsetsLe n t, u B * localizingMatrix t g y ⟨I ∪ K₁, hcard_mem K₁ hK₁⟩ B := by
        refine Finset.sum_congr rfl fun B _ => by ring
      rw [hre2, hsum_u (fun B => localizingMatrix t g y ⟨I ∪ K₁, hcard_mem K₁ hK₁⟩ B), Finset.mul_sum]
      refine Finset.sum_congr rfl fun K₂ hK₂ => ?_
      rw [dif_pos hK₂]
      simp only [localizingMatrix, F]
      ring
    rw [h1, sum_powerset_double_union]
    rfl
  refine ⟨y, hy0, hy1, fun g hg I J hdisj hcard => ?_, fun h hh I J hdisj hcard => ?_⟩
  · rw [← hquad_sa g I J hdisj hcard]
    exact ((posSemidef_iff_sum _).mp (hL g hg)).2 _
  · rw [← hquad_sa h I J hdisj hcard, hE h hh]
    simp

lemma lasSet_subset_lsPlusClosure {n : ℕ} (P : Relaxation01 n) :
    ∀ t : ℕ, lasSet P t ⊆ iterClosure lsPlusClosure t P.polytope
  | 0 => (thm_las_zero_proved P).1.subset
  | t + 1 => by
    classical
    intro x hx
    rcases hx with ⟨y, hy0, hy1, hM, hL, hE⟩
    have hx_t : x ∈ lasSet P t :=
      lasSet_antitone P (Nat.le_succ t) ⟨y, hy0, hy1, hM, hL, hE⟩
    have hx_prev : x ∈ iterClosure lsPlusClosure t P.polytope :=
      lasSet_subset_lsPlusClosure P t hx_t
    have hx_P : x ∈ P.polytope :=
      (iterClosure_antitone lsPlusClosure_subset P.polytope (Nat.zero_le t)) hx_prev
    let embOpt : Option (Fin n) → SubsetsLe n (t + 2)
      | none => ⟨∅, by simp⟩
      | some i => ⟨{i}, by simp⟩
    let Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
      (momentMatrix n (t + 1) y).submatrix embOpt embOpt
    have hY_psd : Y.PosSemidef := posSemidef_submatrix_lift hM embOpt
    have hY_sym : Y.IsSymm := ((posSemidef_iff_sum Y).mp hY_psd).1
    refine ⟨hx_prev, Y, ⟨hx_P.1, hY_sym, ?_, ?_, ?_, ?_⟩, hY_psd⟩
    · simp [Y, embOpt, momentMatrix, hy0]
    · intro i
      simp [Y, embOpt, momentMatrix, hy1]
    · intro i
      by_cases hxi : x i = 0
      · refine ⟨x, hx_prev, fun j => ?_⟩
        have hdiag0 : Y (some i) (some i) = 0 := by simp [Y, embOpt, momentMatrix, hy1, hxi]
        have hij0 : Y (some i) (some j) = 0 := posSemidef_diag_zero hY_psd hdiag0 (some j)
        have hsym_ij : Y (some j) (some i) = Y (some i) (some j) := by
          have := congrFun (congrFun hY_sym (some i)) (some j)
          simpa [Matrix.transpose_apply] using this
        rw [hsym_ij, hij0, hxi, zero_mul]
      · have hxi_pos : 0 < x i := lt_of_le_of_ne (hx_P.1 i).1 (Ne.symm hxi)
        let y1 : Finset (Fin n) → ℝ := fun S => y (S ∪ {i}) / x i
        let x1 : Fin n → ℝ := fun j => y ({j} ∪ {i}) / x i
        have hx1_las : x1 ∈ lasSet P t := by
          let f1 : SubsetsLe n (t + 1) → SubsetsLe n (t + 2) :=
            fun I => ⟨I.val ∪ {i}, (Finset.card_union_le I.val {i}).trans (by
              have := I.property; rw [Finset.card_singleton]; omega)⟩
          let f0 : SubsetsLe n t → SubsetsLe n (t + 1) :=
            fun I => ⟨I.val ∪ {i}, (Finset.card_union_le I.val {i}).trans (by
              have := I.property; rw [Finset.card_singleton]; omega)⟩
          refine ⟨y1, by simp [y1, hy1, hxi], fun j => rfl, ?_, fun g hg => ?_, fun h hh => ?_⟩
          · have hsub : momentMatrix n t y1 =
                (x i)⁻¹ • (momentMatrix n (t + 1) y).submatrix f1 f1 := by
              ext A B
              simp only [momentMatrix, y1, Matrix.smul_apply, Matrix.submatrix_apply, f1, smul_eq_mul]
              have hun : (A.val ∪ {i}) ∪ (B.val ∪ {i}) = (A.val ∪ B.val) ∪ {i} := by
                ext k; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
              rw [hun, div_eq_inv_mul]
            rw [hsub]
            exact posSemidef_smul (posSemidef_submatrix_lift hM f1) (inv_nonneg.mpr hxi_pos.le)
          · have hsub : localizingMatrix t g y1 =
                (x i)⁻¹ • (localizingMatrix (t + 1) g y).submatrix f0 f0 := by
              ext A B
              simp only [localizingMatrix, y1, Matrix.smul_apply, Matrix.submatrix_apply, f0, smul_eq_mul]
              have hun1 : (A.val ∪ {i}) ∪ (B.val ∪ {i}) = (A.val ∪ B.val) ∪ {i} := by
                ext k; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
              have hun2 : ∀ s : Fin n,
                  A.val ∪ B.val ∪ {i} ∪ {s} = (A.val ∪ B.val ∪ {s}) ∪ {i} := by
                intro s; ext k; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
              rw [hun1]
              simp_rw [hun2, div_eq_inv_mul]
              rw [mul_sub, Finset.mul_sum]
              congr 1
              · ring
              · exact Finset.sum_congr rfl fun s _ => by ring
            rw [hsub]
            exact posSemidef_smul (posSemidef_submatrix_lift (hL g hg) f0) (inv_nonneg.mpr hxi_pos.le)
          · ext A B
            have hEAB := congrFun (congrFun (hE h hh) (f0 A)) (f0 B)
            simp only [localizingMatrix, y1, f0, Matrix.zero_apply] at hEAB ⊢
            have hun1 : (A.val ∪ {i}) ∪ (B.val ∪ {i}) = (A.val ∪ B.val) ∪ {i} := by
              ext k; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
            have hun2 : ∀ s : Fin n,
                A.val ∪ B.val ∪ {i} ∪ {s} = (A.val ∪ B.val ∪ {s}) ∪ {i} := by
              intro s; ext k; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
            rw [hun1] at hEAB
            simp_rw [hun2] at hEAB
            have hlin : h.d * (y (A.val ∪ B.val ∪ {i}) / x i) -
                ∑ s : Fin n, h.a s * (y (A.val ∪ B.val ∪ {s} ∪ {i}) / x i) =
                (h.d * y (A.val ∪ B.val ∪ {i}) -
                  ∑ s : Fin n, h.a s * y (A.val ∪ B.val ∪ {s} ∪ {i})) / x i := by
              rw [sub_div, Finset.sum_div]
              congr 1
              · ring
              · exact Finset.sum_congr rfl fun s _ => by ring
            rw [hlin, hEAB, zero_div]
        refine ⟨x1, lasSet_subset_lsPlusClosure P t hx1_las, fun j => ?_⟩
        simp only [Y, Matrix.submatrix_apply, embOpt, momentMatrix, x1]
        field_simp
    · intro i
      by_cases hxi1 : x i = 1
      · refine ⟨x, hx_prev, fun j => ?_⟩
        have hnull : Y none none - 2 * Y none (some i) + Y (some i) (some i) = 0 := by
          simp [Y, embOpt, momentMatrix, hy0, hy1, hxi1]; ring
        have heq := posSemidef_null_sub hY_psd hnull (some j)
        have hsym1 : Y (some j) none = Y none (some j) := by
          have := congrFun (congrFun hY_sym none) (some j)
          simpa [Matrix.transpose_apply] using this
        have hsym2 : Y (some j) (some i) = Y (some i) (some j) := by
          have := congrFun (congrFun hY_sym (some i)) (some j)
          simpa [Matrix.transpose_apply] using this
        rw [hsym1, hsym2, heq, sub_self, hxi1, sub_self, zero_mul]
      · have h1x_pos : 0 < 1 - x i := sub_pos.mpr (lt_of_le_of_ne (hx_P.1 i).2 hxi1)
        have h1x_ne : 1 - x i ≠ 0 := ne_of_gt h1x_pos
        let y0 : Finset (Fin n) → ℝ := fun S => (y S - y (S ∪ {i})) / (1 - x i)
        let x0 : Fin n → ℝ := fun j => (x j - y ({j} ∪ {i})) / (1 - x i)
        have hcong_diff : ∀ {k : ℕ} (F : Finset (Fin n) → ℝ)
            (hF : (Matrix.of fun (A B : SubsetsLe n (k + 1)) => F (A.val ∪ B.val)).PosSemidef),
            (Matrix.of fun (A B : SubsetsLe n k) =>
              F (A.val ∪ B.val) - F (A.val ∪ B.val ∪ {i})).PosSemidef := by
          intro k F hF
          let embA : SubsetsLe n k → SubsetsLe n (k + 1) :=
            fun A => ⟨A.val, A.property.trans (Nat.le_succ k)⟩
          let embAi : SubsetsLe n k → SubsetsLe n (k + 1) :=
            fun A => ⟨A.val ∪ {i}, (Finset.card_union_le A.val {i}).trans (by
              have := A.property; rw [Finset.card_singleton]; omega)⟩
          let B : Matrix (SubsetsLe n k) (SubsetsLe n (k + 1)) ℝ :=
            fun A C => (if C = embA A then 1 else 0) - (if C = embAi A then 1 else 0)
          have hmul : (Matrix.of fun (A B' : SubsetsLe n k) =>
              F (A.val ∪ B'.val) - F (A.val ∪ B'.val ∪ {i})) =
              B * (Matrix.of fun (C D : SubsetsLe n (k + 1)) => F (C.val ∪ D.val)) * B.transpose := by
            ext A A'
            simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
            have h1 : ∀ D : SubsetsLe n (k + 1),
                (∑ C : SubsetsLe n (k + 1), B A C * F (C.val ∪ D.val)) =
                F (A.val ∪ D.val) - F (A.val ∪ {i} ∪ D.val) := by
              intro D
              simp only [B, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, embA, embAi]
            simp_rw [h1]
            simp only [B, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, embA, embAi]
            have hu1 : A.val ∪ (A'.val ∪ {i}) = A.val ∪ A'.val ∪ {i} := by
              ext s; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
            have hu2 : A.val ∪ {i} ∪ A'.val = A.val ∪ A'.val ∪ {i} := by
              ext s; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
            have hu3 : A.val ∪ {i} ∪ (A'.val ∪ {i}) = A.val ∪ A'.val ∪ {i} := by
              ext s; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
            rw [hu1, hu2, hu3]; ring
          rw [hmul]
          exact posSemidef_congruence hF B
        have hx0_las : x0 ∈ lasSet P t := by
          refine ⟨y0, ?_, fun j => ?_, ?_, fun g hg => ?_, fun h hh => ?_⟩
          · simp [y0, hy0, hy1, h1x_ne]
          · simp only [y0, x0, hy1]
          · have hsub : momentMatrix n t y0 =
                (1 - x i)⁻¹ • Matrix.of (fun A B : SubsetsLe n (t + 1) =>
                  y (A.val ∪ B.val) - y (A.val ∪ B.val ∪ {i})) := by
              ext A B
              simp [momentMatrix, y0, div_eq_inv_mul]
            rw [hsub]
            exact posSemidef_smul (hcong_diff y hM) (inv_nonneg.mpr h1x_pos.le)
          · let Fg : Finset (Fin n) → ℝ := fun S => g.d * y S - ∑ s : Fin n, g.a s * y (S ∪ {s})
            have hsub : localizingMatrix t g y0 =
                (1 - x i)⁻¹ • Matrix.of (fun A B : SubsetsLe n t =>
                  Fg (A.val ∪ B.val) - Fg (A.val ∪ B.val ∪ {i})) := by
              ext A B
              simp only [localizingMatrix, y0, Fg, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
              have hun : ∀ s : Fin n, A.val ∪ B.val ∪ {s} ∪ {i} = A.val ∪ B.val ∪ {i} ∪ {s} := by
                intro s; ext k; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
              simp_rw [hun, div_eq_inv_mul]
              have hsum : ∑ s : Fin n, g.a s * ((1 - x i)⁻¹ * (y (A.val ∪ B.val ∪ {s}) - y (A.val ∪ B.val ∪ {i} ∪ {s}))) =
                  (1 - x i)⁻¹ * ((∑ s : Fin n, g.a s * y (A.val ∪ B.val ∪ {s})) -
                    ∑ s : Fin n, g.a s * y (A.val ∪ B.val ∪ {i} ∪ {s})) := by
                rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun s _ => by ring
              rw [hsum]; ring
            rw [hsub]
            exact posSemidef_smul (hcong_diff Fg (hL g hg)) (inv_nonneg.mpr h1x_pos.le)
          · ext A B
            let embA : SubsetsLe n t → SubsetsLe n (t + 1) :=
              fun S => ⟨S.val, S.property.trans (Nat.le_succ t)⟩
            let embAi : SubsetsLe n t → SubsetsLe n (t + 1) :=
              fun S => ⟨S.val ∪ {i}, (Finset.card_union_le S.val {i}).trans (by
                have := S.property; rw [Finset.card_singleton]; omega)⟩
            have h1 := congrFun (congrFun (hE h hh) (embA A)) (embA B)
            have h2 := congrFun (congrFun (hE h hh) (embAi A)) (embA B)
            simp only [localizingMatrix, embA, embAi, Matrix.zero_apply] at h1 h2
            have hu1 : A.val ∪ {i} ∪ B.val = A.val ∪ B.val ∪ {i} := by
              ext k; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
            have hu2 : ∀ s : Fin n, A.val ∪ B.val ∪ {i} ∪ {s} = A.val ∪ B.val ∪ {s} ∪ {i} := by
              intro s; ext k; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
            rw [hu1] at h2
            simp_rw [hu2] at h2
            change h.d * y0 (A.val ∪ B.val) - ∑ s : Fin n, h.a s * y0 (A.val ∪ B.val ∪ {s}) = 0
            simp only [y0]
            have hlin : h.d * ((y (A.val ∪ B.val) - y (A.val ∪ B.val ∪ {i})) / (1 - x i)) -
                ∑ s : Fin n, h.a s * ((y (A.val ∪ B.val ∪ {s}) - y (A.val ∪ B.val ∪ {s} ∪ {i})) / (1 - x i)) =
                ((h.d * y (A.val ∪ B.val) - ∑ s : Fin n, h.a s * y (A.val ∪ B.val ∪ {s})) -
                 (h.d * y (A.val ∪ B.val ∪ {i}) - ∑ s : Fin n, h.a s * y (A.val ∪ B.val ∪ {s} ∪ {i}))) /
                  (1 - x i) := by
              have hs1 : ∑ s : Fin n, h.a s * ((y (A.val ∪ B.val ∪ {s}) - y (A.val ∪ B.val ∪ {s} ∪ {i})) / (1 - x i)) =
                  ((∑ s : Fin n, h.a s * y (A.val ∪ B.val ∪ {s})) -
                   ∑ s : Fin n, h.a s * y (A.val ∪ B.val ∪ {s} ∪ {i})) / (1 - x i) := by
                rw [← Finset.sum_sub_distrib, Finset.sum_div]
                exact Finset.sum_congr rfl fun s _ => by ring
              rw [hs1]
              ring
            rw [hlin, h1, h2, sub_self, zero_div]
        refine ⟨x0, lasSet_subset_lsPlusClosure P t hx0_las, fun j => ?_⟩
        simp only [Y, Matrix.submatrix_apply, embOpt, momentMatrix, x0, Finset.union_empty, hy1]
        field_simp

/-- C02: Laurent's inclusion `Las_t(P) ⊆ N_+^{(t)}(P) ∩ SA_t(P)`. -/
theorem thm_las_subset_lsplus_and_sa_proved {n : ℕ} (P : Relaxation01 n) (t : ℕ) :
    lasSet P t ⊆ iterClosure lsPlusClosure t P.polytope ∩ saSet P t :=
  fun _ hx => ⟨lasSet_subset_lsPlusClosure P t hx, lasSet_subset_saSet P t hx⟩

lemma saExpr_insert_left {n : ℕ} (g : AffineIneq n) (y : Finset (Fin n) → ℝ)
    (i : Fin n) (I J : Finset (Fin n)) (hiJ : i ∈ J) :
    saExpr g (fun S => y (S ∪ {i})) I J = 0 := by
  classical
  have hJ : J = insert i (J.erase i) := (Finset.insert_erase hiJ).symm
  have hnot : i ∉ J.erase i := Finset.notMem_erase i J
  rw [hJ, saExpr, Finset.powerset_insert, Finset.sum_union]
  · have himg : ∑ K ∈ (J.erase i).powerset.image (insert i),
        ((-1 : ℝ) ^ K.card) *
          (g.d * y (I ∪ K ∪ {i}) - ∑ s : Fin n, g.a s * y (I ∪ K ∪ {s} ∪ {i})) =
      -(∑ K ∈ (J.erase i).powerset,
        ((-1 : ℝ) ^ K.card) *
          (g.d * y (I ∪ K ∪ {i}) - ∑ s : Fin n, g.a s * y (I ∪ K ∪ {s} ∪ {i}))) := by
      rw [Finset.sum_image, ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun K hK => ?_
        have hiK : i ∉ K := fun h => hnot (Finset.mem_powerset.mp hK h)
        rw [Finset.card_insert_of_notMem hiK, pow_succ]
        have hu1 : I ∪ insert i K ∪ {i} = I ∪ K ∪ {i} := by
          ext k; simp [or_left_comm, or_comm, or_assoc]
        have hu2 : ∀ s : Fin n, I ∪ insert i K ∪ {s} ∪ {i} = I ∪ K ∪ {s} ∪ {i} := by
          intro s; ext k; simp [or_left_comm, or_comm, or_assoc]
        simp_rw [hu1, hu2]; ring
      · intro s hs t ht hst
        exact insert_left_inj (fun h => hnot (Finset.mem_powerset.mp hs h))
          (fun h => hnot (Finset.mem_powerset.mp ht h)) hst
    rw [himg, add_neg_cancel]
  · rw [Finset.disjoint_left]
    intro s hs hmem
    rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
    exact hnot (Finset.mem_powerset.mp hs (Finset.mem_insert_self i t))

lemma saExpr_cond_zero_eq {n : ℕ} (g : AffineIneq n) (y : Finset (Fin n) → ℝ)
    (i : Fin n) (I J : Finset (Fin n)) (hiJ : i ∉ J) :
    saExpr g (fun S => y S - y (S ∪ {i})) I J = saExpr g y I (insert i J) := by
  classical
  symm
  rw [saExpr, Finset.powerset_insert, Finset.sum_union]
  · have himg : ∑ K ∈ J.powerset.image (insert i),
        ((-1 : ℝ) ^ K.card) *
          (g.d * y (I ∪ K) - ∑ s : Fin n, g.a s * y (I ∪ K ∪ {s})) =
      -(∑ K ∈ J.powerset,
        ((-1 : ℝ) ^ K.card) *
          (g.d * y (I ∪ K ∪ {i}) - ∑ s : Fin n, g.a s * y (I ∪ K ∪ {s} ∪ {i}))) := by
      rw [Finset.sum_image, ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun K hK => ?_
        have hiK : i ∉ K := fun h => hiJ (Finset.mem_powerset.mp hK h)
        rw [Finset.card_insert_of_notMem hiK, pow_succ]
        have hu1 : I ∪ insert i K = I ∪ K ∪ {i} := by
          ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hu2 : ∀ s : Fin n, I ∪ K ∪ {i} ∪ {s} = I ∪ K ∪ {s} ∪ {i} := by
          intro s; ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [hu1]; simp_rw [hu2]; ring
      · intro s hs t ht hst
        exact insert_left_inj (fun h => hiJ (Finset.mem_powerset.mp hs h))
          (fun h => hiJ (Finset.mem_powerset.mp ht h)) hst
    rw [himg, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, saExpr]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hsum : ∑ s : Fin n, g.a s * (y (I ∪ K ∪ {s}) - y (I ∪ K ∪ {s} ∪ {i})) =
        (∑ s : Fin n, g.a s * y (I ∪ K ∪ {s})) -
        ∑ s : Fin n, g.a s * y (I ∪ K ∪ {s} ∪ {i}) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsum]; ring
  · rw [Finset.disjoint_left]
    intro s hs hmem
    rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
    exact hiJ (Finset.mem_powerset.mp hs (Finset.mem_insert_self i t))

lemma saSet_subset_lsClosure {n : ℕ} (P : Relaxation01 n) :
    ∀ t : ℕ, saSet P t ⊆ iterClosure lsClosure t P.polytope
  | 0 => (thm_las_zero_proved P).2.subset
  | t + 1 => by
    classical
    intro x hx
    rcases hx with ⟨y, hy0, hy1, hineq, heq⟩
    have hx_t : x ∈ saSet P t := saSet_antitone P (Nat.le_succ t) ⟨y, hy0, hy1, hineq, heq⟩
    have hx_prev : x ∈ iterClosure lsClosure t P.polytope := saSet_subset_lsClosure P t hx_t
    have hx_P : x ∈ P.polytope :=
      (iterClosure_antitone lsClosure_subset P.polytope (Nat.zero_le t)) hx_prev
    let Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ := fun a b =>
      match a, b with
      | none, none => 1
      | none, some j => x j
      | some i, none => x i
      | some i, some j => y ({i} ∪ {j})
    have hY_sym : Y.IsSymm := by
      ext a b
      rw [Matrix.transpose_apply]
      cases a <;> cases b <;> simp [Y, Finset.pair_comm]
    have hbox_ij : ∀ i j : Fin n, 0 ≤ y ({i} ∪ {j}) ∧ y ({i} ∪ {j}) ≤ x i ∧
        y ({i} ∪ {j}) ≤ x j ∧ x i + x j - 1 ≤ y ({i} ∪ {j}) := by
      intro i j
      have hps : ({i} : Finset (Fin n)).powerset = {∅, {i}} := by
        ext s; simp [Finset.subset_singleton_iff]
      have h1 := hineq _ (boxLower_mem_allIneqs P j) {i} ∅ (by simp) (by simp)
      have h2 := hineq _ (boxUpper_mem_allIneqs P j) {i} ∅ (by simp) (by simp)
      have h3 := hineq _ (boxLower_mem_allIneqs P j) ∅ {i} (by simp) (by simp)
      have h4 := hineq _ (boxUpper_mem_allIneqs P j) ∅ {i} (by simp) (by simp)
      simp only [saExpr, AffineIneq.boxLower, AffineIneq.boxUpper, Finset.powerset_empty, hps,
        Finset.sum_singleton, Finset.sum_pair (Finset.empty_ne_singleton i),
        Finset.card_empty, Finset.card_singleton, pow_zero, pow_one, one_mul, neg_one_mul,
        Finset.union_empty, Finset.empty_union, zero_mul, zero_sub,
        ite_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hy0, hy1] at h1 h2 h3 h4
      have hcomm : ({j} ∪ {i} : Finset (Fin n)) = {i} ∪ {j} := Finset.union_comm _ _
      have hcomm' : ({i} ∪ {j} : Finset (Fin n)) = {i, j} := by ext k; simp
      have hcomm'' : ({j, i} : Finset (Fin n)) = {i, j} := Finset.pair_comm j i
      simp only [hcomm', hcomm''] at h1 h2 h3 h4 ⊢
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨hx_prev, Y, hx_P.1, hY_sym, rfl, fun i => ⟨rfl, by simp [Y, hy1]⟩, ?_, ?_⟩
    · intro i
      by_cases hxi0 : x i = 0
      · refine ⟨x, hx_prev, fun j => ?_⟩
        have hb := hbox_ij i j
        have h0 : y ({i} ∪ {j}) = 0 := by linarith
        have hc : ({j} ∪ {i} : Finset (Fin n)) = {i} ∪ {j} := Finset.union_comm _ _
        change y ({j} ∪ {i}) = x i * x j
        rw [hc, h0, hxi0, zero_mul]
      · have hxi_pos : 0 < x i := lt_of_le_of_ne (hx_P.1 i).1 (Ne.symm hxi0)
        let y1 : Finset (Fin n) → ℝ := fun S => y (S ∪ {i}) / x i
        let x1 : Fin n → ℝ := fun j => y ({j} ∪ {i}) / x i
        have hsa_y1 : ∀ (g : AffineIneq n) (I J : Finset (Fin n)),
            saExpr g y1 I J = saExpr g (fun S => y (S ∪ {i})) I J / x i := by
          intro g I J
          simp only [saExpr, y1, Finset.sum_div]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [mul_div_assoc, sub_div, Finset.sum_div]
          congr 1; congr 1
          · ring
          · exact Finset.sum_congr rfl fun s _ => by ring
        have hsa_insert : ∀ (g : AffineIneq n) (I J : Finset (Fin n)),
            saExpr g (fun S => y (S ∪ {i})) I J = saExpr g y (I ∪ {i}) J := by
          intro g I J
          simp only [saExpr]
          refine Finset.sum_congr rfl fun K _ => ?_
          have hu1 : I ∪ K ∪ {i} = (I ∪ {i}) ∪ K := by
            ext k; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
          have hu2 : ∀ s, I ∪ K ∪ {s} ∪ {i} = (I ∪ {i}) ∪ K ∪ {s} := by
            intro s; ext k; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
          rw [hu1]; simp_rw [hu2]
        have hx1_sa : x1 ∈ saSet P t := by
          refine ⟨y1, by simp [y1, hy1, hxi0], fun j => rfl,
            fun g hg I J hdisj hcard => ?_, fun h hh I J hdisj hcard => ?_⟩
          · rw [hsa_y1]
            by_cases hiJ : i ∈ J
            · rw [saExpr_insert_left g y i I J hiJ, zero_div]
            · rw [hsa_insert]
              have hdisj' : Disjoint (I ∪ {i}) J := by
                rw [Finset.disjoint_union_left]
                exact ⟨hdisj, Finset.disjoint_singleton_left.mpr hiJ⟩
              have hcard' : (I ∪ {i}).card + J.card ≤ t + 1 := by
                have := Finset.card_union_le I {i}; rw [Finset.card_singleton] at this; omega
              exact div_nonneg (hineq g hg (I ∪ {i}) J hdisj' hcard') hxi_pos.le
          · rw [hsa_y1]
            by_cases hiJ : i ∈ J
            · rw [saExpr_insert_left h y i I J hiJ, zero_div]
            · rw [hsa_insert]
              have hdisj' : Disjoint (I ∪ {i}) J := by
                rw [Finset.disjoint_union_left]
                exact ⟨hdisj, Finset.disjoint_singleton_left.mpr hiJ⟩
              have hcard' : (I ∪ {i}).card + J.card ≤ t + 1 := by
                have := Finset.card_union_le I {i}; rw [Finset.card_singleton] at this; omega
              rw [heq h hh (I ∪ {i}) J hdisj' hcard', zero_div]
        refine ⟨x1, saSet_subset_lsClosure P t hx1_sa, fun j => ?_⟩
        simp only [Y, x1]
        field_simp
    · intro i
      by_cases hxi1 : x i = 1
      · refine ⟨x, hx_prev, fun j => ?_⟩
        have hb := hbox_ij i j
        have heq_ij : y ({i} ∪ {j}) = x j := by linarith
        have hc : ({j} ∪ {i} : Finset (Fin n)) = {i} ∪ {j} := Finset.union_comm _ _
        change x j - y ({j} ∪ {i}) = (1 - x i) * x j
        rw [hc, heq_ij, hxi1]; ring
      · have h1x_pos : 0 < 1 - x i := sub_pos.mpr (lt_of_le_of_ne (hx_P.1 i).2 hxi1)
        have h1x_ne : 1 - x i ≠ 0 := ne_of_gt h1x_pos
        let y0 : Finset (Fin n) → ℝ := fun S => (y S - y (S ∪ {i})) / (1 - x i)
        let x0 : Fin n → ℝ := fun j => (x j - y ({j} ∪ {i})) / (1 - x i)
        have hsa_y0 : ∀ (g : AffineIneq n) (I J : Finset (Fin n)),
            saExpr g y0 I J = saExpr g (fun S => y S - y (S ∪ {i})) I J / (1 - x i) := by
          intro g I J
          simp only [saExpr, y0, Finset.sum_div]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [mul_div_assoc]
          congr 1
          have h1 : g.d * ((y (I ∪ K) - y (I ∪ K ∪ {i})) / (1 - x i)) =
              g.d * (y (I ∪ K) - y (I ∪ K ∪ {i})) / (1 - x i) := by ring
          have h2 : ∑ s : Fin n, g.a s * ((y (I ∪ K ∪ {s}) - y (I ∪ K ∪ {s} ∪ {i})) / (1 - x i)) =
              (∑ s : Fin n, g.a s * (y (I ∪ K ∪ {s}) - y (I ∪ K ∪ {s} ∪ {i}))) / (1 - x i) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun s _ => by ring
          rw [h1, h2, ← sub_div]
        have hx0_sa : x0 ∈ saSet P t := by
          refine ⟨y0, by simp [y0, hy0, hy1, h1x_ne], fun j => by simp only [y0, x0, hy1],
            fun g hg I J hdisj hcard => ?_, fun h hh I J hdisj hcard => ?_⟩
          · rw [hsa_y0]
            by_cases hiI : i ∈ I
            · have hzero : saExpr g (fun S => y S - y (S ∪ {i})) I J = 0 := by
                simp only [saExpr]
                refine Finset.sum_eq_zero fun K _ => ?_
                have hu1 : I ∪ K ∪ {i} = I ∪ K := by
                  ext k; simp only [Finset.mem_union, Finset.mem_singleton]
                  constructor
                  · rintro (h | rfl); exact h; exact Or.inl hiI
                  · intro h; exact Or.inl h
                have hu2 : ∀ s, I ∪ K ∪ {s} ∪ {i} = I ∪ K ∪ {s} := by
                  intro s; ext k; simp only [Finset.mem_union, Finset.mem_singleton]
                  constructor
                  · rintro (h | rfl); exact h; exact Or.inl (Or.inl hiI)
                  · intro h; exact Or.inl h
                simp_rw [hu1, hu2, sub_self, mul_zero, Finset.sum_const_zero, sub_zero, mul_zero]
              rw [hzero, zero_div]
            · by_cases hiJ : i ∈ J
              · have hsplit : saExpr g (fun S => y S - y (S ∪ {i})) I J =
                    saExpr g y I J - saExpr g (fun S => y (S ∪ {i})) I J := by
                  simp only [saExpr, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun K _ => ?_
                  have : ∑ s : Fin n, g.a s * (y (I ∪ K ∪ {s}) - y (I ∪ K ∪ {s} ∪ {i})) =
                      (∑ s : Fin n, g.a s * y (I ∪ K ∪ {s})) -
                      ∑ s : Fin n, g.a s * y (I ∪ K ∪ {s} ∪ {i}) := by
                    rw [← Finset.sum_sub_distrib]
                    exact Finset.sum_congr rfl fun s _ => by ring
                  rw [this]; ring
                rw [hsplit, saExpr_insert_left g y i I J hiJ, sub_zero]
                exact div_nonneg (hineq g hg I J hdisj (hcard.trans (Nat.le_succ t))) h1x_pos.le
              · rw [saExpr_cond_zero_eq g y i I J hiJ]
                have hdisj' : Disjoint I (insert i J) :=
                  Finset.disjoint_insert_right.mpr ⟨hiI, hdisj⟩
                have hcard' : I.card + (insert i J).card ≤ t + 1 := by
                  rw [Finset.card_insert_of_notMem hiJ]; omega
                exact div_nonneg (hineq g hg I (insert i J) hdisj' hcard') h1x_pos.le
          · rw [hsa_y0]
            by_cases hiI : i ∈ I
            · have hzero : saExpr h (fun S => y S - y (S ∪ {i})) I J = 0 := by
                simp only [saExpr]
                refine Finset.sum_eq_zero fun K _ => ?_
                have hu1 : I ∪ K ∪ {i} = I ∪ K := by
                  ext k; simp only [Finset.mem_union, Finset.mem_singleton]
                  constructor
                  · rintro (h | rfl); exact h; exact Or.inl hiI
                  · intro h; exact Or.inl h
                have hu2 : ∀ s, I ∪ K ∪ {s} ∪ {i} = I ∪ K ∪ {s} := by
                  intro s; ext k; simp only [Finset.mem_union, Finset.mem_singleton]
                  constructor
                  · rintro (h | rfl); exact h; exact Or.inl (Or.inl hiI)
                  · intro h; exact Or.inl h
                simp_rw [hu1, hu2, sub_self, mul_zero, Finset.sum_const_zero, sub_zero, mul_zero]
              rw [hzero, zero_div]
            · by_cases hiJ : i ∈ J
              · have hsplit : saExpr h (fun S => y S - y (S ∪ {i})) I J =
                    saExpr h y I J - saExpr h (fun S => y (S ∪ {i})) I J := by
                  simp only [saExpr, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun K _ => ?_
                  have : ∑ s : Fin n, h.a s * (y (I ∪ K ∪ {s}) - y (I ∪ K ∪ {s} ∪ {i})) =
                      (∑ s : Fin n, h.a s * y (I ∪ K ∪ {s})) -
                      ∑ s : Fin n, h.a s * y (I ∪ K ∪ {s} ∪ {i}) := by
                    rw [← Finset.sum_sub_distrib]
                    exact Finset.sum_congr rfl fun s _ => by ring
                  rw [this]; ring
                rw [hsplit, saExpr_insert_left h y i I J hiJ, sub_zero,
                  heq h hh I J hdisj (hcard.trans (Nat.le_succ t)), zero_div]
              · rw [saExpr_cond_zero_eq h y i I J hiJ]
                have hdisj' : Disjoint I (insert i J) :=
                  Finset.disjoint_insert_right.mpr ⟨hiI, hdisj⟩
                have hcard' : I.card + (insert i J).card ≤ t + 1 := by
                  rw [Finset.card_insert_of_notMem hiJ]; omega
                rw [heq h hh I (insert i J) hdisj' hcard', zero_div]
        refine ⟨x0, saSet_subset_lsClosure P t hx0_sa, fun j => ?_⟩
        simp only [Y, x0]
        field_simp

lemma intHull_subset_lasSet {n : ℕ} (P : Relaxation01 n) (r : ℕ) :
    P.intHull ⊆ lasSet P r := by
  intro x hx
  rw [Relaxation01.intHull, convexHull_eq] at hx
  rcases hx with ⟨ι, s, w, z, hw0, hw1, hz, hcomb⟩
  let y : Finset (Fin n) → ℝ := fun S => ∑ k ∈ s, w k * ∏ i ∈ S, z k i
  have hprod_bin : ∀ k ∈ s, ∀ (A B : Finset (Fin n)),
      (∏ i ∈ A, z k i) * (∏ i ∈ B, z k i) = ∏ i ∈ A ∪ B, z k i := by
    intro k hk A B
    have hzB := (hz k hk).2
    have hsq : ∀ i : Fin n, z k i * z k i = z k i := fun i => by
      rcases hzB i with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [← Finset.prod_union_inter]
    have h1 : ∀ C : Finset (Fin n), ∏ i ∈ C, z k i * z k i = ∏ i ∈ C, z k i :=
      fun C => Finset.prod_congr rfl fun i _ => hsq i
    have hsub : A ∩ B ⊆ A ∪ B := Finset.inter_subset_left.trans Finset.subset_union_left
    rw [← Finset.prod_sdiff hsub]
    calc
      ((∏ i ∈ (A ∪ B) \ (A ∩ B), z k i) * ∏ i ∈ A ∩ B, z k i) * ∏ i ∈ A ∩ B, z k i
        = (∏ i ∈ (A ∪ B) \ (A ∩ B), z k i) * ((∏ i ∈ A ∩ B, z k i) * ∏ i ∈ A ∩ B, z k i) := by ring
      _ = (∏ i ∈ (A ∪ B) \ (A ∩ B), z k i) * ∏ i ∈ A ∩ B, (z k i * z k i) := by
          rw [Finset.prod_mul_distrib]
      _ = (∏ i ∈ (A ∪ B) \ (A ∩ B), z k i) * ∏ i ∈ A ∩ B, z k i := by rw [h1]
  refine ⟨y, ?_, ?_, ?_, fun g hg => ?_, fun h hh => ?_⟩
  · simp [y, hw1]
  · intro i
    rw [Finset.centerMass, hw1, inv_one, one_smul] at hcomb
    have hci := congrFun hcomb i
    simpa [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hci
  · have heq : momentMatrix n r y =
        Matrix.of fun (I J : SubsetsLe n (r + 1)) =>
          ∑ k ∈ s, w k * (∏ i ∈ I.val, z k i) * (∏ i ∈ J.val, z k i) := by
      ext I J
      simp only [momentMatrix, Matrix.of_apply, y]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mul_assoc, hprod_bin k hk I.val J.val]
    rw [heq]
    exact posSemidef_of_sum_rank_one s w hw0 (fun k (I : SubsetsLe n (r + 1)) => ∏ i ∈ I.val, z k i)
  · have heq : localizingMatrix r g y =
        Matrix.of fun (I J : SubsetsLe n r) =>
          ∑ k ∈ s, (w k * g.eval (z k)) * (∏ i ∈ I.val, z k i) * (∏ i ∈ J.val, z k i) := by
      ext I J
      simp only [localizingMatrix, Matrix.of_apply, y, AffineIneq.eval]
      rw [Finset.mul_sum]
      have hswap : ∑ t : Fin n, g.a t * ∑ k ∈ s, w k * ∏ i ∈ I.val ∪ J.val ∪ {t}, z k i =
          ∑ k ∈ s, w k * (∑ t : Fin n, g.a t * z k t) * ∏ i ∈ I.val ∪ J.val, z k i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hpt := hprod_bin k hk (I.val ∪ J.val) {t}
        simp only [Finset.prod_singleton] at hpt
        rw [← hpt]; ring
      rw [hswap, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← hprod_bin k hk I.val J.val]; ring
    rw [heq]
    exact posSemidef_of_sum_rank_one s (fun k => w k * g.eval (z k))
      (fun k hk => mul_nonneg (hw0 k hk) (((mem_polytope_iff_allIneqs P _).mp (hz k hk).1).1 g hg))
      (fun k (I : SubsetsLe n r) => ∏ i ∈ I.val, z k i)
  · ext I J
    simp only [localizingMatrix, Matrix.zero_apply, y]
    rw [Finset.mul_sum]
    have hswap : ∑ t : Fin n, h.a t * ∑ k ∈ s, w k * ∏ i ∈ I.val ∪ J.val ∪ {t}, z k i =
        ∑ k ∈ s, w k * (∑ t : Fin n, h.a t * z k t) * ∏ i ∈ I.val ∪ J.val, z k i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hpt := hprod_bin k hk (I.val ∪ J.val) {t}
      simp only [Finset.prod_singleton] at hpt
      rw [← hpt]; ring
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hz0 : h.eval (z k) = 0 := ((mem_polytope_iff_allIneqs P _).mp (hz k hk).1).2 h hh
    simp only [AffineIneq.eval] at hz0
    have : h.d * (w k * ∏ i ∈ I.val ∪ J.val, z k i) -
        w k * (∑ t : Fin n, h.a t * z k t) * ∏ i ∈ I.val ∪ J.val, z k i =
        w k * (h.d - ∑ t : Fin n, h.a t * z k t) * ∏ i ∈ I.val ∪ J.val, z k i := by ring
    rw [this, hz0, mul_zero, zero_mul]

/-- C03: Elementary hierarchy inclusions and integer-hull containment for all 7 hierarchies. -/
theorem thm_hierarchy_inclusions_proved {n : ℕ} (P : Relaxation01 n) (t : ℕ) :
    splitClosure P.polytope ⊆ cgClosure P.polytope ∧
    lsPlusClosure P.polytope ⊆ lsClosure P.polytope ∧
    lsClosure P.polytope ⊆ bccClosure P.polytope ∧
    saSet P t ⊆ iterClosure lsClosure t P.polytope ∧
    P.intHull ⊆ iterClosure cgClosure t P.polytope ∧
    P.intHull ⊆ iterClosure splitClosure t P.polytope ∧
    P.intHull ⊆ iterClosure bccClosure t P.polytope ∧
    P.intHull ⊆ iterClosure lsClosure t P.polytope ∧
    P.intHull ⊆ iterClosure lsPlusClosure t P.polytope ∧
    P.intHull ⊆ saSet P t ∧
    P.intHull ⊆ lasSet P t := by
  have hLas := intHull_subset_lasSet P t
  have hSA := hLas.trans (lasSet_subset_saSet P t)
  have hLSplus := hLas.trans (lasSet_subset_lsPlusClosure P t)
  have hLS := hSA.trans (saSet_subset_lsClosure P t)
  have hBCC := hLS.trans (iterClosure_subset_of_subset
    (fun _ _ h => lsClosure_mono h) (fun S => lsClosure_subset_bccClosure S) t P.polytope)
  exact ⟨splitClosure_subset_cgClosure P.polytope,
    lsPlusClosure_subset_lsClosure P.polytope,
    lsClosure_subset_bccClosure P.polytope,
    saSet_subset_lsClosure P t,
    intHull_subset_iterClosure_cg P t,
    intHull_subset_iterClosure_split P t,
    hBCC, hLS, hLSplus, hSA, hLas⟩

/-- C04: Global rank monotonicity inequalities among the seven hierarchies. -/
theorem thm_rank_monotonicity_proved {n : ℕ} (P : Relaxation01 n) :
    splitRank P ≤ cgRank P ∧
    lsRank P ≤ bccRank P ∧
    saRank P ≤ lsRank P ∧
    lasRank P ≤ saRank P ∧
    lsPlusRank P ≤ lsRank P ∧
    lasRank P ≤ lsPlusRank P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hierarchyRank_mono
      (fun t => iterClosure_subset_of_subset (fun _ _ h => splitClosure_mono h)
        (fun S => splitClosure_subset_cgClosure S) t P.polytope)
      (fun t => intHull_subset_iterClosure_split P t)
  · exact hierarchyRank_mono
      (fun t => iterClosure_subset_of_subset (fun _ _ h => lsClosure_mono h)
        (fun S => lsClosure_subset_bccClosure S) t P.polytope)
      (fun t => (thm_hierarchy_inclusions_proved P t).2.2.2.2.2.2.2.1)
  · exact hierarchyRank_mono
      (fun t => saSet_subset_lsClosure P t)
      (fun t => (thm_hierarchy_inclusions_proved P t).2.2.2.2.2.2.2.2.2.1)
  · exact hierarchyRank_mono
      (fun t => lasSet_subset_saSet P t)
      (fun t => intHull_subset_lasSet P t)
  · exact hierarchyRank_mono
      (fun t => iterClosure_subset_of_subset (fun _ _ h => lsPlusClosure_mono h)
        (fun S => lsPlusClosure_subset_lsClosure S) t P.polytope)
      (fun t => (thm_hierarchy_inclusions_proved P t).2.2.2.2.2.2.2.2.1)
  · exact hierarchyRank_mono
      (fun t => lasSet_subset_lsPlusClosure P t)
      (fun t => intHull_subset_lasSet P t)

/-- C05: Whenever `P_I = ∅`, the non-empty cone lift `Q(P)` has integer hull `{0}`. -/
theorem thm_cone_lift_int_hull_proved {n : ℕ} (P : Relaxation01 n) (hP : P.intHull = ∅) :
    P.coneLift.intHull = {(0 : Fin (n + 1) → ℝ)} := by
  have hP_pts : P.intPoints = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    have : z ∈ P.intHull := subset_convexHull ℝ _ hz
    rw [hP] at this
    exact this
  have hQ_pts : P.coneLift.intPoints = {(0 : Fin (n + 1) → ℝ)} := by
    ext z
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzP, hzB⟩
      rcases hzB 0 with hz0 | hz1
      · funext k
        refine Fin.cases hz0 (fun i => ?_) k
        have hdom := hzP.2.1 (AffineIneq.coneDom i) (by
          simp [Relaxation01.coneLift])
        rw [eval_coneDom, hz0] at hdom
        have hlo := (hzP.1 i.succ).1
        simp only [Pi.zero_apply]
        linarith
      · exfalso
        let x : Fin n → ℝ := fun i => z i.succ
        have hxP : x ∈ P.intPoints := by
          refine ⟨⟨fun i => hzP.1 i.succ, fun g hg => ?_, fun h hh => ?_⟩, fun i => hzB i.succ⟩
          · have hq := hzP.2.1 (AffineIneq.coneHomog g) (by
              simp [Relaxation01.coneLift]; exact Or.inr ⟨g, hg, rfl⟩)
            rw [eval_coneHomog, hz1, mul_one] at hq
            exact hq
          · have hq := hzP.2.2 (AffineIneq.coneHomog h) (by
              simp [Relaxation01.coneLift]; exact ⟨h, hh, rfl⟩)
            rw [eval_coneHomog, hz1, mul_one] at hq
            exact hq
        rw [hP_pts] at hxP
        exact hxP
    · rintro rfl
      exact ⟨zero_mem_coneLift_polytope P, fun _ => Or.inl rfl⟩
  rw [Relaxation01.intHull, hQ_pts, convexHull_singleton]

/-! ## Section 6: Unified `W₀(c)` Six-Hierarchy Protection (`C10`, Lemma 2.1(b)) -/

lemma W0_mono {n c₁ c₂ : ℕ} (h : c₁ ≤ c₂) : W0 n c₁ ⊆ W0 n c₂ :=
  fun _ ⟨h1, h2⟩ => ⟨h1, h2.trans h⟩

lemma halfVec_mem_W0 {n c : ℕ} : halfVec n ∈ W0 n c := by
  refine ⟨fun _ => Or.inr (Or.inl rfl), ?_⟩
  have : Finset.univ.filter (fun i : Fin n => halfVec n i = 0 ∨ halfVec n i = 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _; simp [halfVec]
  rw [this]; simp

lemma update_mem_W0 {n c : ℕ} {x : Fin n → ℝ} (hx : x ∈ W0 n c) (i : Fin n)
    {v : ℝ} (hv : v = 0 ∨ v = 1) :
    Function.update x i v ∈ W0 n (c + 1) := by
  classical
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hji : j = i
    · subst hji; simp only [Function.update_self]
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · rw [Function.update_of_ne hji]; exact hx.1 j
  · have hsub : Finset.univ.filter (fun j : Fin n =>
        Function.update x i v j = 0 ∨ Function.update x i v j = 1) ⊆
      insert i (Finset.univ.filter (fun j : Fin n => x j = 0 ∨ x j = 1)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
      by_cases hji : j = i
      · exact Or.inl hji
      · rw [Function.update_of_ne hji] at hj; exact Or.inr hj
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hx.2 1))

lemma sum_powerset_neg_half {n : ℕ} (J : Finset (Fin n)) :
    ∑ K ∈ J.powerset, ((-1 : ℝ) ^ K.card) * ((1 / 2 : ℝ) ^ K.card) = (1 / 2 : ℝ) ^ J.card := by
  have h : ∀ K : Finset (Fin n),
      ((-1 : ℝ) ^ K.card) * ((1 / 2 : ℝ) ^ K.card) = ∏ _ ∈ K, (-(1 / 2 : ℝ)) := by
    intro K
    rw [Finset.prod_const, ← mul_pow]; norm_num
  simp_rw [h]
  have hprod := Finset.prod_one_add (s := J) (f := fun _ : Fin n => (-(1 / 2 : ℝ)))
  rw [← hprod, Finset.prod_const]
  norm_num

lemma saExpr_uniform_rademacher {n : ℕ} (g : AffineIneq n) (I J : Finset (Fin n))
    (hdisj : Disjoint I J) :
    let w : Fin n → ℝ := fun i => if i ∈ I then 1 else if i ∈ J then 0 else (1 : ℝ) / 2
    saExpr g (fun S => ((1 : ℝ) / 2) ^ S.card) I J =
      ((1 : ℝ) / 2) ^ (I.card + J.card) * g.eval w := by
  classical
  intro w
  have hbase : ∑ K ∈ J.powerset, ((-1 : ℝ) ^ K.card) * ((1 / 2 : ℝ) ^ (I ∪ K).card) =
      ((1 : ℝ) / 2) ^ (I.card + J.card) := by
    have h1 : ∀ K ∈ J.powerset,
        ((-1 : ℝ) ^ K.card) * ((1 / 2 : ℝ) ^ (I ∪ K).card) =
        ((1 / 2 : ℝ) ^ I.card) * (((-1 : ℝ) ^ K.card) * ((1 / 2 : ℝ) ^ K.card)) := by
      intro K hK
      have hd : Disjoint I K := hdisj.mono_right (Finset.mem_powerset.mp hK)
      rw [Finset.card_union_of_disjoint hd, pow_add]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_powerset_neg_half, pow_add]
  have hterm : ∀ s : Fin n,
      ∑ K ∈ J.powerset, ((-1 : ℝ) ^ K.card) * ((1 / 2 : ℝ) ^ (I ∪ K ∪ {s}).card) =
        ((1 : ℝ) / 2) ^ (I.card + J.card) * w s := by
    intro s
    by_cases hsI : s ∈ I
    · have hu : ∀ K, I ∪ K ∪ {s} = I ∪ K := fun K => by
        ext k; simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro (h | rfl); exact h; exact Or.inl hsI
        · intro h; exact Or.inl h
      simp_rw [hu, hbase]
      simp [w, hsI]
    · by_cases hsJ : s ∈ J
      · have hJ : J = insert s (J.erase s) := (Finset.insert_erase hsJ).symm
        have hnot : s ∉ J.erase s := Finset.notMem_erase s J
        rw [hJ, Finset.powerset_insert, Finset.sum_union]
        · have himg : ∑ K ∈ (J.erase s).powerset.image (insert s),
              ((-1 : ℝ) ^ K.card) * ((1 / 2 : ℝ) ^ (I ∪ K ∪ {s}).card) =
            -(∑ K ∈ (J.erase s).powerset,
              ((-1 : ℝ) ^ K.card) * ((1 / 2 : ℝ) ^ (I ∪ K ∪ {s}).card)) := by
            rw [Finset.sum_image, ← Finset.sum_neg_distrib]
            · refine Finset.sum_congr rfl fun K hK => ?_
              have hsK : s ∉ K := fun h => hnot (Finset.mem_powerset.mp hK h)
              rw [Finset.card_insert_of_notMem hsK, pow_succ]
              have hu : I ∪ insert s K ∪ {s} = I ∪ K ∪ {s} := by
                ext k; simp [or_left_comm, or_comm, or_assoc]
              rw [hu]; ring
            · intro a ha b hb hab
              exact insert_left_inj (fun h => hnot (Finset.mem_powerset.mp ha h))
                (fun h => hnot (Finset.mem_powerset.mp hb h)) hab
          rw [himg, add_neg_cancel]
          simp [w, hsI, hsJ]
        · rw [Finset.disjoint_left]
          intro a ha hm
          rcases Finset.mem_image.mp hm with ⟨b, _, rfl⟩
          exact hnot (Finset.mem_powerset.mp ha (Finset.mem_insert_self s b))
      · have h1 : ∀ K ∈ J.powerset,
            ((-1 : ℝ) ^ K.card) * ((1 / 2 : ℝ) ^ (I ∪ K ∪ {s}).card) =
            ((1 / 2 : ℝ) * (((-1 : ℝ) ^ K.card) * ((1 / 2 : ℝ) ^ (I ∪ K).card))) := by
          intro K hK
          have hsK : s ∉ K := fun h => hsJ (Finset.mem_powerset.mp hK h)
          have hsIK : s ∉ I ∪ K := by simp [hsI, hsK]
          rw [Finset.union_singleton, Finset.card_insert_of_notMem hsIK, pow_succ]; ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hbase]
        simp [w, hsI, hsJ]; ring
  simp only [saExpr, AffineIneq.eval, mul_sub, Finset.sum_sub_distrib]
  have hleft : ∑ K ∈ J.powerset, ((-1 : ℝ) ^ K.card) * (g.d * ((1 / 2 : ℝ) ^ (I ∪ K).card)) =
      ((1 / 2 : ℝ) ^ (I.card + J.card)) * g.d := by
    have : ∀ K, ((-1 : ℝ) ^ K.card) * (g.d * ((1 / 2 : ℝ) ^ (I ∪ K).card)) =
        g.d * (((-1 : ℝ) ^ K.card) * ((1 / 2 : ℝ) ^ (I ∪ K).card)) := fun K => by ring
    simp_rw [this, ← Finset.mul_sum, hbase]; ring
  have hright : ∑ K ∈ J.powerset,
        ((-1 : ℝ) ^ K.card) * (∑ s : Fin n, g.a s * ((1 / 2 : ℝ) ^ (I ∪ K ∪ {s}).card)) =
      ((1 / 2 : ℝ) ^ (I.card + J.card)) * ∑ s : Fin n, g.a s * w s := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : ∀ K, ((-1 : ℝ) ^ K.card) * (g.a s * ((1 / 2 : ℝ) ^ (I ∪ K ∪ {s}).card)) =
        g.a s * (((-1 : ℝ) ^ K.card) * ((1 / 2 : ℝ) ^ (I ∪ K ∪ {s}).card)) := fun K => by ring
    simp_rw [this, ← Finset.mul_sum, hterm s]; ring
  rw [hleft, hright]

lemma halfVec_mem_saSet_of_W0 {n c : ℕ} (P : Relaxation01 n) (hW : W0 n c ⊆ P.polytope) :
    halfVec n ∈ saSet P c := by
  classical
  refine ⟨fun S => ((1 : ℝ) / 2) ^ S.card, by simp, fun i => by simp [halfVec],
    fun g hg I J hdisj hcard => ?_, fun h hh I J hdisj hcard => ?_⟩
  · rw [saExpr_uniform_rademacher g I J hdisj]
    let w : Fin n → ℝ := fun i => if i ∈ I then 1 else if i ∈ J then 0 else (1 : ℝ) / 2
    have hw : w ∈ W0 n c := by
      refine ⟨fun i => by by_cases h1 : i ∈ I <;> by_cases h2 : i ∈ J <;> simp [w, h1, h2], ?_⟩
      have hsub : Finset.univ.filter (fun i : Fin n => w i = 0 ∨ w i = 1) ⊆ I ∪ J := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_contra hnot; push Not at hnot
        simp [w, hnot.1, hnot.2] at hi
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le I J).trans hcard)
    exact mul_nonneg (by positivity) (((mem_polytope_iff_allIneqs P w).mp (hW hw)).1 g hg)
  · rw [saExpr_uniform_rademacher h I J hdisj]
    let w : Fin n → ℝ := fun i => if i ∈ I then 1 else if i ∈ J then 0 else (1 : ℝ) / 2
    have hw : w ∈ W0 n c := by
      refine ⟨fun i => by by_cases h1 : i ∈ I <;> by_cases h2 : i ∈ J <;> simp [w, h1, h2], ?_⟩
      have hsub : Finset.univ.filter (fun i : Fin n => w i = 0 ∨ w i = 1) ⊆ I ∪ J := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_contra hnot; push Not at hnot
        simp [w, hnot.1, hnot.2] at hi
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le I J).trans hcard)
    rw [((mem_polytope_iff_allIneqs P w).mp (hW hw)).2 h hh, mul_zero]

lemma cons_one_halfVec_mem_saSet_coneLift {n c : ℕ} (P : Relaxation01 n)
    (hW : W0 n c ⊆ P.polytope) :
    Fin.cons 1 (halfVec n) ∈ saSet P.coneLift c := by
  classical
  let yQ : Finset (Fin (n + 1)) → ℝ := fun S => ((1 : ℝ) / 2) ^ (S.erase 0).card
  have hcons_sa : ∀ (g : AffineIneq (n + 1)) (I J : Finset (Fin (n + 1))),
      Disjoint I J → I.card + J.card ≤ c →
      (∀ w ∈ W0 n c, 0 ≤ g.eval (Fin.cons 1 w)) → 0 ≤ saExpr g yQ I J := by
    intro g I J hdisj hcard hgW
    by_cases h0J : (0 : Fin (n + 1)) ∈ J
    · have hJ : J = insert 0 (J.erase 0) := (Finset.insert_erase h0J).symm
      have hnot : (0 : Fin (n + 1)) ∉ J.erase 0 := Finset.notMem_erase 0 J
      rw [hJ, saExpr, Finset.powerset_insert, Finset.sum_union]
      · have himg : ∑ K ∈ (J.erase 0).powerset.image (insert 0),
            ((-1 : ℝ) ^ K.card) *
              (g.d * yQ (I ∪ K) - ∑ s : Fin (n + 1), g.a s * yQ (I ∪ K ∪ {s})) =
          -(∑ K ∈ (J.erase 0).powerset,
            ((-1 : ℝ) ^ K.card) *
              (g.d * yQ (I ∪ K) - ∑ s : Fin (n + 1), g.a s * yQ (I ∪ K ∪ {s}))) := by
          rw [Finset.sum_image, ← Finset.sum_neg_distrib]
          · refine Finset.sum_congr rfl fun K hK => ?_
            have h0K : (0 : Fin (n + 1)) ∉ K := fun h => hnot (Finset.mem_powerset.mp hK h)
            rw [Finset.card_insert_of_notMem h0K, pow_succ]
            have he1 : ((I ∪ insert 0 K).erase 0) = (I ∪ K).erase 0 := by
              ext k; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert]; tauto
            have he2 : ∀ s, ((I ∪ insert 0 K ∪ {s}).erase 0) = (I ∪ K ∪ {s}).erase 0 := by
              intro s; ext k; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert]; tauto
            simp only [yQ, he1, he2]; ring
          · intro a ha b hb hab
            exact insert_left_inj (fun h => hnot (Finset.mem_powerset.mp ha h))
              (fun h => hnot (Finset.mem_powerset.mp hb h)) hab
        rw [himg, add_neg_cancel]
      · rw [Finset.disjoint_left]
        intro a ha hm
        rcases Finset.mem_image.mp hm with ⟨b, _, rfl⟩
        exact hnot (Finset.mem_powerset.mp ha (Finset.mem_insert_self 0 b))
    · let I' : Finset (Fin n) := Finset.univ.filter fun i => i.succ ∈ I
      let J' : Finset (Fin n) := Finset.univ.filter fun i => i.succ ∈ J
      have hdisj' : Disjoint I' J' := by
        rw [Finset.disjoint_left]
        intro i hiI hiJ
        simp only [I', J', Finset.mem_filter, Finset.mem_univ, true_and] at hiI hiJ
        exact Finset.disjoint_left.mp hdisj hiI hiJ
      have hI'card : I'.card ≤ I.card := by
        have hsub : I'.image Fin.succ ⊆ I := by
          intro k hk; rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp hi).2
        rw [← Finset.card_image_of_injective I' (Fin.succ_injective n)]
        exact Finset.card_le_card hsub
      have hJ'card : J'.card = J.card := by
        have hbij : J'.image Fin.succ = J := by
          ext k
          simp only [Finset.mem_image, J', Finset.mem_filter, Finset.mem_univ, true_and]
          refine Fin.cases ?_ ?_ k
          · simp [h0J]
          · intro i; simp
        rw [← hbij, Finset.card_image_of_injective _ (Fin.succ_injective n)]
      let g' : AffineIneq n := { d := g.d - g.a 0, a := fun i => g.a i.succ }
      have heval_g' : ∀ w : Fin n → ℝ, g'.eval w = g.eval (Fin.cons 1 w) := fun w => by
        simp [g', AffineIneq.eval, Fin.sum_univ_succ]; ring
      have hbij_pow : saExpr g yQ I J = saExpr g' (fun S => ((1 : ℝ) / 2) ^ S.card) I' J' := by
        have hJeq : J = J'.image Fin.succ := by
          ext k
          simp only [Finset.mem_image, J', Finset.mem_filter, Finset.mem_univ, true_and]
          refine Fin.cases ?_ ?_ k
          · simp [h0J]
          · intro i; simp
        rw [saExpr, saExpr, hJeq]
        refine Finset.sum_nbij' (fun K => Finset.univ.filter fun i => i.succ ∈ K)
          (fun K' => K'.image Fin.succ) ?_ ?_ ?_ ?_ ?_
        · intro K hK
          rw [Finset.mem_powerset] at hK ⊢
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hmem := hK hi
          simp only [Finset.mem_image, J', Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨j, hj, hij⟩
          have : j = i := Fin.succ_injective n hij
          subst this; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        · intro K' hK'
          rw [Finset.mem_powerset] at hK' ⊢
          exact Finset.image_subset_image hK'
        · intro K hK
          rw [Finset.mem_powerset] at hK
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine Fin.cases ?_ ?_ k
          · constructor
            · rintro ⟨i, _, hi⟩; exact (Fin.succ_ne_zero i hi).elim
            · intro h0K
              have := hK h0K
              simp at this
          · intro i; simp
        · intro K' _
          ext i; simp
        · intro K hK
          rw [Finset.mem_powerset] at hK
          let K' := Finset.univ.filter fun i : Fin n => i.succ ∈ K
          have hK_eq : K = K'.image Fin.succ := by
            ext k
            simp only [Finset.mem_image, K', Finset.mem_filter, Finset.mem_univ, true_and]
            refine Fin.cases ?_ ?_ k
            · constructor
              · intro h0K; have := hK h0K; simp at this
              · rintro ⟨i, _, hi⟩; exact (Fin.succ_ne_zero i hi).elim
            · intro i; simp
          have hKcard : K.card = K'.card := by
            rw [hK_eq, Finset.card_image_of_injective _ (Fin.succ_injective n)]
          have herase_card : ∀ (S : Finset (Fin (n + 1))),
              (S.erase 0).card = (Finset.univ.filter fun i : Fin n => i.succ ∈ S).card := by
            intro S
            have hbi : (Finset.univ.filter fun i : Fin n => i.succ ∈ S).image Fin.succ = S.erase 0 := by
              ext k
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              refine Fin.cases ?_ ?_ k
              · simp
              · intro i; simp
            rw [← hbi, Finset.card_image_of_injective _ (Fin.succ_injective n)]
          have heq1 : ((I ∪ K).erase 0).card = (I' ∪ K').card := by
            rw [herase_card]
            congr 1; ext i; simp [I', K']
          have heq0 : ((I ∪ K ∪ {0}).erase 0).card = (I' ∪ K').card := by
            rw [herase_card]
            congr 1; ext i; simp [I', K', Fin.succ_ne_zero]
          have heqs : ∀ s : Fin n, ((I ∪ K ∪ {s.succ}).erase 0).card = (I' ∪ K' ∪ {s}).card := by
            intro s
            rw [herase_card]
            congr 1; ext i; simp [I', K']
          rw [hKcard, Fin.sum_univ_succ]
          simp only [yQ, g', heq1, heq0, heqs]
          ring
      rw [hbij_pow, saExpr_uniform_rademacher g' I' J' hdisj', heval_g']
      let w : Fin n → ℝ := fun i => if i ∈ I' then 1 else if i ∈ J' then 0 else (1 : ℝ) / 2
      have hw : w ∈ W0 n c := by
        refine ⟨fun i => by by_cases h1 : i ∈ I' <;> by_cases h2 : i ∈ J' <;> simp [w, h1, h2], ?_⟩
        have hsub : Finset.univ.filter (fun i : Fin n => w i = 0 ∨ w i = 1) ⊆ I' ∪ J' := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
          by_contra hnot; push Not at hnot
          simp [w, hnot.1, hnot.2] at hi
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le I' J').trans (by omega))
      exact mul_nonneg (by positivity) (hgW w hw)
  have hcons_sa_eq : ∀ (h : AffineIneq (n + 1)) (I J : Finset (Fin (n + 1))),
      Disjoint I J → I.card + J.card ≤ c →
      (∀ w ∈ W0 n c, h.eval (Fin.cons 1 w) = 0) → saExpr h yQ I J = 0 := by
    intro h I J hdisj hcard hhW
    have h1 := hcons_sa h I J hdisj hcard (fun w hw => le_of_eq (hhW w hw).symm)
    have h2 := hcons_sa h.neg I J hdisj hcard (fun w hw => by
      have : h.neg.eval (Fin.cons 1 w) = -h.eval (Fin.cons 1 w) := by
        simp [AffineIneq.neg, AffineIneq.eval]; ring
      rw [this, hhW w hw, neg_zero])
    have hneg : saExpr h.neg yQ I J = -saExpr h yQ I J := by
      simp only [saExpr, AffineIneq.neg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun K _ => ?_
      have : ∑ s, (-h.a s) * yQ (I ∪ K ∪ {s}) = -∑ s, h.a s * yQ (I ∪ K ∪ {s}) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [this]; ring
    linarith
  refine ⟨yQ, by simp [yQ], fun i => ?_, fun g hg I J hdisj hcard => ?_,
    fun h hh I J hdisj hcard => ?_⟩
  · refine Fin.cases ?_ ?_ i
    · simp [yQ]
    · intro j
      have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
      have herase : ({j.succ} : Finset (Fin (n + 1))).erase 0 = {j.succ} :=
        Finset.erase_eq_of_notMem (by simp [hne.symm])
      simp [yQ, herase, halfVec]
  · exact hcons_sa g I J hdisj hcard fun w hw =>
      ((mem_polytope_iff_allIneqs P.coneLift _).mp (cons_one_mem_coneLift_polytope P (hW hw))).1 g hg
  · exact hcons_sa_eq h I J hdisj hcard fun w hw =>
      ((mem_polytope_iff_allIneqs P.coneLift _).mp (cons_one_mem_coneLift_polytope P (hW hw))).2 h hh

lemma W0_step_lsPlus {n k : ℕ} :
    W0 n k ⊆ lsPlusClosure (W0 n (k + 1)) := by
  classical
  intro x hx
  have hx_cube : x ∈ unitCube n := fun i => by
    rcases hx.1 i with h0 | hhalf | h1
    · rw [h0]; norm_num
    · rw [hhalf]; norm_num
    · rw [h1]; norm_num
  have hx_next : x ∈ W0 n (k + 1) := W0_mono (Nat.le_succ k) hx
  let Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ := fun a b =>
    match a, b with
    | none, none => 1
    | none, some j => x j
    | some i, none => x i
    | some i, some j => if i = j then x i else x i * x j
  have hY_psd : Y.PosSemidef := by
    let e : Option (Fin n) → SubsetsLe n 1
      | none => ⟨∅, by simp⟩
      | some i => ⟨{i}, by simp⟩
    have heq : Y = (momentMatrix n 0 (fun S => ∏ i ∈ S, x i)).submatrix e e := by
      ext a b
      cases a <;> cases b <;> simp [Y, e, momentMatrix]
      rename_i i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [Finset.prod_pair hij, if_neg hij]
    rw [heq]
    exact posSemidef_submatrix_lift (momentMatrix_zero_posSemidef hx_cube) e
  have hY_sym : Y.IsSymm := ((posSemidef_iff_sum Y).mp hY_psd).1
  refine ⟨hx_next, Y, ⟨hx_cube, hY_sym, rfl, fun i => ⟨rfl, by simp [Y]⟩, ?_, ?_⟩, hY_psd⟩
  · intro i
    rcases hx.1 i with h0 | hhalf | h1
    · refine ⟨x, hx_next, fun j => ?_⟩
      by_cases hji : j = i <;> simp [Y, hji, h0]
    · refine ⟨Function.update x i 1, update_mem_W0 hx i (Or.inr rfl), fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simp [Y, hhalf]
      · simp [Y, hji, mul_comm]
    · refine ⟨x, hx_next, fun j => ?_⟩
      by_cases hji : j = i <;> simp [Y, hji, h1]
  · intro i
    rcases hx.1 i with h0 | hhalf | h1
    · refine ⟨x, hx_next, fun j => ?_⟩
      by_cases hji : j = i <;> simp [Y, hji, h0]
    · refine ⟨Function.update x i 0, update_mem_W0 hx i (Or.inl rfl), fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simp [Y, hhalf]
      · simp [Y, hji]; ring
    · refine ⟨x, hx_next, fun j => ?_⟩
      by_cases hji : j = i <;> simp [Y, hji, h1]

lemma W0_subset_iter_lsPlus {n c : ℕ} (P : Relaxation01 n) (hW : W0 n c ⊆ P.polytope) :
    ∀ t ≤ c, W0 n (c - t) ⊆ iterClosure lsPlusClosure t P.polytope
  | 0, _ => by simp only [iterClosure, Nat.sub_zero]; exact hW
  | t + 1, htc => by
    have hprev := W0_subset_iter_lsPlus P hW t (Nat.le_of_succ_le htc)
    have hstep : W0 n (c - (t + 1)) ⊆ lsPlusClosure (W0 n (c - t)) := by
      have heq : c - (t + 1) + 1 = c - t := by omega
      simpa [heq] using (W0_step_lsPlus (n := n) (k := c - (t + 1)))
    exact hstep.trans (lsPlusClosure_mono hprev)

lemma W0_step_split {n k : ℕ} :
    W0 n k ⊆ splitClosure (W0 n (k + 1)) := by
  classical
  intro x hx
  have hx_next : x ∈ W0 n (k + 1) := W0_mono (Nat.le_succ k) hx
  refine ⟨hx_next, ?_⟩
  simp only [Set.mem_iInter]
  intro π _ π₀
  let F : Finset (Fin n) := Finset.univ.filter fun i => x i = (1 : ℝ) / 2
  have hdecomp : ∃ m : ℤ,
      ∑ i : Fin n, (π i : ℝ) * x i = (m : ℝ) + ((∑ i ∈ F, π i : ℤ) : ℝ) / 2 := by
    let m : ℤ := ∑ i ∈ Finset.univ \ F, π i * (if x i = 1 then 1 else 0)
    refine ⟨m, ?_⟩
    rw [← Finset.sum_sdiff (Finset.subset_univ F)]
    have hF : ∑ i ∈ F, (π i : ℝ) * x i = ((∑ i ∈ F, π i : ℤ) : ℝ) / 2 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hx_half : x i = (1 : ℝ) / 2 := (Finset.mem_filter.mp hi).2
      rw [hx_half]; ring
    have hcF : ∑ i ∈ Finset.univ \ F, (π i : ℝ) * x i = (m : ℝ) := by
      simp only [m, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnot : x i ≠ (1 : ℝ) / 2 := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rcases hx.1 i with h0 | hhalf | h1
      · simp [h0]
      · exact (hnot hhalf).elim
      · simp [h1]
    rw [hcF, hF]
  rcases hdecomp with ⟨m, hm⟩
  by_cases heven : Even (∑ i ∈ F, π i)
  · rcases heven with ⟨q, hq⟩
    have hx_int : ∑ i : Fin n, (π i : ℝ) * x i = ((m + q : ℤ) : ℝ) := by
      rw [hm, hq]; push_cast; ring
    refine subset_convexHull ℝ _ ⟨hx_next, ?_⟩
    simp only [splitDisj, Set.mem_ofPred_eq, hx_int]
    rcases le_or_gt (m + q) π₀ with hle | hgt
    · left; exact_mod_cast hle
    · right; have : π₀ + 1 ≤ m + q := hgt; exact_mod_cast this
  · have hex : ∃ i ∈ F, ¬ Even (π i) := by
      by_contra hall; push Not at hall
      have hsum_ev : ∀ s : Finset (Fin n), (∀ i ∈ s, Even (π i)) → Even (∑ i ∈ s, π i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro h
          rw [Finset.sum_insert ha]
          exact (h a (Finset.mem_insert_self _ _)).add
            (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact heven (hsum_ev F hall)
    rcases hex with ⟨i, hiF, hodd⟩
    have hxi : x i = (1 : ℝ) / 2 := (Finset.mem_filter.mp hiF).2
    let y0 := Function.update x i 0
    let y1 := Function.update x i 1
    have hy0_W : y0 ∈ W0 n (k + 1) := update_mem_W0 hx i (Or.inl rfl)
    have hy1_W : y1 ∈ W0 n (k + 1) := update_mem_W0 hx i (Or.inr rfl)
    have hsum_odd : Odd (∑ j ∈ F, π j) := Int.not_even_iff_odd.mp heven
    have hpi_odd : Odd (π i) := Int.not_even_iff_odd.mp hodd
    have hminus_even : Even ((∑ j ∈ F, π j) - π i) := hsum_odd.sub_odd hpi_odd
    have hplus_even : Even ((∑ j ∈ F, π j) + π i) := hsum_odd.add_odd hpi_odd
    have hy0_sum : ∑ j : Fin n, (π j : ℝ) * y0 j =
        (∑ j : Fin n, (π j : ℝ) * x j) - (π i : ℝ) / 2 := by
      have hdiff : ∀ j : Fin n, (π j : ℝ) * y0 j - (π j : ℝ) * x j =
          if j = i then -(π i : ℝ) / 2 else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [y0, hxi]; ring
        · simp [y0, hji]
      have hs : (∑ j : Fin n, (π j : ℝ) * y0 j) - (∑ j : Fin n, (π j : ℝ) * x j) = -(π i : ℝ) / 2 := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [hdiff]; simp
      linarith
    have hy1_sum : ∑ j : Fin n, (π j : ℝ) * y1 j =
        (∑ j : Fin n, (π j : ℝ) * x j) + (π i : ℝ) / 2 := by
      have hdiff : ∀ j : Fin n, (π j : ℝ) * y1 j - (π j : ℝ) * x j =
          if j = i then (π i : ℝ) / 2 else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [y1, hxi]; ring
        · simp [y1, hji]
      have hs : (∑ j : Fin n, (π j : ℝ) * y1 j) - (∑ j : Fin n, (π j : ℝ) * x j) = (π i : ℝ) / 2 := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [hdiff]; simp
      linarith
    have hy0_D : y0 ∈ splitDisj π π₀ := by
      rcases hminus_even with ⟨q, hq⟩
      have hval : ∑ j : Fin n, (π j : ℝ) * y0 j = ((m + q : ℤ) : ℝ) := by
        rw [hy0_sum, hm]
        have hqr : ((∑ j ∈ F, π j : ℤ) : ℝ) - (π i : ℝ) = (q : ℝ) + (q : ℝ) := by
          exact_mod_cast hq
        push_cast at hqr ⊢
        linarith
      simp only [splitDisj, Set.mem_ofPred_eq, hval]
      rcases le_or_gt (m + q) π₀ with hle | hgt
      · left; exact_mod_cast hle
      · right; have : π₀ + 1 ≤ m + q := hgt; exact_mod_cast this
    have hy1_D : y1 ∈ splitDisj π π₀ := by
      rcases hplus_even with ⟨q, hq⟩
      have hval : ∑ j : Fin n, (π j : ℝ) * y1 j = ((m + q : ℤ) : ℝ) := by
        rw [hy1_sum, hm]
        have hqr : ((∑ j ∈ F, π j : ℤ) : ℝ) + (π i : ℝ) = (q : ℝ) + (q : ℝ) := by
          exact_mod_cast hq
        push_cast at hqr ⊢
        linarith
      simp only [splitDisj, Set.mem_ofPred_eq, hval]
      rcases le_or_gt (m + q) π₀ with hle | hgt
      · left; exact_mod_cast hle
      · right; have : π₀ + 1 ≤ m + q := hgt; exact_mod_cast this
    have havg : x = ((1 : ℝ) / 2) • y0 + ((1 : ℝ) / 2) • y1 := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp [y0, y1, hxi]
      · simp [y0, y1, Function.update_of_ne hji]; ring
    rw [havg]
    have hy0_mem : y0 ∈ convexHull ℝ (W0 n (k + 1) ∩ splitDisj π π₀) :=
      subset_convexHull ℝ _ ⟨hy0_W, hy0_D⟩
    have hy1_mem : y1 ∈ convexHull ℝ (W0 n (k + 1) ∩ splitDisj π π₀) :=
      subset_convexHull ℝ _ ⟨hy1_W, hy1_D⟩
    exact convex_convexHull ℝ _ hy0_mem hy1_mem (by norm_num) (by norm_num) (by norm_num)

lemma W0_subset_iter_split {n c : ℕ} (P : Relaxation01 n) (hW : W0 n c ⊆ P.polytope) :
    ∀ t ≤ c, W0 n (c - t) ⊆ iterClosure splitClosure t P.polytope
  | 0, _ => by simp only [iterClosure, Nat.sub_zero]; exact hW
  | t + 1, htc => by
    have hprev := W0_subset_iter_split P hW t (Nat.le_of_succ_le htc)
    have hstep : W0 n (c - (t + 1)) ⊆ splitClosure (W0 n (c - t)) := by
      have heq : c - (t + 1) + 1 = c - t := by omega
      simpa [heq] using (W0_step_split (n := n) (k := c - (t + 1)))
    exact hstep.trans (splitClosure_mono hprev)

/-- Lifting `W₀(k)` into the `x₀ = 1` slice of `ℝ^{n+1}` for cone-lift `LS_+` and `SC` inductions. -/
def W0Cone (n k : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {v | ∃ w ∈ W0 n k, v = Fin.cons 1 w}

lemma W0Cone_step_lsPlus {n k : ℕ} :
    W0Cone n k ⊆ lsPlusClosure (W0Cone n (k + 1)) := by
  classical
  rintro v ⟨w, hw, rfl⟩
  have hw_cube : w ∈ unitCube n := fun i => by
    rcases hw.1 i with h0 | hhalf | h1
    · rw [h0]; norm_num
    · rw [hhalf]; norm_num
    · rw [h1]; norm_num
  have hv_cube : Fin.cons 1 w ∈ unitCube (n + 1) := fun j =>
    Fin.cases (by simp) (fun i => by simpa using hw_cube i) j
  have hv_next : Fin.cons 1 w ∈ W0Cone n (k + 1) := ⟨w, W0_mono (Nat.le_succ k) hw, rfl⟩
  let x : Fin (n + 1) → ℝ := Fin.cons 1 w
  let Y : Matrix (Option (Fin (n + 1))) (Option (Fin (n + 1))) ℝ := fun a b =>
    match a, b with
    | none, none => 1
    | none, some j => x j
    | some i, none => x i
    | some i, some j => if i = j then x i else x i * x j
  have hY_psd : Y.PosSemidef := by
    let e : Option (Fin (n + 1)) → SubsetsLe (n + 1) 1
      | none => ⟨∅, by simp⟩
      | some i => ⟨{i}, by simp⟩
    have heq : Y = (momentMatrix (n + 1) 0 (fun S => ∏ i ∈ S, x i)).submatrix e e := by
      ext a b
      cases a <;> cases b <;> simp [Y, e, momentMatrix]
      rename_i i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [Finset.prod_pair hij, if_neg hij]
    rw [heq]
    exact posSemidef_submatrix_lift (momentMatrix_zero_posSemidef hv_cube) e
  have hY_sym : Y.IsSymm := ((posSemidef_iff_sum Y).mp hY_psd).1
  refine ⟨hv_next, Y, ⟨hv_cube, hY_sym, rfl, fun i => ⟨rfl, by simp [Y, x]⟩, ?_, ?_⟩, hY_psd⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · refine ⟨x, hv_next, fun j => ?_⟩
      by_cases hj : j = 0 <;> simp [Y, hj, x]
    · intro idx
      rcases hw.1 idx with h0 | hhalf | h1
      · refine ⟨x, hv_next, fun j => ?_⟩
        by_cases hj : j = idx.succ <;> simp [Y, hj, x, h0]
      · refine ⟨Fin.cons 1 (Function.update w idx 1),
          ⟨Function.update w idx 1, update_mem_W0 hw idx (Or.inr rfl), rfl⟩, fun j => ?_⟩
        refine Fin.cases ?_ ?_ j
        · simp [Y, x, hhalf, Ne.symm (Fin.succ_ne_zero idx)]
        · intro jdx
          by_cases hji : jdx = idx
          · subst hji; simp [Y, x, hhalf]
          · simp [Y, x, hji, Fin.succ_inj, mul_comm]
      · refine ⟨x, hv_next, fun j => ?_⟩
        by_cases hj : j = idx.succ <;> simp [Y, hj, x, h1]
  · intro i
    refine Fin.cases ?_ ?_ i
    · refine ⟨x, hv_next, fun j => ?_⟩
      by_cases hj : j = 0 <;> simp [Y, hj, x]
    · intro idx
      rcases hw.1 idx with h0 | hhalf | h1
      · refine ⟨x, hv_next, fun j => ?_⟩
        by_cases hj : j = idx.succ <;> simp [Y, hj, x, h0]
      · refine ⟨Fin.cons 1 (Function.update w idx 0),
          ⟨Function.update w idx 0, update_mem_W0 hw idx (Or.inl rfl), rfl⟩, fun j => ?_⟩
        refine Fin.cases ?_ ?_ j
        · simp [Y, x, hhalf, Ne.symm (Fin.succ_ne_zero idx)]
        · intro jdx
          by_cases hji : jdx = idx
          · subst hji; simp [Y, x, hhalf]
          · simp [Y, x, hji, Fin.succ_inj]; ring
      · refine ⟨x, hv_next, fun j => ?_⟩
        by_cases hj : j = idx.succ <;> simp [Y, hj, x, h1]

lemma W0Cone_subset_iter_lsPlus {n c : ℕ} (P : Relaxation01 n) (hW : W0 n c ⊆ P.polytope) :
    ∀ t ≤ c, W0Cone n (c - t) ⊆ iterClosure lsPlusClosure t P.coneLift.polytope
  | 0, _ => by
    rintro v ⟨w, hw, rfl⟩
    exact cons_one_mem_coneLift_polytope P (hW (by simpa using hw))
  | t + 1, htc => by
    have hprev := W0Cone_subset_iter_lsPlus P hW t (Nat.le_of_succ_le htc)
    have hstep : W0Cone n (c - (t + 1)) ⊆ lsPlusClosure (W0Cone n (c - t)) := by
      have heq : c - (t + 1) + 1 = c - t := by omega
      simpa [heq] using (W0Cone_step_lsPlus (n := n) (k := c - (t + 1)))
    exact hstep.trans (lsPlusClosure_mono hprev)

lemma W0Cone_step_split {n k : ℕ} :
    W0Cone n k ⊆ splitClosure (W0Cone n (k + 1)) := by
  classical
  rintro v ⟨w, hw, rfl⟩
  have hv_next : Fin.cons 1 w ∈ W0Cone n (k + 1) := ⟨w, W0_mono (Nat.le_succ k) hw, rfl⟩
  refine ⟨hv_next, ?_⟩
  simp only [Set.mem_iInter]
  intro π _ π₀
  let π' : Fin n → ℤ := fun i => π i.succ
  let π₀' : ℤ := π₀ - π 0
  have hmem_slice : w ∈ convexHull ℝ (W0 n (k + 1) ∩ splitDisj π' π₀') := by
    by_cases hπ' : π' = 0
    · refine subset_convexHull ℝ _ ⟨W0_mono (Nat.le_succ k) hw, ?_⟩
      simp only [splitDisj, Set.mem_ofPred_eq, hπ', Pi.zero_apply, Int.cast_zero, zero_mul,
        Finset.sum_const_zero]
      rcases le_or_gt (0 : ℤ) π₀' with hle | hgt
      · left; exact_mod_cast hle
      · right; have : π₀' + 1 ≤ 0 := hgt; exact_mod_cast this
    · have hwS := (W0_step_split (n := n) (k := k) hw).2
      simp only [Set.mem_iInter] at hwS
      exact hwS π' hπ' π₀'
  let f : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun u => Fin.cons (1 : ℝ) u
      linear :=
        { toFun := fun u => Fin.cons (0 : ℝ) u
          map_add' := fun a b => by
            funext j; refine Fin.cases (by simp) (fun i => by simp) j
          map_smul' := fun r a => by
            funext j; refine Fin.cases (by simp) (fun i => by simp) j }
      map_vadd' := fun a b => by
        funext j; refine Fin.cases (by simp) (fun i => by simp) j }
  have hmap := AffineMap.image_convexHull f (W0 n (k + 1) ∩ splitDisj π' π₀')
  have hsub : f '' (W0 n (k + 1) ∩ splitDisj π' π₀') ⊆ W0Cone n (k + 1) ∩ splitDisj π π₀ := by
    rintro _ ⟨u, ⟨huW, huD⟩, rfl⟩
    refine ⟨⟨u, huW, rfl⟩, ?_⟩
    simp only [splitDisj, Set.mem_setOf_eq, Fin.sum_univ_succ, f, AffineMap.coe_mk,
      Fin.cons_zero, mul_one, Fin.cons_succ] at huD ⊢
    simp only [π', π₀', Int.cast_sub] at huD
    rcases huD with hle | hge
    · left; linarith
    · right; linarith
  have hfw : Fin.cons 1 w ∈ f '' convexHull ℝ (W0 n (k + 1) ∩ splitDisj π' π₀') :=
    ⟨w, hmem_slice, rfl⟩
  rw [hmap] at hfw
  exact convexHull_mono hsub hfw

lemma W0Cone_subset_iter_split {n c : ℕ} (P : Relaxation01 n) (hW : W0 n c ⊆ P.polytope) :
    ∀ t ≤ c, W0Cone n (c - t) ⊆ iterClosure splitClosure t P.coneLift.polytope
  | 0, _ => by
    rintro v ⟨w, hw, rfl⟩
    exact cons_one_mem_coneLift_polytope P (hW (by simpa using hw))
  | t + 1, htc => by
    have hprev := W0Cone_subset_iter_split P hW t (Nat.le_of_succ_le htc)
    have hstep : W0Cone n (c - (t + 1)) ⊆ splitClosure (W0Cone n (c - t)) := by
      have heq : c - (t + 1) + 1 = c - t := by omega
      simpa [heq] using (W0Cone_step_split (n := n) (k := c - (t + 1)))
    exact hstep.trans (splitClosure_mono hprev)

/-- C10 (Lemma 2.1(b)): Unified `W₀(c)` six-hierarchy protection on `P` and `Q(P)`. -/
theorem lem_kraw_compress_b_proved {n c : ℕ} (P : Relaxation01 n)
    (_hn : 2 ≤ n) (_hc1 : 1 ≤ c) (_hcn : c ≤ n - 1)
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
  have hmonoP := thm_rank_monotonicity_proved P
  have hmonoQ := thm_rank_monotonicity_proved P.coneLift
  have hQI : P.coneLift.intHull = {(0 : Fin (n + 1) → ℝ)} := thm_cone_lift_int_hull_proved P hI
  have hne_cons : Fin.cons 1 (halfVec n) ≠ (0 : Fin (n + 1) → ℝ) := by
    intro h
    have := congrFun h 0
    simp at this
  have hP_lsPlus : ((c + 1 : ℕ) : ℕ∞) ≤ lsPlusRank P := by
    refine le_hierarchyRank_of_antitone_ne _ _
      (fun hst => iterClosure_antitone lsPlusClosure_subset P.polytope hst)
      (fun t => (thm_hierarchy_inclusions_proved P t).2.2.2.2.2.2.2.2.1) ?_
    intro heq
    have hmem : halfVec n ∈ iterClosure lsPlusClosure c P.polytope :=
      W0_subset_iter_lsPlus P hW c (le_refl c) halfVec_mem_W0
    rw [heq, hI] at hmem
    exact hmem
  have hP_sa : ((c + 1 : ℕ) : ℕ∞) ≤ saRank P := by
    refine le_hierarchyRank_of_antitone_ne _ _
      (fun hst => saSet_antitone P hst)
      (fun t => (thm_hierarchy_inclusions_proved P t).2.2.2.2.2.2.2.2.2.1) ?_
    intro heq
    have hmem : halfVec n ∈ saSet P c := halfVec_mem_saSet_of_W0 P hW
    rw [heq, hI] at hmem
    exact hmem
  have hP_split : ((c + 1 : ℕ) : ℕ∞) ≤ splitRank P := by
    refine le_hierarchyRank_of_antitone_ne _ _
      (fun hst => iterClosure_antitone splitClosure_subset P.polytope hst)
      (fun t => intHull_subset_iterClosure_split P t) ?_
    intro heq
    have hmem : halfVec n ∈ iterClosure splitClosure c P.polytope :=
      W0_subset_iter_split P hW c (le_refl c) halfVec_mem_W0
    rw [heq, hI] at hmem
    exact hmem
  have hQ_lsPlus : ((c + 1 : ℕ) : ℕ∞) ≤ lsPlusRank P.coneLift := by
    refine le_hierarchyRank_of_antitone_ne _ _
      (fun hst => iterClosure_antitone lsPlusClosure_subset P.coneLift.polytope hst)
      (fun t => (thm_hierarchy_inclusions_proved P.coneLift t).2.2.2.2.2.2.2.2.1) ?_
    intro heq
    have hmem : Fin.cons 1 (halfVec n) ∈ iterClosure lsPlusClosure c P.coneLift.polytope :=
      W0Cone_subset_iter_lsPlus P hW c (le_refl c) ⟨halfVec n, halfVec_mem_W0, rfl⟩
    rw [heq, hQI, Set.mem_singleton_iff] at hmem
    exact hne_cons hmem
  have hQ_sa : ((c + 1 : ℕ) : ℕ∞) ≤ saRank P.coneLift := by
    refine le_hierarchyRank_of_antitone_ne _ _
      (fun hst => saSet_antitone P.coneLift hst)
      (fun t => (thm_hierarchy_inclusions_proved P.coneLift t).2.2.2.2.2.2.2.2.2.1) ?_
    intro heq
    have hmem : Fin.cons 1 (halfVec n) ∈ saSet P.coneLift c :=
      cons_one_halfVec_mem_saSet_coneLift P hW
    rw [heq, hQI, Set.mem_singleton_iff] at hmem
    exact hne_cons hmem
  have hQ_split : ((c + 1 : ℕ) : ℕ∞) ≤ splitRank P.coneLift := by
    refine le_hierarchyRank_of_antitone_ne _ _
      (fun hst => iterClosure_antitone splitClosure_subset P.coneLift.polytope hst)
      (fun t => intHull_subset_iterClosure_split P.coneLift t) ?_
    intro heq
    have hmem : Fin.cons 1 (halfVec n) ∈ iterClosure splitClosure c P.coneLift.polytope :=
      W0Cone_subset_iter_split P hW c (le_refl c) ⟨halfVec n, halfVec_mem_W0, rfl⟩
    rw [heq, hQI, Set.mem_singleton_iff] at hmem
    exact hne_cons hmem
  exact ⟨hP_lsPlus, hP_sa,
    hP_sa.trans hmonoP.2.2.1,
    hP_sa.trans (hmonoP.2.2.1.trans hmonoP.2.1),
    hP_split,
    hP_split.trans hmonoP.1,
    hQ_lsPlus, hQ_sa,
    hQ_sa.trans hmonoQ.2.2.1,
    hQ_sa.trans (hmonoQ.2.2.1.trans hmonoQ.2.1),
    hQ_split,
    hQ_split.trans hmonoQ.1⟩

end Hierarchies.Proofs
