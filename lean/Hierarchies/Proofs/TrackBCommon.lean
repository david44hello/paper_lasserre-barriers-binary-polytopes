-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Hierarchies.Defs.PolytopeFamilies

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Shared Combinatorial and Hierarchy Helpers

Self-contained helpers for binary simplex convex hulls, closure monotonicity, integer-hull
containment, hierarchy inclusions, and rank bounds in `ℕ∞`.
-/

open scoped BigOperators Matrix

noncomputable section

namespace Hierarchies.Proofs.TrackBCommon

/-! ### Binary cardinality simplex convex hull -/

/-- The convex hull of `{z ∈ {0, 1}^n : ∑ z_i ≤ k}` equals `{z ∈ [0, 1]^n : ∑ z_i ≤ k}`. -/
lemma convexHull_binary_card_le (n k : ℕ) :
    convexHull ℝ {z : Fin n → ℝ | z ∈ binaryCube n ∧ ∑ i : Fin n, z i ≤ (k : ℝ)} =
      {z : Fin n → ℝ | z ∈ unitCube n ∧ ∑ i : Fin n, z i ≤ (k : ℝ)} := by
  set S : Set (Fin n → ℝ) := {z | z ∈ binaryCube n ∧ ∑ i : Fin n, z i ≤ (k : ℝ)}
  set T : Set (Fin n → ℝ) := {z | z ∈ unitCube n ∧ ∑ i : Fin n, z i ≤ (k : ℝ)}
  have hTconv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hx.1 i).1, (hy.1 i).1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hx.1 i).2, (hy.1 i).2]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      nlinarith [hx.2, hy.2]
  have hST : S ⊆ T := by
    intro z hz
    refine ⟨fun i => ?_, hz.2⟩
    rcases hz.1 i with h | h <;> simp [h]
  apply Set.Subset.antisymm (convexHull_min hST hTconv)
  intro z hz
  classical
  have hmain : ∀ m : ℕ, ∀ x : Fin n → ℝ, x ∈ T →
      (Finset.univ.filter fun i : Fin n => 0 < x i ∧ x i < 1).card = m →
      x ∈ convexHull ℝ S := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x hx hm
      set F : Finset (Fin n) := Finset.univ.filter fun i => 0 < x i ∧ x i < 1
      by_cases hF0 : F.card = 0
      · apply subset_convexHull ℝ S
        refine ⟨fun i => ?_, hx.2⟩
        have hnot : i ∉ F := by rw [Finset.card_eq_zero.mp hF0]; simp
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hnot
        rcases hnot with hle | hge
        · left; linarith [(hx.1 i).1]
        · right; linarith [(hx.1 i).2]
      · by_cases hF1 : F.card = 1
        · obtain ⟨i₀, hi₀F⟩ := Finset.card_eq_one.mp hF1
          have hi₀ : 0 < x i₀ ∧ x i₀ < 1 := by
            have : i₀ ∈ F := by rw [hi₀F]; simp
            simpa [F] using this
          have hother_int : ∀ j : Fin n, j ≠ i₀ → x j = 0 ∨ x j = 1 := by
            intro j hj
            have hnot : j ∉ F := by rw [hi₀F]; simpa using hj
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hnot
            rcases hnot with hle | hge
            · left; linarith [(hx.1 j).1]
            · right; linarith [(hx.1 j).2]
          have hsum_others_nat :
              ∑ j ∈ Finset.univ.erase i₀, x j =
                ((Finset.univ.erase i₀).filter (fun j => x j = 1)).card := by
            calc ∑ j ∈ Finset.univ.erase i₀, x j
                = ∑ j ∈ Finset.univ.erase i₀, if x j = 1 then (1 : ℝ) else 0 := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  rcases hother_int j (Finset.ne_of_mem_erase hj) with h | h <;> simp [h]
              _ = ((Finset.univ.erase i₀).filter (fun j => x j = 1)).card := by
                  simp [Finset.sum_boole]
          set M : ℕ := ((Finset.univ.erase i₀).filter (fun j => x j = 1)).card
          have hMk : M + 1 ≤ k := by
            have hsum_eq : ∑ j : Fin n, x j = x i₀ + (M : ℝ) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hsum_others_nat]
            have hlt : (M : ℝ) < (k : ℝ) := by linarith [hx.2, hi₀.1]
            have hlt' : M < k := by exact_mod_cast hlt
            omega
          let x0 : Fin n → ℝ := Function.update x i₀ 0
          let x1 : Fin n → ℝ := Function.update x i₀ 1
          have hx0S : x0 ∈ S := by
            refine ⟨fun j => ?_, ?_⟩
            · by_cases hj : j = i₀
              · rw [hj]; left; simp [x0]
              · simp only [x0, Function.update_of_ne hj]; exact hother_int j hj
            · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
              have heq : ∑ j ∈ Finset.univ.erase i₀, x0 j = (M : ℝ) := by
                rw [← hsum_others_nat]
                exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
              simp only [x0, Function.update_self, zero_add] at *
              rw [heq]
              have : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : M ≤ k)
              linarith
          have hx1S : x1 ∈ S := by
            refine ⟨fun j => ?_, ?_⟩
            · by_cases hj : j = i₀
              · rw [hj]; right; simp [x1]
              · simp only [x1, Function.update_of_ne hj]; exact hother_int j hj
            · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
              have heq : ∑ j ∈ Finset.univ.erase i₀, x1 j = (M : ℝ) := by
                rw [← hsum_others_nat]
                exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
              simp only [x1, Function.update_self] at *
              rw [heq]
              have : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hMk
              linarith
          have hcomb : x = (1 - x i₀) • x0 + (x i₀) • x1 := by
            ext j
            by_cases hj : j = i₀
            · rw [hj]; simp [x0, x1]
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x0, x1,
                Function.update_of_ne hj]
              ring
          rw [hcomb]
          exact convex_convexHull ℝ S (subset_convexHull ℝ S hx0S) (subset_convexHull ℝ S hx1S)
            (by linarith [hi₀.2]) (le_of_lt hi₀.1) (by ring)
        · have hF2 : 1 < F.card := by omega
          obtain ⟨i₁, hi₁F, i₂, hi₂F, hne⟩ := Finset.one_lt_card.mp hF2
          have hi₁ : 0 < x i₁ ∧ x i₁ < 1 := (Finset.mem_filter.mp hi₁F).2
          have hi₂ : 0 < x i₂ ∧ x i₂ < 1 := (Finset.mem_filter.mp hi₂F).2
          let δ₁ : ℝ := min (1 - x i₁) (x i₂)
          let δ₂ : ℝ := min (x i₁) (1 - x i₂)
          have hδ₁ : 0 < δ₁ := lt_min (by linarith [hi₁.2]) hi₂.1
          have hδ₂ : 0 < δ₂ := lt_min hi₁.1 (by linarith [hi₂.2])
          let xP : Fin n → ℝ := fun j =>
            if j = i₁ then x i₁ + δ₁ else if j = i₂ then x i₂ - δ₁ else x j
          let xM : Fin n → ℝ := fun j =>
            if j = i₁ then x i₁ - δ₂ else if j = i₂ then x i₂ + δ₂ else x j
          have hsumP : ∑ j : Fin n, xP j = ∑ j : Fin n, x j := by
            have h1 : ∀ j : Fin n, xP j = x j + (if j = i₁ then δ₁ else 0) +
                (if j = i₂ then -δ₁ else 0) := by
              intro j
              by_cases hj1 : j = i₁
              · rw [hj1]; simp [xP, hne]
              · by_cases hj2 : j = i₂
                · rw [hj2]; simp [xP, hne.symm]; ring
                · simp [xP, hj1, hj2]
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            ring
          have hsumM : ∑ j : Fin n, xM j = ∑ j : Fin n, x j := by
            have h1 : ∀ j : Fin n, xM j = x j + (if j = i₁ then -δ₂ else 0) +
                (if j = i₂ then δ₂ else 0) := by
              intro j
              by_cases hj1 : j = i₁
              · rw [hj1]; simp [xM, hne]; ring
              · by_cases hj2 : j = i₂
                · rw [hj2]; simp [xM, hne.symm]
                · simp [xM, hj1, hj2]
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            ring
          have hxPT : xP ∈ T := by
            refine ⟨fun j => ?_, by rw [hsumP]; exact hx.2⟩
            by_cases hj1 : j = i₁
            · rw [hj1]; simp only [xP, ite_true]
              exact ⟨by linarith [hi₁.1, hδ₁], by linarith [min_le_left (1 - x i₁) (x i₂)]⟩
            · by_cases hj2 : j = i₂
              · rw [hj2]; simp only [xP, hne.symm, ite_false, ite_true]
                exact ⟨by linarith [min_le_right (1 - x i₁) (x i₂)], by linarith [hi₂.2, hδ₁]⟩
              · simp only [xP, hj1, hj2, ite_false]; exact hx.1 j
          have hxMT : xM ∈ T := by
            refine ⟨fun j => ?_, by rw [hsumM]; exact hx.2⟩
            by_cases hj1 : j = i₁
            · rw [hj1]; simp only [xM, ite_true]
              exact ⟨by linarith [min_le_left (x i₁) (1 - x i₂)], by linarith [hi₁.2, hδ₂]⟩
            · by_cases hj2 : j = i₂
              · rw [hj2]; simp only [xM, hne.symm, ite_false, ite_true]
                exact ⟨by linarith [hi₂.1, hδ₂], by linarith [min_le_right (x i₁) (1 - x i₂)]⟩
              · simp only [xM, hj1, hj2, ite_false]; exact hx.1 j
          have hFP_sub : (Finset.univ.filter fun j => 0 < xP j ∧ xP j < 1) ⊂ F := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun j hj => ?_, ?_⟩
            · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              by_cases hj1 : j = i₁
              · rw [hj1]; exact hi₁
              · by_cases hj2 : j = i₂
                · rw [hj2]; exact hi₂
                · simpa [xP, hj1, hj2] using hj
            · intro heq
              rcases min_cases (1 - x i₁) (x i₂) with ⟨hmin, _⟩ | ⟨hmin, _⟩
              · have : i₁ ∈ Finset.univ.filter fun j => 0 < xP j ∧ xP j < 1 := by rw [heq]; exact hi₁F
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, xP, ite_true] at this
                linarith [this.2, hmin]
              · have : i₂ ∈ Finset.univ.filter fun j => 0 < xP j ∧ xP j < 1 := by rw [heq]; exact hi₂F
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, xP, hne.symm, ite_false, ite_true] at this
                linarith [this.1, hmin]
          have hFM_sub : (Finset.univ.filter fun j => 0 < xM j ∧ xM j < 1) ⊂ F := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun j hj => ?_, ?_⟩
            · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              by_cases hj1 : j = i₁
              · rw [hj1]; exact hi₁
              · by_cases hj2 : j = i₂
                · rw [hj2]; exact hi₂
                · simpa [xM, hj1, hj2] using hj
            · intro heq
              rcases min_cases (x i₁) (1 - x i₂) with ⟨hmin, _⟩ | ⟨hmin, _⟩
              · have : i₁ ∈ Finset.univ.filter fun j => 0 < xM j ∧ xM j < 1 := by rw [heq]; exact hi₁F
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, xM, ite_true] at this
                linarith [this.1, hmin]
              · have : i₂ ∈ Finset.univ.filter fun j => 0 < xM j ∧ xM j < 1 := by rw [heq]; exact hi₂F
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, xM, hne.symm, ite_false, ite_true] at this
                linarith [this.2, hmin]
          have hxP_mem : xP ∈ convexHull ℝ S :=
            ih _ (hm ▸ Finset.card_lt_card hFP_sub) xP hxPT rfl
          have hxM_mem : xM ∈ convexHull ℝ S :=
            ih _ (hm ▸ Finset.card_lt_card hFM_sub) xM hxMT rfl
          have hden : 0 < δ₁ + δ₂ := by linarith
          have hcomb : x = (δ₂ / (δ₁ + δ₂)) • xP + (δ₁ / (δ₁ + δ₂)) • xM := by
            ext j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hj1 : j = i₁
            · rw [hj1]; simp only [xP, xM, ite_true]; field_simp; ring
            · by_cases hj2 : j = i₂
              · rw [hj2]; simp only [xP, xM, hne.symm, ite_false, ite_true]; field_simp; ring
              · simp only [xP, xM, hj1, hj2, ite_false]; field_simp; ring
          rw [hcomb]
          exact convex_convexHull ℝ S hxP_mem hxM_mem
            (div_nonneg (le_of_lt hδ₂) (le_of_lt hden))
            (div_nonneg (le_of_lt hδ₁) (le_of_lt hden))
            (by field_simp; ring)
  exact hmain _ z hz rfl

/-! ### Convexity, monotonicity, and basic closure properties -/

lemma polytope_convex {n : ℕ} (P : Relaxation01 n) : Convex ℝ P.polytope := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ⟨?_, ?_⟩, fun g hg => ?_, fun h hh => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [(hx.1 i).1, (hy.1 i).1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [(hx.1 i).2, (hy.1 i).2]
  · simp only [AffineIneq.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hx.2.1 g hg; have h2 := hy.2.1 g hg
    simp only [AffineIneq.eval] at h1 h2
    have hlin : ∑ i, g.a i * (a * x i + b * y i) =
        a * (∑ i, g.a i * x i) + b * (∑ i, g.a i * y i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hlin]
    have hmul1 : 0 ≤ a * (g.d - ∑ i, g.a i * x i) := mul_nonneg ha h1
    have hmul2 : 0 ≤ b * (g.d - ∑ i, g.a i * y i) := mul_nonneg hb h2
    have hid : g.d - (a * ∑ i, g.a i * x i + b * ∑ i, g.a i * y i) =
        a * (g.d - ∑ i, g.a i * x i) + b * (g.d - ∑ i, g.a i * y i) := by
      calc g.d - (a * ∑ i, g.a i * x i + b * ∑ i, g.a i * y i)
          = (a + b) * g.d - (a * ∑ i, g.a i * x i + b * ∑ i, g.a i * y i) := by rw [hab, one_mul]
        _ = a * (g.d - ∑ i, g.a i * x i) + b * (g.d - ∑ i, g.a i * y i) := by ring
    linarith
  · simp only [AffineIneq.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hx.2.2 h hh; have h2 := hy.2.2 h hh
    simp only [AffineIneq.eval] at h1 h2
    have hlin : ∑ i, h.a i * (a * x i + b * y i) =
        a * (∑ i, h.a i * x i) + b * (∑ i, h.a i * y i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hlin]
    calc h.d - (a * ∑ i, h.a i * x i + b * ∑ i, h.a i * y i)
        = (a + b) * h.d - (a * ∑ i, h.a i * x i + b * ∑ i, h.a i * y i) := by rw [hab, one_mul]
      _ = a * (h.d - ∑ i, h.a i * x i) + b * (h.d - ∑ i, h.a i * y i) := by ring
      _ = 0 := by rw [h1, h2]; ring

lemma cgClosure_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q) :
    cgClosure P ⊆ cgClosure Q :=
  fun _ ⟨hxP, hxCG⟩ => ⟨hPQ hxP, fun c b hb => hxCG c b fun y hy => hb y (hPQ hy)⟩

lemma splitClosure_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q) :
    splitClosure P ⊆ splitClosure Q := by
  intro x ⟨hxP, hxSC⟩
  refine ⟨hPQ hxP, ?_⟩
  simp only [Set.mem_iInter] at hxSC ⊢
  intro π hπ π₀
  exact convexHull_mono (Set.inter_subset_inter_left _ hPQ) (hxSC π hπ π₀)

lemma bccClosure_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q) :
    bccClosure P ⊆ bccClosure Q := by
  intro x ⟨hxP, hxB⟩
  refine ⟨hPQ hxP, ?_⟩
  simp only [Set.mem_iInter] at hxB ⊢
  intro i
  exact convexHull_mono
    (Set.union_subset_union (Set.inter_subset_inter_left _ hPQ) (Set.inter_subset_inter_left _ hPQ))
    (hxB i)

lemma lsClosure_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q) :
    lsClosure P ⊆ lsClosure Q := by
  intro x ⟨hxP, Y, hY⟩
  refine ⟨hPQ hxP, Y, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, ?_, ?_⟩
  · intro i; obtain ⟨y, hyP, hy⟩ := hY.2.2.2.2.1 i; exact ⟨y, hPQ hyP, hy⟩
  · intro i; obtain ⟨z, hzP, hz⟩ := hY.2.2.2.2.2 i; exact ⟨z, hPQ hzP, hz⟩

lemma lsPlusClosure_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q) :
    lsPlusClosure P ⊆ lsPlusClosure Q := by
  intro x ⟨hxP, Y, hY, hpsd⟩
  refine ⟨hPQ hxP, Y, ⟨hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, ?_, ?_⟩, hpsd⟩
  · intro i; obtain ⟨y, hyP, hy⟩ := hY.2.2.2.2.1 i; exact ⟨y, hPQ hyP, hy⟩
  · intro i; obtain ⟨z, hzP, hz⟩ := hY.2.2.2.2.2 i; exact ⟨z, hPQ hzP, hz⟩

lemma iterClosure_mono {n : ℕ} {H : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    (hmono : ∀ ⦃A B⦄, A ⊆ B → H A ⊆ H B) {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q) :
    ∀ t : ℕ, iterClosure H t P ⊆ iterClosure H t Q
  | 0 => hPQ
  | t + 1 => hmono (iterClosure_mono hmono hPQ t)

lemma iterClosure_antitone {n : ℕ} {H : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    (hsub : ∀ A, H A ⊆ A) (P : Set (Fin n → ℝ)) :
    ∀ {s t : ℕ}, s ≤ t → iterClosure H t P ⊆ iterClosure H s P := by
  intro s t hst
  induction hst with
  | refl => exact subset_rfl
  | step _ ih => exact (hsub _).trans ih

lemma iterClosure_subset_iterClosure {n : ℕ} {H₁ H₂ : Set (Fin n → ℝ) → Set (Fin n → ℝ)}
    (h12 : ∀ A, H₁ A ⊆ H₂ A) (hmono2 : ∀ ⦃A B⦄, A ⊆ B → H₂ A ⊆ H₂ B)
    (P : Set (Fin n → ℝ)) :
    ∀ t : ℕ, iterClosure H₁ t P ⊆ iterClosure H₂ t P
  | 0 => subset_rfl
  | t + 1 => (h12 _).trans (hmono2 (iterClosure_subset_iterClosure h12 hmono2 P t))

/-! ### Pairwise inclusions among the seven hierarchies -/

lemma splitClosure_subset_cgClosure {n : ℕ} (P : Set (Fin n → ℝ)) :
    splitClosure P ⊆ cgClosure P := by
  intro x ⟨hxP, hxSC⟩
  refine ⟨hxP, fun c b hb => ?_⟩
  by_cases hc : c = 0
  · subst hc
    have h0b : ((0 : ℤ) : ℝ) ≤ b := by simpa using hb x hxP
    have h0fl : (0 : ℤ) ≤ ⌊b⌋ := Int.le_floor.mpr h0b
    simpa using (show (0 : ℝ) ≤ (⌊b⌋ : ℝ) by exact_mod_cast h0fl)
  · simp only [Set.mem_iInter] at hxSC
    have hmem := hxSC c hc ⌊b⌋
    have hhalf : P ∩ splitDisj c ⌊b⌋ ⊆ {y | ∑ i, (c i : ℝ) * y i ≤ (⌊b⌋ : ℝ)} := by
      intro y ⟨hyP, hyd⟩
      rcases hyd with hle | hge
      · exact hle
      · have hyb : ∑ i, (c i : ℝ) * y i ≤ b := hb y hyP
        have hfl : b < (⌊b⌋ : ℝ) + 1 := Int.lt_floor_add_one b
        linarith
    have hconv : Convex ℝ {y : Fin n → ℝ | ∑ i, (c i : ℝ) * y i ≤ (⌊b⌋ : ℝ)} := by
      intro u hu v hv a d ha hd had
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
      have hlin : ∑ i, (c i : ℝ) * (a * u i + d * v i) =
          a * (∑ i, (c i : ℝ) * u i) + d * (∑ i, (c i : ℝ) * v i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hlin]
      have h1 : a * (∑ i, (c i : ℝ) * u i) ≤ a * (⌊b⌋ : ℝ) := mul_le_mul_of_nonneg_left hu ha
      have h2 : d * (∑ i, (c i : ℝ) * v i) ≤ d * (⌊b⌋ : ℝ) := mul_le_mul_of_nonneg_left hv hd
      have h3 : a * (⌊b⌋ : ℝ) + d * (⌊b⌋ : ℝ) = (⌊b⌋ : ℝ) := by rw [← add_mul, had, one_mul]
      linarith
    exact convexHull_min hhalf hconv hmem

lemma lsPlusClosure_subset_lsClosure {n : ℕ} (P : Set (Fin n → ℝ)) :
    lsPlusClosure P ⊆ lsClosure P :=
  fun _ ⟨hxP, Y, hY, _⟩ => ⟨hxP, Y, hY⟩

lemma lsClosure_subset_bccClosure {n : ℕ} (P : Set (Fin n → ℝ)) :
    lsClosure P ⊆ bccClosure P := by
  intro x ⟨hxP, Y, hY⟩
  refine ⟨hxP, ?_⟩
  simp only [Set.mem_iInter]
  intro i
  obtain ⟨hcube, hsymm, _, hdiag, hcol1, hcol0⟩ := hY
  obtain ⟨y, hyP, hy⟩ := hcol1 i
  obtain ⟨z, hzP, hz⟩ := hcol0 i
  have hx01 := hcube i
  by_cases hxi0 : x i = 0
  · exact subset_convexHull ℝ _ (Or.inl ⟨hxP, hxi0⟩)
  · by_cases hxi1 : x i = 1
    · exact subset_convexHull ℝ _ (Or.inr ⟨hxP, hxi1⟩)
    · have hyi : y i = 1 := by
        have h := hy i
        rw [(hdiag i).2] at h
        have hmul : x i * (y i - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h1
        · exact absurd h0 hxi0
        · linarith
      have hzi : z i = 0 := by
        have h := hz i
        have hsym0 : Y (some i) none = Y none (some i) := by
          have := hsymm.apply (some i) none
          exact this.symm
        rw [hsym0, (hdiag i).1, (hdiag i).2] at h
        have hne : 1 - x i ≠ 0 := sub_ne_zero.mpr (Ne.symm hxi1)
        rcases mul_eq_zero.mp (show (1 - x i) * z i = 0 by linarith) with h0 | h1
        · exact absurd h0 hne
        · exact h1
      have hcomb : x = (x i) • y + (1 - x i) • z := by
        ext j
        have hsymj : Y (some j) none = Y none (some j) := (hsymm.apply (some j) none).symm
        have h1 := hy j
        have h2 := hz j
        rw [hsymj, (hdiag j).1] at h2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [hcomb]
      exact convex_convexHull ℝ ((P ∩ {w | w i = 0}) ∪ (P ∩ {w | w i = 1}))
        (subset_convexHull ℝ _ (Or.inr ⟨hyP, hyi⟩))
        (subset_convexHull ℝ _ (Or.inl ⟨hzP, hzi⟩))
        hx01.1 (by linarith [hx01.2]) (by ring)

lemma saSet_antitone {n : ℕ} (P : Relaxation01 n) {s t : ℕ} (hst : s ≤ t) :
    saSet P t ⊆ saSet P s := by
  rintro x ⟨y, hy0, hy1, hi, he⟩
  exact ⟨y, hy0, hy1,
    fun g hg I J hdisj hcard => hi g hg I J hdisj (hcard.trans hst),
    fun h hh I J hdisj hcard => he h hh I J hdisj (hcard.trans hst)⟩

lemma lasSet_antitone {n : ℕ} (P : Relaxation01 n) {s t : ℕ} (hst : s ≤ t) :
    lasSet P t ⊆ lasSet P s := by
  rintro x ⟨y, hy0, hy1, hM, hi, he⟩
  let emb1 : SubsetsLe n (s + 1) → SubsetsLe n (t + 1) :=
    fun I => ⟨I.val, I.property.trans (Nat.add_le_add_right hst 1)⟩
  let emb0 : SubsetsLe n s → SubsetsLe n t :=
    fun I => ⟨I.val, I.property.trans hst⟩
  refine ⟨y, hy0, hy1, ?_, fun g hg => ?_, fun h hh => ?_⟩
  · have : momentMatrix n s y = (momentMatrix n t y).submatrix emb1 emb1 := by ext I J; rfl
    rw [this]; exact hM.submatrix emb1
  · have : localizingMatrix s g y = (localizingMatrix t g y).submatrix emb0 emb0 := by ext I J; rfl
    rw [this]; exact (hi g hg).submatrix emb0
  · ext I J
    exact congr_fun (congr_fun (he h hh) (emb0 I)) (emb0 J)

lemma boxLower_mem_allIneqs {n : ℕ} (P : Relaxation01 n) (i : Fin n) :
    AffineIneq.boxLower i ∈ P.allIneqs := by
  simp only [Relaxation01.allIneqs, AffineIneq.boxIneqs, List.mem_append, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
  left; exact ⟨i, Or.inl rfl⟩

lemma boxUpper_mem_allIneqs {n : ℕ} (P : Relaxation01 n) (i : Fin n) :
    AffineIneq.boxUpper i ∈ P.allIneqs := by
  simp only [Relaxation01.allIneqs, AffineIneq.boxIneqs, List.mem_append, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
  left; exact ⟨i, Or.inr rfl⟩

lemma saSet_zero_subset {n : ℕ} (P : Relaxation01 n) : saSet P 0 ⊆ P.polytope := by
  rintro x ⟨y, hy0, hy1, hi, he⟩
  have heval_eq : ∀ g : AffineIneq n, saExpr g y ∅ ∅ = g.eval x := by
    intro g
    simp only [saExpr, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
      one_mul, Finset.empty_union, hy0, mul_one, hy1, AffineIneq.eval]
  refine ⟨fun i => ⟨?_, ?_⟩, fun g hg => ?_, fun h hh => ?_⟩
  · have h := hi (AffineIneq.boxLower i) (boxLower_mem_allIneqs P i) ∅ ∅ (Finset.disjoint_empty_left _) (by simp)
    rw [heval_eq] at h
    simpa [AffineIneq.eval, AffineIneq.boxLower] using h
  · have h := hi (AffineIneq.boxUpper i) (boxUpper_mem_allIneqs P i) ∅ ∅ (Finset.disjoint_empty_left _) (by simp)
    rw [heval_eq] at h
    simp only [AffineIneq.eval, AffineIneq.boxUpper, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    linarith
  · have h := hi g (List.mem_append_right _ hg) ∅ ∅ (Finset.disjoint_empty_left _) (by simp)
    rwa [heval_eq] at h
  · have h := he h hh ∅ ∅ (Finset.disjoint_empty_left _) (by simp)
    rwa [heval_eq] at h

lemma lasSet_zero_subset {n : ℕ} (P : Relaxation01 n) : lasSet P 0 ⊆ P.polytope := by
  rintro x ⟨y, hy0, hy1, _, hi, he⟩
  let z0 : SubsetsLe n 0 := ⟨∅, le_rfl⟩
  have hdiag : ∀ g : AffineIneq n, localizingMatrix 0 g y z0 z0 = g.eval x := by
    intro g
    simp [localizingMatrix, z0, hy0, hy1, AffineIneq.eval]
  refine ⟨fun i => ⟨?_, ?_⟩, fun g hg => ?_, fun h hh => ?_⟩
  · have h : 0 ≤ localizingMatrix 0 (AffineIneq.boxLower i) y z0 z0 :=
      (hi (AffineIneq.boxLower i) (boxLower_mem_allIneqs P i)).diag_nonneg
    rw [hdiag] at h
    simpa [AffineIneq.eval, AffineIneq.boxLower] using h
  · have h : 0 ≤ localizingMatrix 0 (AffineIneq.boxUpper i) y z0 z0 :=
      (hi (AffineIneq.boxUpper i) (boxUpper_mem_allIneqs P i)).diag_nonneg
    rw [hdiag] at h
    simp only [AffineIneq.eval, AffineIneq.boxUpper, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    linarith
  · have h : 0 ≤ localizingMatrix 0 g y z0 z0 :=
      (hi g (List.mem_append_right _ hg)).diag_nonneg
    rwa [hdiag] at h
  · have h := congr_fun (congr_fun (he h hh) z0) z0
    simpa [hdiag] using h

private lemma saExpr_cond_one {n : ℕ} (y : Finset (Fin n) → ℝ) (i : Fin n) (c : ℝ)
    (g : AffineIneq n) (I J : Finset (Fin n)) :
    saExpr g (fun S => y (S ∪ {i}) / c) I J =
      if i ∈ J then 0 else saExpr g y (I ∪ {i}) J / c := by
  classical
  let yP : Finset (Fin n) → ℝ := fun S => y (S ∪ {i}) / c
  change saExpr g yP I J = _
  split_ifs with hiJ
  · unfold saExpr
    have hpart : J.powerset = (J.erase i).powerset ∪ ((J.erase i).powerset.image (insert i)) := by
      ext K
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hKJ
        by_cases hiK : i ∈ K
        · right; exact ⟨K.erase i, Finset.erase_subset_erase i hKJ, Finset.insert_erase hiK⟩
        · left; exact Finset.subset_erase.mpr ⟨hKJ, hiK⟩
      · rintro (h | ⟨K', hK', rfl⟩)
        · exact h.trans (Finset.erase_subset i J)
        · exact Finset.insert_subset hiJ (hK'.trans (Finset.erase_subset i J))
    have hdisjP : Disjoint (J.erase i).powerset ((J.erase i).powerset.image (insert i)) := by
      rw [Finset.disjoint_left]
      intro K hK1 hK2
      simp only [Finset.mem_powerset, Finset.mem_image] at hK1 hK2
      obtain ⟨K', _, rfl⟩ := hK2
      exact (Finset.notMem_erase i J) (hK1 (Finset.mem_insert_self i K'))
    have hinjP : Set.InjOn (insert i) ((J.erase i).powerset : Set (Finset (Fin n))) := by
      intro A hA B hB hab
      have hiA : i ∉ A := fun h => Finset.notMem_erase i J ((Finset.mem_powerset.mp hA) h)
      have hiB : i ∉ B := fun h => Finset.notMem_erase i J ((Finset.mem_powerset.mp hB) h)
      have := congr_arg (fun S => S.erase i) hab
      simpa [Finset.erase_insert hiA, Finset.erase_insert hiB] using this
    rw [hpart, Finset.sum_union hdisjP, Finset.sum_image hinjP, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun K hK => ?_
    have hiK : i ∉ K := fun h => Finset.notMem_erase i J ((Finset.mem_powerset.mp hK) h)
    have hcard_ins : (insert i K).card = K.card + 1 := Finset.card_insert_of_notMem hiK
    have heq1 : yP (I ∪ insert i K) = yP (I ∪ K) := by
      simp only [yP]; congr 2; ext a; simp [or_left_comm]
    have heq2 : ∀ s, yP (I ∪ insert i K ∪ {s}) = yP (I ∪ K ∪ {s}) := by
      intro s; simp only [yP]; congr 2; ext a; simp [or_left_comm]
    simp only [hcard_ins, heq1, heq2, pow_succ]
    ring
  · unfold saExpr
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun K _ => ?_
    have h1 : I ∪ K ∪ {i} = I ∪ {i} ∪ K := by ext a; simp [or_assoc, or_comm]
    have h2 : ∀ s, I ∪ K ∪ {s} ∪ {i} = I ∪ {i} ∪ K ∪ {s} := by
      intro s; ext a; simp [or_assoc, or_comm, or_left_comm]
    simp only [yP, h1, h2]
    have : ∑ s : Fin n, g.a s * (y (I ∪ {i} ∪ K ∪ {s}) / c) =
        (∑ s : Fin n, g.a s * y (I ∪ {i} ∪ K ∪ {s})) / c := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [this]; ring

private lemma saExpr_cond_zero {n : ℕ} (y : Finset (Fin n) → ℝ) (i : Fin n) (c : ℝ)
    (g : AffineIneq n) (I J : Finset (Fin n)) :
    saExpr g (fun S => (y S - y (S ∪ {i})) / c) I J =
      if i ∈ I then 0 else saExpr g y I (J ∪ {i}) / c := by
  classical
  let yM : Finset (Fin n) → ℝ := fun S => (y S - y (S ∪ {i})) / c
  change saExpr g yM I J = _
  split_ifs with hiI
  · unfold saExpr
    refine Finset.sum_eq_zero fun K _ => ?_
    have h1 : yM (I ∪ K) = 0 := by
      have hsub : I ∪ K ∪ {i} = I ∪ K := by
        ext a; simp only [Finset.mem_union, Finset.mem_singleton]
        exact ⟨fun h => h.elim id (fun ha => Or.inl (ha ▸ hiI)), Or.inl⟩
      simp only [yM, hsub, sub_self, zero_div]
    have h2 : ∀ s, yM (I ∪ K ∪ {s}) = 0 := by
      intro s
      have hsub : I ∪ K ∪ {s} ∪ {i} = I ∪ K ∪ {s} := by
        ext a; simp only [Finset.mem_union, Finset.mem_singleton]
        exact ⟨fun h => h.elim id (fun ha => Or.inl (Or.inl (ha ▸ hiI))), Or.inl⟩
      simp only [yM, hsub, sub_self, zero_div]
    simp only [h1, h2, mul_zero, Finset.sum_const_zero, sub_self]
  · by_cases hiJ : i ∈ J
    · have hJu : J ∪ {i} = J := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hiJ)
      rw [hJu]
      have hpart : J.powerset = (J.erase i).powerset ∪ ((J.erase i).powerset.image (insert i)) := by
        ext K
        simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hKJ
          by_cases hiK : i ∈ K
          · right; exact ⟨K.erase i, Finset.erase_subset_erase i hKJ, Finset.insert_erase hiK⟩
          · left; exact Finset.subset_erase.mpr ⟨hKJ, hiK⟩
        · rintro (h1 | ⟨K', hK', rfl⟩)
          · exact h1.trans (Finset.erase_subset i J)
          · exact Finset.insert_subset hiJ (hK'.trans (Finset.erase_subset i J))
      have hdisjP : Disjoint (J.erase i).powerset ((J.erase i).powerset.image (insert i)) := by
        rw [Finset.disjoint_left]
        intro K hK1 hK2
        simp only [Finset.mem_powerset, Finset.mem_image] at hK1 hK2
        obtain ⟨K', _, rfl⟩ := hK2
        exact (Finset.notMem_erase i J) (hK1 (Finset.mem_insert_self i K'))
      have hinjP : Set.InjOn (insert i) ((J.erase i).powerset : Set (Finset (Fin n))) := by
        intro A hA B hB hab
        have hiA : i ∉ A := fun h1 => Finset.notMem_erase i J ((Finset.mem_powerset.mp hA) h1)
        have hiB : i ∉ B := fun h1 => Finset.notMem_erase i J ((Finset.mem_powerset.mp hB) h1)
        have := congr_arg (fun S => S.erase i) hab
        simpa [Finset.erase_insert hiA, Finset.erase_insert hiB] using this
      unfold saExpr
      rw [hpart, Finset.sum_union hdisjP, Finset.sum_image hinjP,
        Finset.sum_union hdisjP, Finset.sum_image hinjP,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun K hK => ?_
      have hiK : i ∉ K := fun h1 => Finset.notMem_erase i J ((Finset.mem_powerset.mp hK) h1)
      have hcard_ins : (insert i K).card = K.card + 1 := Finset.card_insert_of_notMem hiK
      have h0a : yM (I ∪ insert i K) = 0 := by
        have : I ∪ insert i K ∪ {i} = I ∪ insert i K := by ext a; simp [or_left_comm]
        simp [yM, this]
      have h0b : ∀ s, yM (I ∪ insert i K ∪ {s}) = 0 := by
        intro s
        have : I ∪ insert i K ∪ {s} ∪ {i} = I ∪ insert i K ∪ {s} := by ext a; simp [or_left_comm]
        simp [yM, this]
      have he1 : I ∪ K ∪ {i} = I ∪ insert i K := by ext a; simp [or_left_comm]
      have he2 : ∀ s, I ∪ K ∪ {s} ∪ {i} = I ∪ insert i K ∪ {s} := by intro s; ext a; simp [or_left_comm]
      simp only [h0a, h0b, mul_zero, Finset.sum_const_zero, sub_self, add_zero,
        hcard_ins, pow_succ, yM, he1, he2]
      have : ∑ s : Fin n, g.a s * ((y (I ∪ K ∪ {s}) - y (I ∪ insert i K ∪ {s})) / c) =
          (∑ s : Fin n, g.a s * y (I ∪ K ∪ {s}) -
           ∑ s : Fin n, g.a s * y (I ∪ insert i K ∪ {s})) / c := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [this]; ring
    · have hpart : (J ∪ {i}).powerset = J.powerset ∪ (J.powerset.image (insert i)) := by
        ext K
        simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hKJ
          by_cases hiK : i ∈ K
          · right; refine ⟨K.erase i, ?_, Finset.insert_erase hiK⟩
            intro a ha
            have ha' := hKJ (Finset.erase_subset i K ha)
            rcases Finset.mem_union.mp ha' with h1 | h2
            · exact h1
            · exact absurd (Finset.mem_singleton.mp h2) (Finset.ne_of_mem_erase ha)
          · left
            intro a ha
            rcases Finset.mem_union.mp (hKJ ha) with h1 | h2
            · exact h1
            · exact absurd (Finset.mem_singleton.mp h2 ▸ ha) hiK
        · rintro (h1 | ⟨K', hK', rfl⟩)
          · exact h1.trans Finset.subset_union_left
          · exact Finset.insert_subset (Finset.mem_union_right J (Finset.mem_singleton_self i))
              (hK'.trans Finset.subset_union_left)
      have hdisjP : Disjoint J.powerset (J.powerset.image (insert i)) := by
        rw [Finset.disjoint_left]
        intro K hK1 hK2
        simp only [Finset.mem_powerset, Finset.mem_image] at hK1 hK2
        obtain ⟨K', _, rfl⟩ := hK2
        exact hiJ (hK1 (Finset.mem_insert_self i K'))
      have hinjP : Set.InjOn (insert i) (J.powerset : Set (Finset (Fin n))) := by
        intro A hA B hB hab
        have hiA : i ∉ A := fun h1 => hiJ ((Finset.mem_powerset.mp hA) h1)
        have hiB : i ∉ B := fun h1 => hiJ ((Finset.mem_powerset.mp hB) h1)
        have := congr_arg (fun S => S.erase i) hab
        simpa [Finset.erase_insert hiA, Finset.erase_insert hiB] using this
      unfold saExpr
      rw [hpart, Finset.sum_union hdisjP, Finset.sum_image hinjP,
        ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun K hK => ?_
      have hiK : i ∉ K := fun h1 => hiJ ((Finset.mem_powerset.mp hK) h1)
      have hcard_ins : (insert i K).card = K.card + 1 := Finset.card_insert_of_notMem hiK
      have he1 : I ∪ K ∪ {i} = I ∪ insert i K := by ext a; simp [or_left_comm]
      have he2 : ∀ s, I ∪ K ∪ {s} ∪ {i} = I ∪ insert i K ∪ {s} := by intro s; ext a; simp [or_left_comm]
      simp only [yM, hcard_ins, pow_succ, he1, he2]
      have : ∑ s : Fin n, g.a s * ((y (I ∪ K ∪ {s}) - y (I ∪ insert i K ∪ {s})) / c) =
          (∑ s : Fin n, g.a s * y (I ∪ K ∪ {s}) -
           ∑ s : Fin n, g.a s * y (I ∪ insert i K ∪ {s})) / c := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [this]; ring

/-- `SA_t(P) ⊆ N^(t)(P)` for all `t ≥ 0`. -/
lemma saSet_subset_lsClosure {n : ℕ} (P : Relaxation01 n) :
    ∀ t : ℕ, saSet P t ⊆ iterClosure lsClosure t P.polytope := by
  intro t
  induction t with
  | zero => exact saSet_zero_subset P
  | succ t ih =>
    intro x hx
    have hx_t : x ∈ iterClosure lsClosure t P.polytope := ih (saSet_antitone P (Nat.le_succ t) hx)
    obtain ⟨y, hy0, hy1, hi, he⟩ := hx
    have hcube : x ∈ unitCube n := (saSet_zero_subset P (saSet_antitone P (Nat.zero_le _) ⟨y, hy0, hy1, hi, he⟩)).1
    let Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ := fun a b =>
      match a, b with
      | none, none => 1
      | none, some i => x i
      | some i, none => x i
      | some i, some j => y ({i} ∪ {j})
    have hYsymm : Y.IsSymm := by
      ext a b
      rw [Matrix.transpose_apply]
      cases a <;> cases b <;> simp [Y, Finset.pair_comm]
    refine ⟨hx_t, Y, hcube, hYsymm, rfl, fun i => ⟨rfl, by simp [Y, hy1]⟩, ?_, ?_⟩
    · intro i
      by_cases hxi : x i = 0
      · refine ⟨x, hx_t, fun j => ?_⟩
        simp only [Y, hxi, zero_mul]
        have hlo := hi (AffineIneq.boxLower j) (boxLower_mem_allIneqs P j) {i} ∅
          (Finset.disjoint_empty_right _) (by simp)
        have hhi := hi (AffineIneq.boxUpper j) (boxUpper_mem_allIneqs P j) {i} ∅
          (Finset.disjoint_empty_right _) (by simp)
        simp only [saExpr, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
          pow_zero, one_mul, Finset.union_empty, AffineIneq.boxLower, AffineIneq.boxUpper,
          zero_mul, zero_sub, ite_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, neg_neg] at hlo hhi
        rw [hy1 i, hxi] at hhi
        rw [Finset.union_comm]
        linarith
      · have hxi_pos : 0 < x i := lt_of_le_of_ne (hcube i).1 (Ne.symm hxi)
        let yP : Finset (Fin n) → ℝ := fun S => y (S ∪ {i}) / x i
        let u : Fin n → ℝ := fun j => y ({j} ∪ {i}) / x i
        have hu_sa : u ∈ saSet P t := by
          refine ⟨yP, by simp [yP, hy1 i, hxi], fun j => rfl, ?_, ?_⟩
          · intro g hg I J hdisj hcard
            rw [saExpr_cond_one]
            split_ifs with hiJ
            · exact le_rfl
            · refine div_nonneg (hi g hg (I ∪ {i}) J ?_ ?_) (le_of_lt hxi_pos)
              · exact Finset.disjoint_union_left.mpr ⟨hdisj, Finset.disjoint_singleton_left.mpr hiJ⟩
              · have hle := Finset.card_union_le I {i}; simp only [Finset.card_singleton] at hle; omega
          · intro h hh I J hdisj hcard
            rw [saExpr_cond_one]
            split_ifs with hiJ
            · rfl
            · have hle := Finset.card_union_le I {i}; simp only [Finset.card_singleton] at hle
              rw [he h hh (I ∪ {i}) J
                (Finset.disjoint_union_left.mpr ⟨hdisj, Finset.disjoint_singleton_left.mpr hiJ⟩)
                (by omega), zero_div]
        refine ⟨u, ih hu_sa, fun j => ?_⟩
        simp only [Y, u]
        field_simp
    · intro i
      by_cases hxi : x i = 1
      · refine ⟨x, hx_t, fun j => ?_⟩
        simp only [Y, hxi, sub_self, zero_mul]
        have hlo := hi (AffineIneq.boxLower j) (boxLower_mem_allIneqs P j) ∅ {i}
          (Finset.disjoint_empty_left _) (by simp)
        have hhi := hi (AffineIneq.boxUpper j) (boxUpper_mem_allIneqs P j) ∅ {i}
          (Finset.disjoint_empty_left _) (by simp)
        have hpow : ({i} : Finset (Fin n)).powerset = {∅, {i}} := by
          ext K; simp only [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert,
            Finset.mem_singleton]
        simp only [saExpr, hpow, Finset.sum_pair (Finset.empty_ne_singleton i),
          Finset.card_empty, Finset.card_singleton, pow_zero, pow_one, one_mul, neg_one_mul,
          Finset.empty_union, AffineIneq.boxLower, AffineIneq.boxUpper, zero_mul, zero_sub,
          ite_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_neg] at hlo hhi
        rw [hy1 j] at hlo
        rw [hy0, hy1 i, hy1 j, hxi] at hhi
        rw [Finset.union_comm]
        linarith
      · have hxi_pos : 0 < 1 - x i := sub_pos.mpr (lt_of_le_of_ne (hcube i).2 hxi)
        let yM : Finset (Fin n) → ℝ := fun S => (y S - y (S ∪ {i})) / (1 - x i)
        let v : Fin n → ℝ := fun j => (x j - y ({j} ∪ {i})) / (1 - x i)
        have hv_sa : v ∈ saSet P t := by
          refine ⟨yM, by simp only [yM, Finset.empty_union, hy0, hy1 i, div_self (ne_of_gt hxi_pos)],
            fun j => by simp only [yM, v, hy1 j], ?_, ?_⟩
          · intro g hg I J hdisj hcard
            rw [saExpr_cond_zero]
            split_ifs with hiI
            · exact le_rfl
            · refine div_nonneg (hi g hg I (J ∪ {i}) ?_ ?_) (le_of_lt hxi_pos)
              · exact Finset.disjoint_union_right.mpr ⟨hdisj, Finset.disjoint_singleton_right.mpr hiI⟩
              · have hle := Finset.card_union_le J {i}; simp only [Finset.card_singleton] at hle; omega
          · intro h hh I J hdisj hcard
            rw [saExpr_cond_zero]
            split_ifs with hiI
            · rfl
            · have hle := Finset.card_union_le J {i}; simp only [Finset.card_singleton] at hle
              rw [he h hh I (J ∪ {i})
                (Finset.disjoint_union_right.mpr ⟨hdisj, Finset.disjoint_singleton_right.mpr hiI⟩)
                (by omega), zero_div]
        refine ⟨v, ih hv_sa, fun j => ?_⟩
        simp only [Y, v]
        have hne : 1 - x i ≠ 0 := ne_of_gt hxi_pos
        field_simp

/-- Nullspace property of real PSD matrices: if `vᵀ M v = 0` and `M ⪰ 0`, then `M *ᵥ v = 0`. -/
lemma psd_mulVec_eq_zero_of_quad_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {v : ι → ℝ} (hv : v ⬝ᵥ M.mulVec v = 0) :
    M.mulVec v = 0 := by
  ext i
  by_contra hne
  let e : ι → ℝ := Pi.single i 1
  have hquad : ∀ t : ℝ, 0 ≤ (v + t • e) ⬝ᵥ M.mulVec (v + t • e) := fun t => by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (v + t • e)
  have hexp : ∀ t : ℝ, (v + t • e) ⬝ᵥ M.mulVec (v + t • e) =
      2 * t * (M.mulVec v i) + t ^ 2 * (M i i) := by
    intro t
    have hsym : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM.1
    have heMv : e ⬝ᵥ M.mulVec v = M.mulVec v i := by
      simp [e, dotProduct, Pi.single_apply]
    have hvMe : v ⬝ᵥ M.mulVec e = M.mulVec v i := by
      calc v ⬝ᵥ M.mulVec e = (Mᵀ.mulVec v) ⬝ᵥ e := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = M.mulVec v ⬝ᵥ e := by rw [hsym]
        _ = e ⬝ᵥ M.mulVec v := dotProduct_comm _ _
        _ = M.mulVec v i := heMv
    have heMe : e ⬝ᵥ M.mulVec e = M i i := by
      simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hv, hvMe, heMv, heMe]
    ring
  have hMii : 0 ≤ M i i := hM.diag_nonneg
  let t0 : ℝ := -(M.mulVec v i) / (M i i + 1)
  have hden : 0 < M i i + 1 := by linarith
  have hneg := hquad t0
  rw [hexp t0] at hneg
  have hsq_pos : 0 < (M.mulVec v i) ^ 2 := sq_pos_of_ne_zero (by simpa using hne)
  have hval : 2 * t0 * (M.mulVec v i) + t0 ^ 2 * (M i i) =
      -((M.mulVec v i) ^ 2) * (M i i + 2) / (M i i + 1) ^ 2 := by
    simp only [t0]; field_simp; ring
  rw [hval] at hneg
  have hnum_pos : 0 < (M.mulVec v i) ^ 2 * (M i i + 2) := mul_pos hsq_pos (by linarith)
  have hden_pos : 0 < (M i i + 1) ^ 2 := sq_pos_of_pos hden
  have hlt : -((M.mulVec v i) ^ 2) * (M i i + 2) / (M i i + 1) ^ 2 < 0 := by
    rw [neg_mul, neg_div]
    exact neg_lt_zero.mpr (div_pos hnum_pos hden_pos)
  linarith

/-- `Las_t(P) ⊆ N_+^(t)(P)` for all `t ≥ 0`. -/
lemma lasSet_subset_lsPlusClosure {n : ℕ} (P : Relaxation01 n) :
    ∀ t : ℕ, lasSet P t ⊆ iterClosure lsPlusClosure t P.polytope := by
  intro t
  induction t with
  | zero => exact lasSet_zero_subset P
  | succ t ih =>
    intro x hx
    have hx_t : x ∈ iterClosure lsPlusClosure t P.polytope :=
      ih (lasSet_antitone P (Nat.le_succ t) hx)
    obtain ⟨y, hy0, hy1, hM, hi, he⟩ := hx
    have hcube : x ∈ unitCube n := (lasSet_zero_subset P (lasSet_antitone P (Nat.zero_le _)
      ⟨y, hy0, hy1, hM, hi, he⟩)).1
    let emb : Option (Fin n) → SubsetsLe n (t + 2)
      | none => ⟨∅, by simp⟩
      | some i => ⟨{i}, by simp⟩
    let Y : Matrix (Option (Fin n)) (Option (Fin n)) ℝ := (momentMatrix n (t + 1) y).submatrix emb emb
    have hYpsd : Y.PosSemidef := hM.submatrix emb
    have hYsymm : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hYpsd.1
    refine ⟨hx_t, Y, ⟨hcube, hYsymm, by simp [Y, momentMatrix, emb, hy0],
      fun i => ⟨by simp [Y, momentMatrix, emb, hy1], by simp [Y, momentMatrix, emb, hy1]⟩,
      ?_, ?_⟩, hYpsd⟩
    · intro i
      by_cases hxi : x i = 0
      · refine ⟨x, hx_t, fun j => ?_⟩
        simp only [hxi, zero_mul]
        have hzero := psd_mulVec_eq_zero_of_quad_eq_zero hYpsd (v := Pi.single (some i) 1) (by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply, Y, momentMatrix, emb, hy1, hxi])
        have hj := congr_fun hzero (some j)
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hj
      · have hxi_pos : 0 < x i := lt_of_le_of_ne (hcube i).1 (Ne.symm hxi)
        let yP : Finset (Fin n) → ℝ := fun S => y (S ∪ {i}) / x i
        let u : Fin n → ℝ := fun j => y ({j} ∪ {i}) / x i
        have hu_las : u ∈ lasSet P t := by
          let embM : SubsetsLe n (t + 1) → SubsetsLe n (t + 2) := fun I =>
            ⟨I.val ∪ {i}, by have h := Finset.card_union_le I.val {i}; simp only [Finset.card_singleton] at h; omega⟩
          let embL : SubsetsLe n t → SubsetsLe n (t + 1) := fun I =>
            ⟨I.val ∪ {i}, by have h := Finset.card_union_le I.val {i}; simp only [Finset.card_singleton] at h; omega⟩
          refine ⟨yP, by simp only [yP, Finset.empty_union, hy1 i, div_self hxi], fun j => rfl, ?_, ?_, ?_⟩
          · have hMeq : momentMatrix n t yP =
                (x i)⁻¹ • (momentMatrix n (t + 1) y).submatrix embM embM := by
              ext I J
              simp only [momentMatrix, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
                yP, embM, div_eq_inv_mul]
              congr 2; ext a; simp [or_assoc, or_comm, or_left_comm]
            rw [hMeq]
            exact (hM.submatrix embM).smul (inv_nonneg.mpr (le_of_lt hxi_pos))
          · intro g hg
            have hLeq : localizingMatrix t g yP =
                (x i)⁻¹ • (localizingMatrix (t + 1) g y).submatrix embL embL := by
              ext I J
              simp only [localizingMatrix, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
                yP, embL, div_eq_inv_mul]
              have h1 : I.val ∪ J.val ∪ {i} = (I.val ∪ {i}) ∪ (J.val ∪ {i}) := by
                ext a; simp [or_assoc, or_comm, or_left_comm]
              have h2 : ∀ s, I.val ∪ J.val ∪ {s} ∪ {i} = (I.val ∪ {i}) ∪ (J.val ∪ {i}) ∪ {s} := by
                intro s; ext a; simp [or_assoc, or_comm, or_left_comm]
              simp only [h1, h2]
              rw [mul_sub, Finset.mul_sum]
              congr 1; ring
              refine Finset.sum_congr rfl fun s _ => by ring
            rw [hLeq]
            exact ((hi g hg).submatrix embL).smul (inv_nonneg.mpr (le_of_lt hxi_pos))
          · intro h hh
            ext I J
            have h1 : I.val ∪ J.val ∪ {i} = (I.val ∪ {i}) ∪ (J.val ∪ {i}) := by
              ext a; simp [or_assoc, or_comm, or_left_comm]
            have h2 : ∀ s, I.val ∪ J.val ∪ {s} ∪ {i} = (I.val ∪ {i}) ∪ (J.val ∪ {i}) ∪ {s} := by
              intro s; ext a; simp [or_assoc, or_comm, or_left_comm]
            have h0 := congr_fun (congr_fun (he h hh) (embL I)) (embL J)
            simp only [localizingMatrix, Matrix.zero_apply, yP, embL] at h0 ⊢
            simp only [h1, h2]
            have : ∑ s : Fin n, h.a s * (y (I.val ∪ {i} ∪ (J.val ∪ {i}) ∪ {s}) / x i) =
                (∑ s : Fin n, h.a s * y (I.val ∪ {i} ∪ (J.val ∪ {i}) ∪ {s})) / x i := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s _ => by ring
            rw [this]
            have : h.d * (y (I.val ∪ {i} ∪ (J.val ∪ {i})) / x i) -
                (∑ s : Fin n, h.a s * y (I.val ∪ {i} ∪ (J.val ∪ {i}) ∪ {s})) / x i =
                (h.d * y (I.val ∪ {i} ∪ (J.val ∪ {i})) -
                 ∑ s : Fin n, h.a s * y (I.val ∪ {i} ∪ (J.val ∪ {i}) ∪ {s})) / x i := by ring
            rw [this, h0, zero_div]
        refine ⟨u, ih hu_las, fun j => ?_⟩
        simp only [Y, Matrix.submatrix_apply, momentMatrix, emb, u]
        field_simp
    · intro i
      by_cases hxi : x i = 1
      · refine ⟨x, hx_t, fun j => ?_⟩
        simp only [hxi, sub_self, zero_mul]
        let v0 : Option (Fin n) → ℝ := fun a =>
          if a = none then 1 else if a = some i then -1 else 0
        have hquad0 : v0 ⬝ᵥ Y.mulVec v0 = 0 := by
          have hvY : ∀ a, Y.mulVec v0 a = Y a none - Y a (some i) := by
            intro a
            simp only [Matrix.mulVec, dotProduct, v0, Fintype.sum_option]
            simp [Finset.sum_ite_eq']; ring
          simp only [dotProduct, v0, Fintype.sum_option, hvY]
          simp [Finset.sum_ite_eq', Y, momentMatrix, emb, hy0, hy1, hxi]
        have hzero := psd_mulVec_eq_zero_of_quad_eq_zero hYpsd hquad0
        have hj := congr_fun hzero (some j)
        simp only [Matrix.mulVec, dotProduct, v0, Fintype.sum_option, Pi.zero_apply] at hj
        have hj' : Y (some j) none + -Y (some j) (some i) = 0 := by simpa [Finset.sum_ite_eq'] using hj
        linarith
      · have hxi_pos : 0 < 1 - x i := sub_pos.mpr (lt_of_le_of_ne (hcube i).2 hxi)
        let yM : Finset (Fin n) → ℝ := fun S => (y S - y (S ∪ {i})) / (1 - x i)
        let u : Fin n → ℝ := fun j => (x j - y ({j} ∪ {i})) / (1 - x i)
        have hu_las : u ∈ lasSet P t := by
          let L : ∀ k : ℕ, Matrix (SubsetsLe n k) (SubsetsLe n (k + 1)) ℝ := fun k I K =>
            (if K.val = I.val then (1 : ℝ) else 0) - (if K.val = I.val ∪ {i} then (1 : ℝ) else 0)
          have hcong : ∀ (k : ℕ) (f : Finset (Fin n) → ℝ) (I J : SubsetsLe n k),
              ((L k) * (Matrix.of fun A B : SubsetsLe n (k + 1) => f (A.val ∪ B.val)) * (L k)ᵀ) I J =
                f (I.val ∪ J.val) - f (I.val ∪ J.val ∪ {i}) := by
            intro k f I J
            let I0 : SubsetsLe n (k + 1) := ⟨I.val, Nat.le_succ_of_le I.property⟩
            let I1 : SubsetsLe n (k + 1) :=
              ⟨I.val ∪ {i}, by have h := Finset.card_union_le I.val {i}; simp only [Finset.card_singleton] at h; omega⟩
            let J0 : SubsetsLe n (k + 1) := ⟨J.val, Nat.le_succ_of_le J.property⟩
            let J1 : SubsetsLe n (k + 1) :=
              ⟨J.val ∪ {i}, by have h := Finset.card_union_le J.val {i}; simp only [Finset.card_singleton] at h; omega⟩
            have hLM : ∀ (B : SubsetsLe n (k + 1)),
                ((L k) * (Matrix.of fun A B : SubsetsLe n (k + 1) => f (A.val ∪ B.val))) I B =
                  f (I0.val ∪ B.val) - f (I1.val ∪ B.val) := by
              intro B
              rw [Matrix.mul_apply]
              simp only [L, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
              have hA : ∑ x : SubsetsLe n (k + 1), (if x.val = I.val then f (x.val ∪ B.val) else 0) =
                  f (I0.val ∪ B.val) := by
                rw [Finset.sum_eq_single I0]
                · simp [I0]
                · intro x _ hx; simp [show x.val ≠ I.val from fun h => hx (Subtype.ext h)]
                · intro h; exact absurd (Finset.mem_univ I0) h
              have hB : ∑ x : SubsetsLe n (k + 1), (if x.val = I.val ∪ {i} then f (x.val ∪ B.val) else 0) =
                  f (I1.val ∪ B.val) := by
                rw [Finset.sum_eq_single I1]
                · simp [I1]
                · intro x _ hx; exact if_neg (fun h => hx (Subtype.ext h))
                · intro h; exact absurd (Finset.mem_univ I1) h
              rw [hA, hB]
            rw [Matrix.mul_apply]
            simp_rw [Matrix.transpose_apply, hLM]
            simp only [L, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
            have hC : ∑ x : SubsetsLe n (k + 1), (if x.val = J.val then f (I0.val ∪ x.val) - f (I1.val ∪ x.val) else 0) =
                f (I0.val ∪ J0.val) - f (I1.val ∪ J0.val) := by
              rw [Finset.sum_eq_single J0]
              · simp [J0]
              · intro x _ hx; exact if_neg (fun h => hx (Subtype.ext h))
              · intro h; exact absurd (Finset.mem_univ J0) h
            have hD : ∑ x : SubsetsLe n (k + 1), (if x.val = J.val ∪ {i} then f (I0.val ∪ x.val) - f (I1.val ∪ x.val) else 0) =
                f (I0.val ∪ J1.val) - f (I1.val ∪ J1.val) := by
              rw [Finset.sum_eq_single J1]
              · simp [J1]
              · intro x _ hx; exact if_neg (fun h => hx (Subtype.ext h))
              · intro h; exact absurd (Finset.mem_univ J1) h
            rw [hC, hD]
            have h1 : I1.val ∪ J0.val = I.val ∪ J.val ∪ {i} := by ext a; simp [I1, J0, or_assoc, or_comm, or_left_comm]
            have h2 : I0.val ∪ J1.val = I.val ∪ J.val ∪ {i} := by ext a; simp [I0, J1, or_assoc, or_comm, or_left_comm]
            have h3 : I1.val ∪ J1.val = I.val ∪ J.val ∪ {i} := by ext a; simp [I1, J1, or_assoc, or_comm, or_left_comm]
            simp only [h1, h2, h3, I0, J0]; ring
          refine ⟨yM, by simp only [yM, Finset.empty_union, hy0, hy1 i, div_self (ne_of_gt hxi_pos)],
            fun j => by simp only [yM, u, hy1 j], ?_, ?_, ?_⟩
          · have hMeq : momentMatrix n t yM =
                (1 - x i)⁻¹ • ((L (t + 1)) * momentMatrix n (t + 1) y * (L (t + 1))ᵀ) := by
              ext I J
              have hmat : momentMatrix n (t + 1) y = Matrix.of (fun A B : SubsetsLe n (t + 2) => y (A.val ∪ B.val)) := rfl
              rw [hmat]
              simp only [Matrix.smul_apply, smul_eq_mul, hcong (t + 1) y I J, momentMatrix, yM,
                div_eq_inv_mul]
            rw [hMeq]
            have hpsdC : ((L (t + 1)) * momentMatrix n (t + 1) y * (L (t + 1))ᵀ).PosSemidef := by
              simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
                hM.mul_mul_conjTranspose_same (L (t + 1))
            exact hpsdC.smul (inv_nonneg.mpr (le_of_lt hxi_pos))
          · intro g hg
            let fg : Finset (Fin n) → ℝ := fun S => g.d * y S - ∑ s : Fin n, g.a s * y (S ∪ {s})
            have hLeq : localizingMatrix t g yM =
                (1 - x i)⁻¹ • ((L t) * localizingMatrix (t + 1) g y * (L t)ᵀ) := by
              ext I J
              have hmat : localizingMatrix (t + 1) g y = Matrix.of (fun A B : SubsetsLe n (t + 1) => fg (A.val ∪ B.val)) := rfl
              rw [hmat]
              simp only [Matrix.smul_apply, smul_eq_mul, hcong t fg I J, localizingMatrix, yM, fg]
              have h1 : ∀ s, I.val ∪ J.val ∪ {s} ∪ {i} = I.val ∪ J.val ∪ {i} ∪ {s} := by
                intro s; ext a; simp [or_assoc, or_comm, or_left_comm]
              simp only [h1]
              have : ∑ s : Fin n, g.a s * ((y (I.val ∪ J.val ∪ {s}) - y (I.val ∪ J.val ∪ {i} ∪ {s})) / (1 - x i)) =
                  (1 - x i)⁻¹ * (∑ s : Fin n, g.a s * y (I.val ∪ J.val ∪ {s}) -
                    ∑ s : Fin n, g.a s * y (I.val ∪ J.val ∪ {i} ∪ {s})) := by
                rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => by ring
              rw [this]; ring
            rw [hLeq]
            have hpsdC : ((L t) * localizingMatrix (t + 1) g y * (L t)ᵀ).PosSemidef := by
              simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
                (hi g hg).mul_mul_conjTranspose_same (L t)
            exact hpsdC.smul (inv_nonneg.mpr (le_of_lt hxi_pos))
          · intro h hh
            let fh : Finset (Fin n) → ℝ := fun S => h.d * y S - ∑ s : Fin n, h.a s * y (S ∪ {s})
            have hLeq : localizingMatrix t h yM =
                (1 - x i)⁻¹ • ((L t) * localizingMatrix (t + 1) h y * (L t)ᵀ) := by
              ext I J
              have hmat : localizingMatrix (t + 1) h y = Matrix.of (fun A B : SubsetsLe n (t + 1) => fh (A.val ∪ B.val)) := rfl
              rw [hmat]
              simp only [Matrix.smul_apply, smul_eq_mul, hcong t fh I J, localizingMatrix, yM, fh]
              have h1 : ∀ s, I.val ∪ J.val ∪ {s} ∪ {i} = I.val ∪ J.val ∪ {i} ∪ {s} := by
                intro s; ext a; simp [or_assoc, or_comm, or_left_comm]
              simp only [h1]
              have : ∑ s : Fin n, h.a s * ((y (I.val ∪ J.val ∪ {s}) - y (I.val ∪ J.val ∪ {i} ∪ {s})) / (1 - x i)) =
                  (1 - x i)⁻¹ * (∑ s : Fin n, h.a s * y (I.val ∪ J.val ∪ {s}) -
                    ∑ s : Fin n, h.a s * y (I.val ∪ J.val ∪ {i} ∪ {s})) := by
                rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => by ring
              rw [this]; ring
            rw [hLeq, he h hh, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
        refine ⟨u, ih hu_las, fun j => ?_⟩
        simp only [Y, Matrix.submatrix_apply, momentMatrix, emb, u, Finset.union_empty, hy1 j]
        have hne : 1 - x i ≠ 0 := ne_of_gt hxi_pos
        field_simp

/-! ### Integer hull containment in all seven hierarchies -/

lemma intHull_subset_lasSet {n : ℕ} (P : Relaxation01 n) (r : ℕ) :
    P.intHull ⊆ lasSet P r := by
  intro x hx
  rw [Relaxation01.intHull, convexHull_eq] at hx
  obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hx
  let y : Finset (Fin n) → ℝ := fun A => ∑ k ∈ t, w k * ∏ i ∈ A, z k i
  have hbin_mul : ∀ k ∈ t, ∀ A B : Finset (Fin n),
      (∏ i ∈ A, z k i) * (∏ i ∈ B, z k i) = ∏ i ∈ A ∪ B, z k i := by
    intro k hk A B
    have hzk := (hz k hk).2
    have hsq : ∀ i : Fin n, z k i * z k i = z k i := fun i => by
      rcases hzk i with h | h <;> simp [h]
    rw [← Finset.prod_union_inter]
    have hinter : (∏ i ∈ A ∩ B, z k i) * (∏ i ∈ A ∩ B, z k i) = ∏ i ∈ A ∩ B, z k i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hsq i
    calc (∏ i ∈ A ∪ B, z k i) * (∏ i ∈ A ∩ B, z k i)
        = (∏ i ∈ (A ∪ B) \ (A ∩ B), z k i) * (∏ i ∈ A ∩ B, z k i) * (∏ i ∈ A ∩ B, z k i) := by
          rw [Finset.prod_sdiff Finset.inter_subset_union]
      _ = (∏ i ∈ (A ∪ B) \ (A ∩ B), z k i) * ((∏ i ∈ A ∩ B, z k i) * (∏ i ∈ A ∩ B, z k i)) := by
          ring
      _ = (∏ i ∈ (A ∪ B) \ (A ∩ B), z k i) * (∏ i ∈ A ∩ B, z k i) := by rw [hinter]
      _ = ∏ i ∈ A ∪ B, z k i := Finset.prod_sdiff Finset.inter_subset_union
  have hloc_entry : ∀ (g : AffineIneq n) (I J : SubsetsLe n r),
      localizingMatrix r g y I J =
        ∑ k ∈ t, w k * g.eval (z k) * (∏ i ∈ I.val, z k i) * (∏ i ∈ J.val, z k i) := by
    intro g I J
    simp only [localizingMatrix, y, AffineIneq.eval]
    rw [Finset.mul_sum]
    have h2 : ∑ s : Fin n, g.a s * ∑ k ∈ t, w k * ∏ i ∈ I.val ∪ J.val ∪ {s}, z k i =
        ∑ k ∈ t, w k * (∑ s : Fin n, g.a s * z k s) * (∏ i ∈ I.val ∪ J.val, z k i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs : ∏ i ∈ I.val ∪ J.val ∪ {s}, z k i = (∏ i ∈ I.val ∪ J.val, z k i) * z k s := by
        simpa using (hbin_mul k hk (I.val ∪ J.val) {s}).symm
      rw [hs]; ring
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← hbin_mul k hk I.val J.val]; ring
  refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
  · simp [y, hw1]
  · intro i; simp [y, Finset.centerMass, hw1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext I J; simp [momentMatrix, Finset.union_comm], fun v => ?_⟩
    have hquad : star v ⬝ᵥ (momentMatrix n r y).mulVec v =
        ∑ k ∈ t, w k * (∑ I : SubsetsLe n (r + 1), v I * ∏ i ∈ I.val, z k i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, momentMatrix, y]
      trans ∑ k ∈ t, ∑ I : SubsetsLe n (r + 1), ∑ J : SubsetsLe n (r + 1),
          w k * (v I * ∏ i ∈ I.val, z k i) * (v J * ∏ i ∈ J.val, z k i)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun J _ => ?_
        rw [← hbin_mul k hk I.val J.val]; ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => by ring
    rw [hquad]
    exact Finset.sum_nonneg fun k hk => mul_nonneg (hw0 k hk) (sq_nonneg _)
  · intro g hg
    have hg_nonneg : ∀ k ∈ t, 0 ≤ g.eval (z k) := by
      intro k hk
      simp only [Relaxation01.allIneqs, List.mem_append] at hg
      rcases hg with hbox | hineq
      · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false] at hbox
        obtain ⟨i, rfl | rfl⟩ := hbox
        · simp [AffineIneq.eval, AffineIneq.boxLower, ((hz k hk).1.1 i).1]
        · simp [AffineIneq.eval, AffineIneq.boxUpper]; linarith [((hz k hk).1.1 i).2]
      · exact (hz k hk).1.2.1 g hineq
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext I J; simp [localizingMatrix, Finset.union_comm], fun v => ?_⟩
    have hquad : star v ⬝ᵥ (localizingMatrix r g y).mulVec v =
        ∑ k ∈ t, w k * g.eval (z k) * (∑ I : SubsetsLe n r, v I * ∏ i ∈ I.val, z k i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, hloc_entry]
      trans ∑ k ∈ t, ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
          w k * g.eval (z k) * (v I * ∏ i ∈ I.val, z k i) * (v J * ∏ i ∈ J.val, z k i)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J _ => by ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => by ring
    rw [hquad]
    exact Finset.sum_nonneg fun k hk =>
      mul_nonneg (mul_nonneg (hw0 k hk) (hg_nonneg k hk)) (sq_nonneg _)
  · intro h hh
    ext I J
    rw [hloc_entry]
    exact Finset.sum_eq_zero fun k hk => by rw [(hz k hk).1.2.2 h hh]; ring

lemma intHull_subset_saSet {n : ℕ} (P : Relaxation01 n) (t : ℕ) :
    P.intHull ⊆ saSet P t := by
  intro x hx
  rw [Relaxation01.intHull, convexHull_eq] at hx
  obtain ⟨ι, s, w, z, hw0, hw1, hz, rfl⟩ := hx
  let y : Finset (Fin n) → ℝ := fun A => ∑ k ∈ s, w k * ∏ i ∈ A, z k i
  have hbin_mul : ∀ k ∈ s, ∀ A B : Finset (Fin n),
      (∏ i ∈ A, z k i) * (∏ i ∈ B, z k i) = ∏ i ∈ A ∪ B, z k i := by
    intro k hk A B
    have hzk := (hz k hk).2
    have hsq : ∀ i : Fin n, z k i * z k i = z k i := fun i => by
      rcases hzk i with h | h <;> simp [h]
    rw [← Finset.prod_union_inter]
    have hinter : (∏ i ∈ A ∩ B, z k i) * (∏ i ∈ A ∩ B, z k i) = ∏ i ∈ A ∩ B, z k i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hsq i
    calc (∏ i ∈ A ∪ B, z k i) * (∏ i ∈ A ∩ B, z k i)
        = (∏ i ∈ (A ∪ B) \ (A ∩ B), z k i) * (∏ i ∈ A ∩ B, z k i) * (∏ i ∈ A ∩ B, z k i) := by
          rw [Finset.prod_sdiff Finset.inter_subset_union]
      _ = (∏ i ∈ (A ∪ B) \ (A ∩ B), z k i) * ((∏ i ∈ A ∩ B, z k i) * (∏ i ∈ A ∩ B, z k i)) := by
          ring
      _ = (∏ i ∈ (A ∪ B) \ (A ∩ B), z k i) * (∏ i ∈ A ∩ B, z k i) := by rw [hinter]
      _ = ∏ i ∈ A ∪ B, z k i := Finset.prod_sdiff Finset.inter_subset_union
  have hsa_eval : ∀ (g : AffineIneq n) (I J : Finset (Fin n)),
      saExpr g y I J = ∑ k ∈ s, w k * (∏ i ∈ I, z k i) * (∏ j ∈ J, (1 - z k j)) * g.eval (z k) := by
    intro g I J
    unfold saExpr
    have hinner : ∀ K ∈ J.powerset,
        g.d * y (I ∪ K) - ∑ r : Fin n, g.a r * y (I ∪ K ∪ {r}) =
          ∑ k ∈ s, w k * (∏ i ∈ I, z k i) * (∏ j ∈ K, z k j) * g.eval (z k) := by
      intro K _
      simp only [y, AffineIneq.eval]
      rw [Finset.mul_sum]
      have h2 : ∑ r : Fin n, g.a r * ∑ k ∈ s, w k * ∏ i ∈ I ∪ K ∪ {r}, z k i =
          ∑ k ∈ s, w k * (∑ r : Fin n, g.a r * z k r) * (∏ i ∈ I ∪ K, z k i) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hr : ∏ i ∈ I ∪ K ∪ {r}, z k i = (∏ i ∈ I ∪ K, z k i) * z k r := by
          simpa using (hbin_mul k hk (I ∪ K) {r}).symm
        rw [hr]; ring
      rw [h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← hbin_mul k hk I K]; ring
    calc ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * (g.d * y (I ∪ K) - ∑ r, g.a r * y (I ∪ K ∪ {r}))
        = ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
            ∑ k ∈ s, w k * (∏ i ∈ I, z k i) * (∏ j ∈ K, z k j) * g.eval (z k) :=
          Finset.sum_congr rfl fun K hK => by rw [hinner K hK]
      _ = ∑ k ∈ s, w k * (∏ i ∈ I, z k i) *
            (∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * ∏ j ∈ K, z k j) * g.eval (z k) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun K _ => by ring
      _ = ∑ k ∈ s, w k * (∏ i ∈ I, z k i) * (∏ j ∈ J, (1 - z k j)) * g.eval (z k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hprod : ∏ j ∈ J, (1 - z k j) = ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * ∏ j ∈ K, z k j := by
            have h1 := Finset.prod_add (fun j => -z k j) (fun _ : Fin n => (1 : ℝ)) J
            have hsub_eq : ∏ j ∈ J, (1 - z k j) = ∏ j ∈ J, (-z k j + 1) :=
              Finset.prod_congr rfl fun j _ => by ring
            rw [hsub_eq, h1]
            refine Finset.sum_congr rfl fun K _ => ?_
            simp [Finset.prod_neg]
          rw [hprod]
  refine ⟨y, by simp [y, hw1],
    fun i => by simp [y, Finset.centerMass, hw1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul],
    ?_, ?_⟩
  · intro g hg I J _ _
    rw [hsa_eval]
    refine Finset.sum_nonneg fun k hk => ?_
    have h1 : 0 ≤ ∏ i ∈ I, z k i := Finset.prod_nonneg fun i _ => ((hz k hk).1.1 i).1
    have h2 : 0 ≤ ∏ j ∈ J, (1 - z k j) := Finset.prod_nonneg fun j _ => by linarith [((hz k hk).1.1 j).2]
    have h3 : 0 ≤ g.eval (z k) := by
      simp only [Relaxation01.allIneqs, List.mem_append] at hg
      rcases hg with hbox | hineq
      · simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false] at hbox
        obtain ⟨i, rfl | rfl⟩ := hbox
        · simp [AffineIneq.eval, AffineIneq.boxLower, ((hz k hk).1.1 i).1]
        · simp [AffineIneq.eval, AffineIneq.boxUpper]; linarith [((hz k hk).1.1 i).2]
      · exact (hz k hk).1.2.1 g hineq
    exact mul_nonneg (mul_nonneg (mul_nonneg (hw0 k hk) h1) h2) h3
  · intro h hh I J _ _
    rw [hsa_eval]
    exact Finset.sum_eq_zero fun k hk => by rw [(hz k hk).1.2.2 h hh]; ring

lemma intHull_subset_splitClosure {n : ℕ} (P : Relaxation01 n) :
    ∀ t : ℕ, P.intHull ⊆ iterClosure splitClosure t P.polytope := by
  intro t
  induction t with
  | zero => exact convexHull_min Set.inter_subset_left (polytope_convex P)
  | succ t ih =>
    have hconv_sc : ∀ (A : Set (Fin n → ℝ)), Convex ℝ A → Convex ℝ (splitClosure A) := fun A hA =>
      hA.inter (convex_iInter fun π => convex_iInter fun _ => convex_iInter fun π₀ =>
        convex_convexHull ℝ (A ∩ splitDisj π π₀))
    have hconv : Convex ℝ (iterClosure splitClosure (t + 1) P.polytope) := by
      clear ih
      induction t with
      | zero => exact hconv_sc _ (polytope_convex P)
      | succ s ihs => exact hconv_sc _ ihs
    apply convexHull_min _ hconv
    intro z hz
    have hzt : z ∈ iterClosure splitClosure t P.polytope := ih (subset_convexHull ℝ _ hz)
    refine ⟨hzt, ?_⟩
    simp only [Set.mem_iInter]
    intro π _ π₀
    apply subset_convexHull ℝ
    refine ⟨hzt, ?_⟩
    classical
    let sInt : ℤ := ∑ i : Fin n, if z i = 1 then π i else 0
    have hcast : (sInt : ℝ) = ∑ i : Fin n, (π i : ℝ) * z i := by
      simp only [sInt, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hz.2 i with h | h <;> simp [h]
    simp only [splitDisj, Set.mem_ofPred_eq, ← hcast]
    rcases le_or_gt sInt π₀ with hle | hgt
    · left; exact_mod_cast hle
    · right; have hge : π₀ + 1 ≤ sInt := by omega
      have hgeR : ((π₀ + 1 : ℤ) : ℝ) ≤ (sInt : ℝ) := by exact_mod_cast hge
      push_cast at hgeR; exact hgeR

lemma intHull_subset_cgClosure {n : ℕ} (P : Relaxation01 n) (t : ℕ) :
    P.intHull ⊆ iterClosure cgClosure t P.polytope :=
  (intHull_subset_splitClosure P t).trans
    (iterClosure_subset_iterClosure splitClosure_subset_cgClosure (fun _ _ h => cgClosure_mono h) P.polytope t)

lemma intHull_subset_lsPlusClosure {n : ℕ} (P : Relaxation01 n) (t : ℕ) :
    P.intHull ⊆ iterClosure lsPlusClosure t P.polytope :=
  (intHull_subset_lasSet P t).trans (lasSet_subset_lsPlusClosure P t)

lemma intHull_subset_lsClosure {n : ℕ} (P : Relaxation01 n) (t : ℕ) :
    P.intHull ⊆ iterClosure lsClosure t P.polytope :=
  (intHull_subset_lsPlusClosure P t).trans
    (iterClosure_subset_iterClosure lsPlusClosure_subset_lsClosure (fun _ _ h => lsClosure_mono h) P.polytope t)

lemma intHull_subset_bccClosure {n : ℕ} (P : Relaxation01 n) (t : ℕ) :
    P.intHull ⊆ iterClosure bccClosure t P.polytope :=
  (intHull_subset_lsClosure P t).trans
    (iterClosure_subset_iterClosure lsClosure_subset_bccClosure (fun _ _ h => bccClosure_mono h) P.polytope t)

/-! ### Rank comparison and bounding lemmas in `ℕ∞` -/

lemma hierarchyRank_le_of_eq {n : ℕ} {H : ℕ → Set (Fin n → ℝ)}
    {target : Set (Fin n → ℝ)} {k : ℕ} (h : H k = target) :
    hierarchyRank H target ≤ (k : ℕ∞) :=
  iInf₂_le k h

lemma le_hierarchyRank_of_mem_not_mem {n : ℕ} {H : ℕ → Set (Fin n → ℝ)}
    {target : Set (Fin n → ℝ)} (hanti : ∀ {s t}, s ≤ t → H t ⊆ H s)
    {k : ℕ} {x : Fin n → ℝ} (hxH : x ∈ H k) (hxT : x ∉ target) :
    ((k + 1 : ℕ) : ℕ∞) ≤ hierarchyRank H target := by
  unfold hierarchyRank
  refine le_iInf₂ fun t ht => ?_
  by_contra hlt
  push Not at hlt
  have htle : t ≤ k := by
    have : t < k + 1 := by exact_mod_cast hlt
    omega
  exact hxT (ht ▸ hanti htle hxH)

lemma hierarchyRank_le_hierarchyRank_of_subset {n : ℕ} {H₁ H₂ : ℕ → Set (Fin n → ℝ)}
    {target : Set (Fin n → ℝ)}
    (h12 : ∀ t, H₁ t ⊆ H₂ t) (htarg : ∀ t, target ⊆ H₁ t) :
    hierarchyRank H₁ target ≤ hierarchyRank H₂ target := by
  unfold hierarchyRank
  refine le_iInf₂ fun t ht => ?_
  have heq : H₁ t = target := Set.Subset.antisymm ((h12 t).trans ht.le) (htarg t)
  exact iInf₂_le t heq

lemma splitRank_le_cgRank {n : ℕ} (P : Relaxation01 n) : splitRank P ≤ cgRank P :=
  hierarchyRank_le_hierarchyRank_of_subset
    (iterClosure_subset_iterClosure splitClosure_subset_cgClosure (fun _ _ h => cgClosure_mono h) P.polytope)
    (intHull_subset_splitClosure P)

lemma lsRank_le_bccRank {n : ℕ} (P : Relaxation01 n) : lsRank P ≤ bccRank P :=
  hierarchyRank_le_hierarchyRank_of_subset
    (iterClosure_subset_iterClosure lsClosure_subset_bccClosure (fun _ _ h => bccClosure_mono h) P.polytope)
    (intHull_subset_lsClosure P)

lemma lsPlusRank_le_lsRank {n : ℕ} (P : Relaxation01 n) : lsPlusRank P ≤ lsRank P :=
  hierarchyRank_le_hierarchyRank_of_subset
    (iterClosure_subset_iterClosure lsPlusClosure_subset_lsClosure (fun _ _ h => lsClosure_mono h) P.polytope)
    (intHull_subset_lsPlusClosure P)

lemma saRank_le_lsRank {n : ℕ} (P : Relaxation01 n) : saRank P ≤ lsRank P :=
  hierarchyRank_le_hierarchyRank_of_subset
    (saSet_subset_lsClosure P)
    (intHull_subset_saSet P)

lemma lasRank_le_lsPlusRank {n : ℕ} (P : Relaxation01 n) : lasRank P ≤ lsPlusRank P :=
  hierarchyRank_le_hierarchyRank_of_subset
    (lasSet_subset_lsPlusClosure P)
    (intHull_subset_lasSet P)

end Hierarchies.Proofs.TrackBCommon
