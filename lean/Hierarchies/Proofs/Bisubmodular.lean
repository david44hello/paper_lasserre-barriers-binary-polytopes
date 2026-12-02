-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Hierarchies.Proofs.TrackBCommon

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Two-Way Bisubmodular Intersection Proofs (Section 3.1, Theorem 3.1(a))

Proves:
- Jeroslow's facet characterization of the opposite-parity delta-matroid polytope:
  `PAR_{2k}^{(opp)} = conv {x ∈ {0, 1}^{2k} : |x| ≢ k (mod 2)}`.
- Simultaneous seven-hierarchy linear rank on `R_k = PAR_{2k}^{(opp)} ∩ {∑ x_i = k}` for every
  `k ≥ 1`: `CG-rank = split-rank = k`, `BCC/LS/LS_+/SA-rank ≥ k`, and
  `max(1, ⌊4k / 5⌋) ≤ Las-rank ≤ k`.
-/

open scoped BigOperators Matrix
open Hierarchies.Proofs.TrackBCommon

noncomputable section

namespace Hierarchies.Proofs.Bisubmodular

/-! ### Part 1: Jeroslow's facet characterization (`C17`, `lem_par_opp_facets`) -/

/-- L₁ distance from `x ∈ [0, 1]^{2k}` to the indicator vertex `1_T`:
`d₁(x, 1_T) = ∑_{i ∈ T} (1 - x_i) + ∑_{j ∉ T} x_j`. -/
private def l1VertDist {n : ℕ} (x : Fin n → ℝ) (T : Finset (Fin n)) : ℝ :=
  ∑ i : Fin n, if i ∈ T then 1 - x i else x i

private lemma l1VertDist_eq_eval {n : ℕ} (x : Fin n → ℝ) (T : Finset (Fin n)) :
    ({ d := (T.card : ℝ) - 1, a := fun i => if i ∈ T then 1 else -1 } : AffineIneq n).eval x =
      l1VertDist x T - 1 := by
  unfold AffineIneq.eval l1VertDist
  have h1 : (T.card : ℝ) - ∑ i : Fin n, (if i ∈ T then (1 : ℝ) else -1) * x i =
      ∑ i : Fin n, if i ∈ T then 1 - x i else x i := by
    have hcard : (T.card : ℝ) = ∑ i : Fin n, if i ∈ T then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  linarith

private lemma parOppVerts_subset_polytope (k : ℕ) :
    parOppVerts k ⊆ (parOpp k).polytope := by
  classical
  intro x ⟨hbin, hpar⟩
  refine ⟨fun i => ?_, fun g hg => ?_, by simp [parOpp]⟩
  · rcases hbin i with h | h <;> simp [h]
  · simp only [parOpp, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at hg
    obtain ⟨T, hTpar, rfl⟩ := hg
    rw [l1VertDist_eq_eval]
    set S : Finset (Fin (2 * k)) := Finset.univ.filter fun i => x i = 1
    have hne : S ≠ T := fun h => hpar (h ▸ hTpar)
    -- Since S ≠ T, there exists i₀ in S △ T where the summand of l1VertDist is 1!
    have hex : ∃ i₀ : Fin (2 * k), (if i₀ ∈ T then 1 - x i₀ else x i₀) = 1 := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := hall i
      rcases hbin i with h0 | h1
      · by_cases hiT : i ∈ T
        · simp [hiT, h0] at hi
        · simp [h0, hiT]
      · by_cases hiT : i ∈ T
        · simp [h1, hiT]
        · simp [hiT, h1] at hi
    obtain ⟨i₀, hi₀⟩ := hex
    have hle : (1 : ℝ) ≤ l1VertDist x T := by
      unfold l1VertDist
      calc (1 : ℝ) = if i₀ ∈ T then 1 - x i₀ else x i₀ := hi₀.symm
        _ ≤ ∑ i : Fin (2 * k), if i ∈ T then 1 - x i else x i :=
            Finset.single_le_sum (f := fun i => if i ∈ T then 1 - x i else x i)
              (fun i _ => by rcases hbin i with h | h <;> split_ifs <;> simp [h])
              (Finset.mem_univ i₀)
    linarith

/-- If a facet `T` (`|T| ≡ k (mod 2)`) is tight at `x ∈ [0, 1]^{2k}` (i.e. `l1VertDist x T = 1`),
then `x` is an explicit convex combination of the `2k` adjacent opposite-parity vertices obtained
by flipping one coordinate of `1_T`. -/
private lemma tight_mem_convexHull_parOppVerts (k : ℕ) (x : Fin (2 * k) → ℝ)
    (hcube : x ∈ unitCube (2 * k)) (T : Finset (Fin (2 * k))) (hTpar : T.card % 2 = k % 2)
    (htight : l1VertDist x T = 1) :
    x ∈ convexHull ℝ (parOppVerts k) := by
  classical
  let w : Fin (2 * k) → ℝ := fun j => if j ∈ T then 1 - x j else x j
  let v : Fin (2 * k) → (Fin (2 * k) → ℝ) := fun j i =>
    if i = j then (if j ∈ T then 0 else 1) else (if i ∈ T then 1 else 0)
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin (2 * k))), 0 ≤ w j := fun j _ => by
    simp only [w]; split_ifs
    · linarith [(hcube j).2]
    · exact (hcube j).1
  have hw1 : ∑ j : Fin (2 * k), w j = 1 := htight
  have hv_mem : ∀ j ∈ (Finset.univ : Finset (Fin (2 * k))), v j ∈ parOppVerts k := by
    intro j _
    refine ⟨fun i => ?_, ?_⟩
    · simp only [v]; split_ifs <;> simp
    · by_cases hjT : j ∈ T
      · have hfilt : (Finset.univ.filter fun i : Fin (2 * k) => v j i = 1) = T.erase j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, v]
          by_cases hij : i = j
          · subst hij; simp [hjT]
          · simp [hij]
        rw [hfilt, Finset.card_erase_of_mem hjT]
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨j, hjT⟩
        omega
      · have hfilt : (Finset.univ.filter fun i : Fin (2 * k) => v j i = 1) = insert j T := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, v]
          by_cases hij : i = j
          · subst hij; simp [hjT]
          · simp [hij]
        rw [hfilt, Finset.card_insert_of_notMem hjT]
        omega
  have hx_eq : Finset.univ.centerMass w v = x := by
    ext i
    simp only [Finset.centerMass, hw1, inv_one, one_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hiT : i ∈ T
    · have hsum : ∑ j : Fin (2 * k), w j * v j i = ∑ j ∈ Finset.univ.erase i, w j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h0 : w i * v i i = 0 := by simp [v, hiT]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [v, hne, hiT]
      rw [hsum]
      have htot := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
      rw [hw1] at htot
      have hwi : w i = 1 - x i := by simp [w, hiT]
      linarith
    · rw [Finset.sum_eq_single i]
      · simp [w, v, hiT]
      · intro j _ hji
        have hne : i ≠ j := hji.symm
        simp [v, hne, hiT]
      · intro h; exact absurd (Finset.mem_univ i) h
  rw [convexHull_eq]
  exact ⟨Fin (2 * k), Finset.univ, w, v, hw0, hw1, hv_mem, hx_eq⟩

/-- H-description of `PAR_{2k}^{(opp)}` equals the convex hull of its opposite-parity vertices. -/
private lemma parOpp_polytope_eq_convexHull (k : ℕ) :
    (parOpp k).polytope = convexHull ℝ (parOppVerts k) := by
  classical
  apply Set.Subset.antisymm _ (convexHull_min (parOppVerts_subset_polytope k) (polytope_convex _))
  -- Strong induction on the number of strictly fractional coordinates
  have hmain : ∀ m : ℕ, ∀ x : Fin (2 * k) → ℝ, x ∈ (parOpp k).polytope →
      (Finset.univ.filter fun i : Fin (2 * k) => 0 < x i ∧ x i < 1).card = m →
      x ∈ convexHull ℝ (parOppVerts k) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x hx hm
      set F : Finset (Fin (2 * k)) := Finset.univ.filter fun i => 0 < x i ∧ x i < 1
      have hT_ge : ∀ T : Finset (Fin (2 * k)), T.card % 2 = k % 2 → 1 ≤ l1VertDist x T := by
        intro T hTpar
        have hg := hx.2.1 { d := (T.card : ℝ) - 1, a := fun i => if i ∈ T then 1 else -1 } (by
          simp only [parOpp, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨T, hTpar, rfl⟩)
        rw [l1VertDist_eq_eval] at hg
        linarith
      by_cases hF0 : F.card = 0
      · -- All coordinates are 0 or 1; parity must differ from k
        apply subset_convexHull ℝ (parOppVerts k)
        have hbin : x ∈ binaryCube (2 * k) := by
          intro i
          have hnot : i ∉ F := by rw [Finset.card_eq_zero.mp hF0]; simp
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hnot
          rcases hnot with hle | hge
          · left; linarith [(hx.1 i).1]
          · right; linarith [(hx.1 i).2]
        refine ⟨hbin, ?_⟩
        intro hpar
        set S : Finset (Fin (2 * k)) := Finset.univ.filter fun i => x i = 1
        have h1 := hT_ge S hpar
        have h0 : l1VertDist x S = 0 := by
          unfold l1VertDist
          refine Finset.sum_eq_zero fun i _ => ?_
          rcases hbin i with h | h <;> simp [S, h]
        linarith
      · -- Check if any parity-k facet is tight
        by_cases htight : ∃ T : Finset (Fin (2 * k)), T.card % 2 = k % 2 ∧ l1VertDist x T = 1
        · obtain ⟨T, hTpar, hTeq⟩ := htight
          exact tight_mem_convexHull_parOppVerts k x hx.1 T hTpar hTeq
        · -- No parity-k facet is tight: slide one fractional coordinate i₀ up and down!
          push Not at htight
          obtain ⟨i₀, hi₀F⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hF0)
          have hi₀ : 0 < x i₀ ∧ x i₀ < 1 := (Finset.mem_filter.mp hi₀F).2
          let TsPos : Finset (Finset (Fin (2 * k))) :=
            Finset.univ.filter fun T => T.card % 2 = k % 2 ∧ i₀ ∈ T
          let TsNeg : Finset (Finset (Fin (2 * k))) :=
            Finset.univ.filter fun T => T.card % 2 = k % 2 ∧ i₀ ∉ T
          let slPos : Finset ℝ := insert (1 - x i₀) (TsPos.image fun T => l1VertDist x T - 1)
          let slNeg : Finset ℝ := insert (x i₀) (TsNeg.image fun T => l1VertDist x T - 1)
          have hslPos_ne : slPos.Nonempty := Finset.insert_nonempty _ _
          have hslNeg_ne : slNeg.Nonempty := Finset.insert_nonempty _ _
          set δ₁ : ℝ := slPos.min' hslPos_ne
          set δ₂ : ℝ := slNeg.min' hslNeg_ne
          have hδ₁_pos : 0 < δ₁ := by
            rw [Finset.lt_min'_iff]
            intro r hr
            simp only [slPos, Finset.mem_insert, Finset.mem_image, TsPos, Finset.mem_filter,
              Finset.mem_univ, true_and] at hr
            rcases hr with rfl | ⟨T, ⟨hTpar, _⟩, rfl⟩
            · linarith [hi₀.2]
            · have hge := hT_ge T hTpar
              have hne := htight T hTpar
              linarith [lt_of_le_of_ne hge hne.symm]
          have hδ₂_pos : 0 < δ₂ := by
            rw [Finset.lt_min'_iff]
            intro r hr
            simp only [slNeg, Finset.mem_insert, Finset.mem_image, TsNeg, Finset.mem_filter,
              Finset.mem_univ, true_and] at hr
            rcases hr with rfl | ⟨T, ⟨hTpar, _⟩, rfl⟩
            · exact hi₀.1
            · have hge := hT_ge T hTpar
              have hne := htight T hTpar
              linarith [lt_of_le_of_ne hge hne.symm]
          let xP : Fin (2 * k) → ℝ := Function.update x i₀ (x i₀ + δ₁)
          let xM : Fin (2 * k) → ℝ := Function.update x i₀ (x i₀ - δ₂)
          have hδ₁_le_box : δ₁ ≤ 1 - x i₀ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
          have hδ₂_le_box : δ₂ ≤ x i₀ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
          have hl1_upd : ∀ (u : ℝ) (T : Finset (Fin (2 * k))),
              l1VertDist (Function.update x i₀ (x i₀ + u)) T =
                l1VertDist x T + if i₀ ∈ T then -u else u := by
            intro u T
            unfold l1VertDist
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            have heq : ∑ i ∈ Finset.univ.erase i₀,
                  (if i ∈ T then 1 - Function.update x i₀ (x i₀ + u) i
                   else Function.update x i₀ (x i₀ + u) i) =
                ∑ i ∈ Finset.univ.erase i₀, (if i ∈ T then 1 - x i else x i) :=
              Finset.sum_congr rfl fun i hi => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [heq, Function.update_self]
            split_ifs <;> ring
          have hxP_poly : xP ∈ (parOpp k).polytope := by
            refine ⟨fun i => ?_, fun g hg => ?_, by simp [parOpp]⟩
            · by_cases hi : i = i₀
              · rw [hi]; simp only [xP, Function.update_self]; exact ⟨by linarith, by linarith⟩
              · simp only [xP, Function.update_of_ne hi]; exact hx.1 i
            · simp only [parOpp, List.mem_map, Finset.mem_toList, Finset.mem_filter,
                Finset.mem_univ, true_and] at hg
              obtain ⟨T, hTpar, rfl⟩ := hg
              rw [l1VertDist_eq_eval, hl1_upd δ₁ T]
              split_ifs with hiT
              · have hle : δ₁ ≤ l1VertDist x T - 1 :=
                  Finset.min'_le _ _ (Finset.mem_insert_of_mem
                    (Finset.mem_image_of_mem _ (by simp [TsPos, hTpar, hiT])))
                linarith
              · linarith [hT_ge T hTpar]
          have hxM_poly : xM ∈ (parOpp k).polytope := by
            refine ⟨fun i => ?_, fun g hg => ?_, by simp [parOpp]⟩
            · by_cases hi : i = i₀
              · rw [hi]; simp only [xM, Function.update_self]; exact ⟨by linarith, by linarith⟩
              · simp only [xM, Function.update_of_ne hi]; exact hx.1 i
            · simp only [parOpp, List.mem_map, Finset.mem_toList, Finset.mem_filter,
                Finset.mem_univ, true_and] at hg
              obtain ⟨T, hTpar, rfl⟩ := hg
              rw [l1VertDist_eq_eval]
              have hxm_eq : xM = Function.update x i₀ (x i₀ + (-δ₂)) := by
                simp only [xM, sub_eq_add_neg]
              rw [hxm_eq, hl1_upd (-δ₂) T]
              split_ifs with hiT
              · linarith [hT_ge T hTpar]
              · have hle : δ₂ ≤ l1VertDist x T - 1 :=
                  Finset.min'_le _ _ (Finset.mem_insert_of_mem
                    (Finset.mem_image_of_mem _ (by simp [TsNeg, hTpar, hiT])))
                linarith
          have hxP_mem : xP ∈ convexHull ℝ (parOppVerts k) := by
            have hmin := Finset.min'_mem slPos hslPos_ne
            simp only [slPos, Finset.mem_insert, Finset.mem_image, TsPos, Finset.mem_filter,
              Finset.mem_univ, true_and] at hmin
            rcases hmin with hbox | ⟨T, ⟨hTpar, hiT⟩, hTeq⟩
            · have hFP_sub : (Finset.univ.filter fun i => 0 < xP i ∧ xP i < 1) ⊂ F := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun i hi => ?_, fun heq => ?_⟩
                · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  by_cases hii : i = i₀
                  · rw [hii]; exact hi₀
                  · simpa [xP, Function.update_of_ne hii] using hi
                · have : i₀ ∈ Finset.univ.filter fun i => 0 < xP i ∧ xP i < 1 := by rw [heq]; exact hi₀F
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, xP, Function.update_self] at this
                  linarith [this.2, hbox]
              exact ih _ (hm ▸ Finset.card_lt_card hFP_sub) xP hxP_poly rfl
            · apply tight_mem_convexHull_parOppVerts k xP hxP_poly.1 T hTpar
              rw [hl1_upd δ₁ T, if_pos hiT]; linarith
          have hxM_mem : xM ∈ convexHull ℝ (parOppVerts k) := by
            have hmin := Finset.min'_mem slNeg hslNeg_ne
            simp only [slNeg, Finset.mem_insert, Finset.mem_image, TsNeg, Finset.mem_filter,
              Finset.mem_univ, true_and] at hmin
            rcases hmin with hbox | ⟨T, ⟨hTpar, hiT⟩, hTeq⟩
            · have hFM_sub : (Finset.univ.filter fun i => 0 < xM i ∧ xM i < 1) ⊂ F := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun i hi => ?_, fun heq => ?_⟩
                · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  by_cases hii : i = i₀
                  · rw [hii]; exact hi₀
                  · simpa [xM, Function.update_of_ne hii] using hi
                · have : i₀ ∈ Finset.univ.filter fun i => 0 < xM i ∧ xM i < 1 := by rw [heq]; exact hi₀F
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, xM, Function.update_self] at this
                  linarith [this.1, hbox]
              exact ih _ (hm ▸ Finset.card_lt_card hFM_sub) xM hxM_poly rfl
            · apply tight_mem_convexHull_parOppVerts k xM hxM_poly.1 T hTpar
              have hxm_eq : xM = Function.update x i₀ (x i₀ + (-δ₂)) := by
                simp only [xM, sub_eq_add_neg]
              rw [hxm_eq, hl1_upd (-δ₂) T, if_neg hiT]; linarith
          have hden : 0 < δ₁ + δ₂ := by linarith
          have hcomb : x = (δ₂ / (δ₁ + δ₂)) • xP + (δ₁ / (δ₁ + δ₂)) • xM := by
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hi : i = i₀
            · rw [hi]; simp only [xP, xM, Function.update_self]; field_simp; ring
            · simp only [xP, xM, Function.update_of_ne hi]; field_simp; ring
          rw [hcomb]
          exact convex_convexHull ℝ (parOppVerts k) hxP_mem hxM_mem
            (div_nonneg (le_of_lt hδ₂_pos) (le_of_lt hden))
            (div_nonneg (le_of_lt hδ₁_pos) (le_of_lt hden))
            (by field_simp; ring)
  intro x hx
  exact hmain _ x hx rfl

/-! ### Part 2: `R_k` integer emptiness and `CG-rank ≤ k` -/

lemma bisubmodularRk_intHull_empty (k : ℕ) : (bisubmodularRk k).intHull = ∅ := by
  classical
  suffices h : (bisubmodularRk k).intPoints = ∅ by simp [Relaxation01.intHull, h]
  rw [Set.eq_empty_iff_forall_notMem]
  intro x ⟨⟨_, hineqs, heqs⟩, hbin⟩
  set S : Finset (Fin (2 * k)) := Finset.univ.filter fun i => x i = 1
  have hsum_eq : ∑ i : Fin (2 * k), x i = (S.card : ℝ) := by
    calc ∑ i : Fin (2 * k), x i
        = ∑ i : Fin (2 * k), if x i = 1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun i _ => by rcases hbin i with h | h <;> simp [h]
      _ = (S.card : ℝ) := by simp [S, Finset.sum_boole]
  have hcard : S.card = k := by
    have heq := heqs { d := (k : ℝ), a := fun _ => 1 } (by simp [bisubmodularRk])
    simp only [AffineIneq.eval, one_mul, hsum_eq] at heq
    have : (S.card : ℝ) = (k : ℝ) := by linarith
    exact_mod_cast this
  have hS_ineq := hineqs { d := (S.card : ℝ) - 1, a := fun i => if i ∈ S then 1 else -1 } (by
    simp only [bisubmodularRk, parOpp, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨S, by rw [hcard], rfl⟩)
  rw [l1VertDist_eq_eval] at hS_ineq
  have h0 : l1VertDist x S = 0 := by
    unfold l1VertDist
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hbin i with h | h <;> simp [S, h]
  linarith

private lemma bisubmodularRk_cg_step (k : ℕ) (hk : 1 ≤ k) :
    ∀ t : ℕ, ∀ T : Finset (Fin (2 * k)), T.card = k + t →
      ∀ x ∈ iterClosure cgClosure (t + 1) (bisubmodularRk k).polytope,
        ∑ i ∈ T, x i ≤ ((k - 1 : ℕ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro T hTcard x hx
    let cT : Fin (2 * k) → ℤ := fun i => if i ∈ T then 1 else 0
    have hcT_sum : ∀ u : Fin (2 * k) → ℝ, ∑ i : Fin (2 * k), (cT i : ℝ) * u i = ∑ i ∈ T, u i := by
      intro u
      calc ∑ i : Fin (2 * k), (cT i : ℝ) * u i
          = ∑ i : Fin (2 * k), if i ∈ T then u i else 0 :=
            Finset.sum_congr rfl fun i _ => by simp only [cT]; split_ifs <;> simp
        _ = ∑ i ∈ T, u i := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hbound : ∀ y ∈ (bisubmodularRk k).polytope,
        ∑ i : Fin (2 * k), (cT i : ℝ) * y i ≤ (k : ℝ) - 1 / 2 := by
      intro y hy
      have hT := hy.2.1 { d := (T.card : ℝ) - 1, a := fun i => if i ∈ T then 1 else -1 } (by
        simp only [bisubmodularRk, parOpp, List.mem_map, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨T, by rw [hTcard]; simp, rfl⟩)
      have heq := hy.2.2 { d := (k : ℝ), a := fun _ => 1 } (by simp [bisubmodularRk])
      simp only [AffineIneq.eval, one_mul, hTcard, add_zero] at hT heq
      have hdiff : ∑ i : Fin (2 * k), (if i ∈ T then (1 : ℝ) else -1) * y i =
          2 * (∑ i ∈ T, y i) - ∑ i : Fin (2 * k), y i := by
        have h1 : ∀ i : Fin (2 * k), (if i ∈ T then (1 : ℝ) else -1) * y i =
            (if i ∈ T then 2 * y i else 0) - y i := fun i => by split_ifs <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      rw [hdiff] at hT
      rw [hcT_sum]
      linarith
    have hround := hx.2 cT ((k : ℝ) - 1 / 2) hbound
    have hfl : ⌊(k : ℝ) - 1 / 2⌋ = ((k - 1 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff, Nat.cast_sub hk]
      constructor <;> push_cast <;> linarith
    rw [hcT_sum, hfl] at hround
    simpa using hround
  | succ t ih =>
    intro T hTcard x hx
    let cT : Fin (2 * k) → ℤ := fun i => if i ∈ T then 1 else 0
    have hcT_sum : ∀ u : Fin (2 * k) → ℝ, ∑ i : Fin (2 * k), (cT i : ℝ) * u i = ∑ i ∈ T, u i := by
      intro u
      calc ∑ i : Fin (2 * k), (cT i : ℝ) * u i
          = ∑ i : Fin (2 * k), if i ∈ T then u i else 0 :=
            Finset.sum_congr rfl fun i _ => by simp only [cT]; split_ifs <;> simp
        _ = ∑ i ∈ T, u i := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hkt_pos : (0 : ℝ) < ((k + t : ℕ) : ℝ) := by positivity
    have hbound : ∀ y ∈ iterClosure cgClosure (t + 1) (bisubmodularRk k).polytope,
        ∑ i : Fin (2 * k), (cT i : ℝ) * y i ≤
          ((k - 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) / ((k + t : ℕ) : ℝ) := by
      intro y hy
      have hsum_erases : ∑ a ∈ T, ∑ i ∈ T.erase a, y i ≤ (T.card : ℝ) * ((k - 1 : ℕ) : ℝ) := by
        calc ∑ a ∈ T, ∑ i ∈ T.erase a, y i
            ≤ ∑ _a ∈ T, ((k - 1 : ℕ) : ℝ) := Finset.sum_le_sum fun a ha =>
              ih (T.erase a) (by rw [Finset.card_erase_of_mem ha, hTcard]; omega) y hy
          _ = (T.card : ℝ) * ((k - 1 : ℕ) : ℝ) := by simp
      have hdouble : ∑ a ∈ T, ∑ i ∈ T.erase a, y i = ((T.card - 1 : ℕ) : ℝ) * ∑ i ∈ T, y i := by
        have h1 : ∀ a ∈ T, ∑ i ∈ T.erase a, y i = (∑ i ∈ T, y i) - y a := fun a ha =>
          Finset.sum_erase_eq_sub ha
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hTc1 : 1 ≤ T.card := by omega
        rw [Nat.cast_sub hTc1]; push_cast; ring
      have hTc_sub : T.card - 1 = k + t := by omega
      rw [hdouble, hTc_sub, hTcard] at hsum_erases
      rw [hcT_sum]
      have hdiv : ∑ i ∈ T, y i ≤ (((k + (t + 1) : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) / ((k + t : ℕ) : ℝ) :=
        (le_div_iff₀ hkt_pos).mpr (by linarith)
      have hident : (((k + (t + 1) : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) / ((k + t : ℕ) : ℝ) =
          ((k - 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) / ((k + t : ℕ) : ℝ) := by
        field_simp; push_cast; ring
      linarith
    have hround := hx.2 cT
      (((k - 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) / ((k + t : ℕ) : ℝ)) hbound
    have hfrac_lt : ((k - 1 : ℕ) : ℝ) / ((k + t : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hkt_pos]
      exact_mod_cast (show k - 1 < k + t by omega)
    have hfrac_nn : 0 ≤ ((k - 1 : ℕ) : ℝ) / ((k + t : ℕ) : ℝ) := by positivity
    have hfl : ⌊((k - 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) / ((k + t : ℕ) : ℝ)⌋ = ((k - 1 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff, Int.cast_natCast]; constructor <;> linarith
    rw [hcT_sum, hfl] at hround
    simpa using hround

private lemma bisubmodularRk_cgRank_le (k : ℕ) (hk : 1 ≤ k) :
    cgRank (bisubmodularRk k) ≤ (k : ℕ∞) := by
  apply hierarchyRank_le_of_eq
  rw [bisubmodularRk_intHull_empty, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hxP : x ∈ (bisubmodularRk k).polytope :=
    iterClosure_antitone (fun _ => Set.inter_subset_left) _ (Nat.zero_le _) hx
  have hsum_eq : ∑ i : Fin (2 * k), x i = (k : ℝ) := by
    have heq := hxP.2.2 { d := (k : ℝ), a := fun _ => 1 } (by simp [bisubmodularRk])
    simp only [AffineIneq.eval, one_mul] at heq
    linarith
  have hge1 : ∀ i : Fin (2 * k), 1 ≤ x i := by
    intro i
    have hstep := bisubmodularRk_cg_step k hk (k - 1) (Finset.univ.erase i)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega)
      x (by rwa [Nat.sub_add_cancel hk])
    have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    rw [hsum_eq] at hsplit
    rw [Nat.cast_sub hk] at hstep
    push_cast at hstep
    linarith
  have htot : (2 * k : ℝ) ≤ ∑ i : Fin (2 * k), x i := by
    calc (2 * k : ℝ) = ∑ _i : Fin (2 * k), (1 : ℝ) := by simp [Nat.cast_mul]
      _ ≤ ∑ i : Fin (2 * k), x i := Finset.sum_le_sum fun i _ => hge1 i
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-! ### Part 3: Local layers `U_t(k)` for Split and `LS_+` lower bounds (`≥ k`) -/

private def uLayer (k t : ℕ) : Set (Fin (2 * k) → ℝ) :=
  {w | (∀ i : Fin (2 * k), w i = 0 ∨ w i = (1 : ℝ) / 2 ∨ w i = 1) ∧
       (Finset.univ.filter fun i : Fin (2 * k) => w i = 1).card = k - 1 - t ∧
       (Finset.univ.filter fun i : Fin (2 * k) => w i = 0).card = k - 1 - t}

private lemma uLayer_half_card {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k - 1) {w : Fin (2 * k) → ℝ}
    (hw : w ∈ uLayer k t) :
    (Finset.univ.filter fun i : Fin (2 * k) => w i = (1 : ℝ) / 2).card = 2 * t + 2 := by
  classical
  set O := Finset.univ.filter fun i : Fin (2 * k) => w i = 1
  set Z := Finset.univ.filter fun i : Fin (2 * k) => w i = 0
  set H := Finset.univ.filter fun i : Fin (2 * k) => w i = (1 : ℝ) / 2
  have hunion : O ∪ Z ∪ H = Finset.univ := by
    ext i; simp only [O, Z, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw.1 i with h | h | h <;> simp [h]
  have hd1 : Disjoint O Z := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [O, Z, Finset.mem_filter] at h1 h2; linarith [h1.2, h2.2]
  have hd2 : Disjoint (O ∪ Z) H := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [O, Z, H, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h | h <;> linarith [h.2, h2.2]
  have hO_card : O.card = k - 1 - t := hw.2.1
  have hZ_card : Z.card = k - 1 - t := hw.2.2
  have hcard : (O ∪ Z ∪ H).card = 2 * k := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hO_card, hZ_card] at hcard
  omega

private lemma uLayer_zero_subset (k : ℕ) (hk : 1 ≤ k) :
    uLayer k 0 ⊆ (bisubmodularRk k).polytope := by
  classical
  intro w hw
  set O := Finset.univ.filter fun i : Fin (2 * k) => w i = 1
  set H := Finset.univ.filter fun i : Fin (2 * k) => w i = (1 : ℝ) / 2
  have hO : O.card = k - 1 := by simpa [O] using hw.2.1
  have hH : H.card = 2 := by simpa [H] using uLayer_half_card hk (by omega) hw
  have hdisj : Disjoint O H := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [O, H, Finset.mem_filter] at h1 h2; linarith [h1.2, h2.2]
  let v1 : Fin (2 * k) → ℝ := fun i => if i ∈ O then 1 else 0
  let v2 : Fin (2 * k) → ℝ := fun i => if i ∈ O ∪ H then 1 else 0
  have hv1 : v1 ∈ parOppVerts k := by
    refine ⟨fun i => by simp only [v1]; split_ifs <;> simp, ?_⟩
    have hf : (Finset.univ.filter fun i : Fin (2 * k) => v1 i = 1) = O := by
      ext i; simp [v1]
    rw [hf, hO]; omega
  have hv2 : v2 ∈ parOppVerts k := by
    refine ⟨fun i => by simp only [v2]; split_ifs <;> simp, ?_⟩
    have hf : (Finset.univ.filter fun i : Fin (2 * k) => v2 i = 1) = O ∪ H := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, v2]
      by_cases h : i ∈ O ∨ i ∈ H <;> simp [h]
    rw [hf, Finset.card_union_of_disjoint hdisj, hO, hH]; omega
  have hw_avg : w = ((1 : ℝ) / 2) • v1 + ((1 : ℝ) / 2) • v2 := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v1, v2, O, H, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw.1 i with h0 | h12 | h1
    · have h1' : ¬ w i = 1 := by linarith
      have h2' : ¬ w i = 1 / 2 := by linarith
      simp [h0, h1', h2']
    · have h1' : ¬ w i = 1 := by linarith
      simp [h12, h1']
    · simp [h1]; ring
  have hw_par : w ∈ (parOpp k).polytope := by
    rw [hw_avg]
    exact polytope_convex (parOpp k) (parOppVerts_subset_polytope k hv1)
      (parOppVerts_subset_polytope k hv2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hw_par.1, hw_par.2.1, ?_⟩
  intro h hh
  simp only [bisubmodularRk, List.mem_singleton] at hh
  subst hh
  simp only [AffineIneq.eval, one_mul]
  have hsum : ∑ i : Fin (2 * k), w i = (O.card : ℝ) + (1 / 2 : ℝ) * (H.card : ℝ) := by
    calc ∑ i : Fin (2 * k), w i
        = ∑ i : Fin (2 * k), ((if i ∈ O then (1 : ℝ) else 0) + (if i ∈ H then (1 / 2 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases hw.1 i with h0 | h12 | h1
          · have h1' : i ∉ O := by simp [O]; linarith
            have h2' : i ∉ H := by simp [H]; linarith
            simp [h0, h1', h2']
          · have h1' : i ∉ O := by simp [O]; linarith
            have h2' : i ∈ H := by simp [H, h12]
            simp [h12, h1', h2']
          · have h1' : i ∈ O := by simp [O, h1]
            have h2' : i ∉ H := by simp [H]; linarith
            simp [h1, h1', h2']
      _ = (O.card : ℝ) + (1 / 2 : ℝ) * (H.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
          ring
  rw [hsum, hO, hH, Nat.cast_sub hk]; push_cast; ring

private lemma uLayer_swap_mem {k t : ℕ} (ht : t + 1 ≤ k - 1) {w : Fin (2 * k) → ℝ}
    (hw : w ∈ uLayer k (t + 1)) {a b : Fin (2 * k)} (ha : w a = (1 : ℝ) / 2)
    (hb : w b = (1 : ℝ) / 2) (hab : a ≠ b) :
    Function.update (Function.update w a 1) b 0 ∈ uLayer k t := by
  classical
  let u : Fin (2 * k) → ℝ := Function.update (Function.update w a 1) b 0
  refine ⟨fun i => ?_, ?_, ?_⟩
  · by_cases hib : i = b
    · rw [hib]; left; simp [u]
    · by_cases hia : i = a
      · rw [hia]; right; right; simp [u, Function.update_of_ne hab]
      · simp only [u, Function.update_of_ne hib, Function.update_of_ne hia]; exact hw.1 i
  · have hO : (Finset.univ.filter fun i => u i = 1) =
        insert a (Finset.univ.filter fun i => w i = 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, u]
      by_cases hib : i = b
      · rw [hib]; simp [hab.symm]; linarith
      · by_cases hia : i = a
        · rw [hia]; simp [Function.update_of_ne hab]
        · simp [Function.update_of_ne hib, Function.update_of_ne hia, hia]
    have ha_not : a ∉ Finset.univ.filter fun i => w i = 1 := by simp; linarith
    rw [hO, Finset.card_insert_of_notMem ha_not, hw.2.1]; omega
  · have hZ : (Finset.univ.filter fun i => u i = 0) =
        insert b (Finset.univ.filter fun i => w i = 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, u]
      by_cases hib : i = b
      · rw [hib]; simp
      · by_cases hia : i = a
        · rw [hia]; simp [Function.update_of_ne hab, hab]; linarith
        · simp [Function.update_of_ne hib, Function.update_of_ne hia, hib]
    have hb_not : b ∉ Finset.univ.filter fun i => w i = 0 := by simp; linarith
    rw [hZ, Finset.card_insert_of_notMem hb_not, hw.2.2]; omega

private lemma lsPlusClosure_convex {n : ℕ} {A : Set (Fin n → ℝ)} (hA : Convex ℝ A) :
    Convex ℝ (lsPlusClosure A) := by
  intro x₁ ⟨hx₁A, Y₁, hY₁, hpsd₁⟩ x₂ ⟨hx₂A, Y₂, hY₂, hpsd₂⟩ a b ha hb hab
  let x := a • x₁ + b • x₂
  let Y := a • Y₁ + b • Y₂
  have hxA : x ∈ A := hA hx₁A hx₂A ha hb hab
  have hYpsd : Y.PosSemidef := (hpsd₁.smul ha).add (hpsd₂.smul hb)
  have hYsymm : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hYpsd.1
  have hcube : x ∈ unitCube n := fun i => ⟨by
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [(hY₁.1 i).1, (hY₂.1 i).1],
    by simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [(hY₁.1 i).2, (hY₂.1 i).2]⟩
  refine ⟨hxA, Y, ⟨hcube, hYsymm, ?_, ?_, ?_, ?_⟩, hYpsd⟩
  · simp [Y, hY₁.2.2.1, hY₂.2.2.1, hab]
  · intro i
    exact ⟨by simp [Y, x, (hY₁.2.2.2.1 i).1, (hY₂.2.2.2.1 i).1],
           by simp [Y, x, (hY₁.2.2.2.1 i).2, (hY₂.2.2.2.1 i).2]⟩
  · intro i
    obtain ⟨y₁, hy₁A, hy₁⟩ := hY₁.2.2.2.2.1 i
    obtain ⟨y₂, hy₂A, hy₂⟩ := hY₂.2.2.2.2.1 i
    by_cases hxi : x i = 0
    · have h10 : a * x₁ i = 0 := by
        have h1 : 0 ≤ a * x₁ i := mul_nonneg ha (hY₁.1 i).1
        have h2 : 0 ≤ b * x₂ i := mul_nonneg hb (hY₂.1 i).1
        simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxi
        linarith
      have h20 : b * x₂ i = 0 := by
        simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxi; linarith
      refine ⟨x, hxA, fun j => ?_⟩
      rw [show (a • x₁ + b • x₂) i = x i from rfl, hxi, zero_mul]
      simp only [Y, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc a * Y₁ (some j) (some i) + b * Y₂ (some j) (some i)
          = a * (x₁ i * y₁ j) + b * (x₂ i * y₂ j) := by rw [hy₁ j, hy₂ j]
        _ = (a * x₁ i) * y₁ j + (b * x₂ i) * y₂ j := by ring
        _ = 0 := by rw [h10, h20]; ring
    · have hxi_pos : 0 < x i := lt_of_le_of_ne (hcube i).1 (Ne.symm hxi)
      let c₁ := (a * x₁ i) / x i
      let c₂ := (b * x₂ i) / x i
      have hsumc : c₁ + c₂ = 1 := by
        have hxi_ne : a * x₁ i + b * x₂ i ≠ 0 := by
          simpa [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ne_of_gt hxi_pos
        simp only [c₁, c₂, x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← add_div, div_self hxi_ne]
      refine ⟨c₁ • y₁ + c₂ • y₂, hA hy₁A hy₂A (div_nonneg (mul_nonneg ha (hY₁.1 i).1) (le_of_lt hxi_pos))
        (div_nonneg (mul_nonneg hb (hY₂.1 i).1) (le_of_lt hxi_pos)) hsumc, fun j => ?_⟩
      simp only [Y, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hy₁ j, hy₂ j,
        Pi.add_apply, Pi.smul_apply, c₁, c₂]
      have hne : x i ≠ 0 := ne_of_gt hxi_pos
      field_simp
      simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · intro i
    obtain ⟨z₁, hz₁A, hz₁⟩ := hY₁.2.2.2.2.2 i
    obtain ⟨z₂, hz₂A, hz₂⟩ := hY₂.2.2.2.2.2 i
    have h1x : 1 - x i = a * (1 - x₁ i) + b * (1 - x₂ i) := by
      simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc 1 - (a * x₁ i + b * x₂ i) = (a + b) - (a * x₁ i + b * x₂ i) := by rw [hab]
        _ = a * (1 - x₁ i) + b * (1 - x₂ i) := by ring
    by_cases hxi : 1 - x i = 0
    · have h10 : a * (1 - x₁ i) = 0 := by
        have h1 : 0 ≤ a * (1 - x₁ i) := mul_nonneg ha (by linarith [(hY₁.1 i).2])
        have h2 : 0 ≤ b * (1 - x₂ i) := mul_nonneg hb (by linarith [(hY₂.1 i).2])
        linarith
      have h20 : b * (1 - x₂ i) = 0 := by linarith
      refine ⟨x, hxA, fun j => ?_⟩
      rw [show (a • x₁ + b • x₂) i = x i from rfl, hxi, zero_mul]
      simp only [Y, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc a * Y₁ (some j) none + b * Y₂ (some j) none - (a * Y₁ (some j) (some i) + b * Y₂ (some j) (some i))
          = a * (Y₁ (some j) none - Y₁ (some j) (some i)) + b * (Y₂ (some j) none - Y₂ (some j) (some i)) := by ring
        _ = (a * (1 - x₁ i)) * z₁ j + (b * (1 - x₂ i)) * z₂ j := by rw [hz₁ j, hz₂ j]; ring
        _ = 0 := by rw [h10, h20]; ring
    · have hxi_pos : 0 < 1 - x i := lt_of_le_of_ne (by linarith [(hcube i).2]) (Ne.symm hxi)
      let c₁ := (a * (1 - x₁ i)) / (1 - x i)
      let c₂ := (b * (1 - x₂ i)) / (1 - x i)
      have hsumc : c₁ + c₂ = 1 := by
        simp only [c₁, c₂]; rw [← add_div, ← h1x, div_self (ne_of_gt hxi_pos)]
      refine ⟨c₁ • z₁ + c₂ • z₂, hA hz₁A hz₂A
        (div_nonneg (mul_nonneg ha (by linarith [(hY₁.1 i).2])) (le_of_lt hxi_pos))
        (div_nonneg (mul_nonneg hb (by linarith [(hY₂.1 i).2])) (le_of_lt hxi_pos)) hsumc, fun j => ?_⟩
      simp only [Y, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
        c₁, c₂]
      have hne : 1 - x i ≠ 0 := ne_of_gt hxi_pos
      calc a * Y₁ (some j) none + b * Y₂ (some j) none - (a * Y₁ (some j) (some i) + b * Y₂ (some j) (some i))
          = a * (Y₁ (some j) none - Y₁ (some j) (some i)) + b * (Y₂ (some j) none - Y₂ (some j) (some i)) := by ring
        _ = a * ((1 - x₁ i) * z₁ j) + b * ((1 - x₂ i) * z₂ j) := by rw [hz₁ j, hz₂ j]
        _ = (1 - x i) * (a * (1 - x₁ i) / (1 - x i) * z₁ j + b * (1 - x₂ i) / (1 - x i) * z₂ j) := by
            field_simp

private lemma uLayer_subset_split (k : ℕ) (hk : 1 ≤ k) :
    ∀ t ≤ k - 1, uLayer k t ⊆ iterClosure splitClosure t (bisubmodularRk k).polytope := by
  intro t ht
  induction t with
  | zero => exact uLayer_zero_subset k hk
  | succ t ih =>
    have hconv_sc : ∀ (A : Set (Fin (2 * k) → ℝ)), Convex ℝ A → Convex ℝ (splitClosure A) := fun A hA =>
      hA.inter (convex_iInter fun π => convex_iInter fun _ => convex_iInter fun π₀ =>
        convex_convexHull ℝ (A ∩ splitDisj π π₀))
    have hconv_t : Convex ℝ (iterClosure splitClosure t (bisubmodularRk k).polytope) := by
      clear ih ht
      induction t with
      | zero => exact polytope_convex _
      | succ s ihs => exact hconv_sc _ ihs
    intro w hw
    classical
    set F : Finset (Fin (2 * k)) := Finset.univ.filter fun i => w i = (1 : ℝ) / 2
    have hFcard : F.card = 2 * (t + 1) + 2 := uLayer_half_card hk ht hw
    have hF2 : 1 < F.card := by omega
    obtain ⟨a₀, ha₀F, b₀, hb₀F, hab₀⟩ := Finset.one_lt_card.mp hF2
    have ha₀ : w a₀ = (1 : ℝ) / 2 := (Finset.mem_filter.mp ha₀F).2
    have hb₀ : w b₀ = (1 : ℝ) / 2 := (Finset.mem_filter.mp hb₀F).2
    have hwt : w ∈ iterClosure splitClosure t (bisubmodularRk k).polytope := by
      have hp1 := ih (by omega) (uLayer_swap_mem ht hw ha₀ hb₀ hab₀)
      have hp2 := ih (by omega) (uLayer_swap_mem ht hw hb₀ ha₀ hab₀.symm)
      have havg : w = ((1 : ℝ) / 2) • (Function.update (Function.update w a₀ 1) b₀ 0) +
          ((1 : ℝ) / 2) • (Function.update (Function.update w b₀ 1) a₀ 0) := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi1 : i = a₀
        · rw [hi1]; simp [Function.update_of_ne hab₀, ha₀]
        · by_cases hi2 : i = b₀
          · rw [hi2]; simp [Function.update_of_ne hab₀.symm, hb₀]
          · simp [Function.update_of_ne hi1, Function.update_of_ne hi2]; ring
      rw [havg]
      exact hconv_t hp1 hp2 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨hwt, ?_⟩
    simp only [Set.mem_iInter]
    intro π _ π₀
    by_cases hin : w ∈ splitDisj π π₀
    · exact subset_convexHull ℝ _ ⟨hwt, hin⟩
    · simp only [splitDisj, Set.mem_ofPred_eq, not_or, not_le] at hin
      let twoW : Fin (2 * k) → ℤ := fun j =>
        if w j = 1 then 2 else if w j = (1 : ℝ) / 2 then 1 else 0
      have htwoW : ∀ j, (twoW j : ℝ) = 2 * w j := fun j => by
        rcases hw.1 j with h0 | h12 | h1
        · simp [twoW, h0]
        · simp [twoW, h12]
        · simp [twoW, h1]
      have hsum2 : ((∑ j : Fin (2 * k), π j * twoW j : ℤ) : ℝ) =
          2 * ∑ j : Fin (2 * k), (π j : ℝ) * w j := by
        rw [Finset.mul_sum, Int.cast_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [Int.cast_mul, htwoW j]; ring
      have hodd_tot : ∑ j : Fin (2 * k), π j * twoW j = 2 * π₀ + 1 := by
        have hlt1 : (2 * π₀ : ℝ) < ((∑ j, π j * twoW j : ℤ) : ℝ) := by rw [hsum2]; linarith [hin.1]
        have hlt2 : ((∑ j, π j * twoW j : ℤ) : ℝ) < (2 * π₀ + 2 : ℝ) := by rw [hsum2]; linarith [hin.2]
        have hi1 : 2 * π₀ < ∑ j, π j * twoW j := by exact_mod_cast hlt1
        have hi2 : ∑ j, π j * twoW j < 2 * π₀ + 2 := by exact_mod_cast hlt2
        omega
      -- ∑_{i ∈ F} π i is odd while |F| is even, so ∃ a ∈ F (π a odd) and b ∈ F (π b even)!
      have hsumF_odd : (∑ i ∈ F, π i) % 2 = 1 := by
        have hmod : (∑ j : Fin (2 * k), π j * twoW j) % 2 = (∑ i ∈ F, π i) % 2 := by
          rw [Finset.sum_int_mod, Finset.sum_int_mod (s := F)]
          have hsplit : ∑ j : Fin (2 * k), (π j * twoW j) % 2 = ∑ i ∈ F, (π i) % 2 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ F)]
            have h0 : ∑ j ∈ Finset.univ.filter (fun j => j ∉ F), (π j * twoW j) % 2 = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hnotF : w j ≠ 1 / 2 := by simpa [F] using (Finset.mem_filter.mp hj).2
              rcases hw.1 j with h0 | h12 | h1
              · simp [twoW, h0]
              · exact absurd h12 hnotF
              · simp [twoW, h1]
            rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi12 : w i = 1 / 2 := (Finset.mem_filter.mp hi).2
            simp [twoW, hi12]
          rw [hsplit]
        omega
      have hex_odd : ∃ a ∈ F, π a % 2 = 1 := by
        by_contra hall
        push Not at hall
        have heven : ∀ i ∈ F, (π i) % 2 = 0 := fun i hi => by have := hall i hi; omega
        have : (∑ i ∈ F, π i) % 2 = 0 := by
          rw [Finset.sum_int_mod, Finset.sum_congr rfl heven, Finset.sum_const_zero]; rfl
        omega
      have hex_even : ∃ b ∈ F, π b % 2 = 0 := by
        by_contra hall
        push Not at hall
        have hodd : ∀ i ∈ F, (π i) % 2 = 1 := fun i hi => by have := hall i hi; omega
        have : (∑ i ∈ F, π i) % 2 = (F.card : ℤ) % 2 := by
          rw [Finset.sum_int_mod]
          have h1 : ∑ i ∈ F, π i % 2 = (F.card : ℤ) := by
            rw [Finset.sum_congr rfl hodd, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [h1]
        omega
      obtain ⟨a, haF, ha_odd⟩ := hex_odd
      obtain ⟨b, hbF, hb_even⟩ := hex_even
      have hab : a ≠ b := fun h => by rw [h] at ha_odd; omega
      have ha : w a = (1 : ℝ) / 2 := (Finset.mem_filter.mp haF).2
      have hb : w b = (1 : ℝ) / 2 := (Finset.mem_filter.mp hbF).2
      let pP : Fin (2 * k) → ℝ := Function.update (Function.update w a 1) b 0
      let pM : Fin (2 * k) → ℝ := Function.update (Function.update w b 1) a 0
      have hint_disj : ∀ (u : Fin (2 * k) → ℝ) (m : ℤ),
          (∑ j, (π j : ℝ) * u j = (m : ℝ)) → u ∈ splitDisj π π₀ := by
        intro u m hm
        simp only [splitDisj, Set.mem_ofPred_eq, hm]
        rcases le_or_gt m π₀ with hle | hgt
        · left; exact_mod_cast hle
        · right; have hge : π₀ + 1 ≤ m := by omega
          have hgeR : ((π₀ + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
          push_cast at hgeR; exact hgeR
      have hdotP : ∑ j : Fin (2 * k), (π j : ℝ) * pP j =
          (((2 * π₀ + 1 + (π a - π b)) / 2 : ℤ) : ℝ) := by
        have hdiff : ∑ j, (π j : ℝ) * pP j = (∑ j, (π j : ℝ) * w j) + ((π a : ℝ) - (π b : ℝ)) / 2 := by
          have h1 : ∀ j : Fin (2 * k), (π j : ℝ) * pP j =
              (π j : ℝ) * w j + (if j = a then (π a : ℝ) / 2 else 0) +
                (if j = b then -(π b : ℝ) / 2 else 0) := by
            intro j
            by_cases hj1 : j = a
            · rw [hj1]; simp [pP, hab, ha]; ring
            · by_cases hj2 : j = b
              · rw [hj2]; simp [pP, hab.symm, hb]; ring
              · simp [pP, hj1, hj2]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          ring
        have h2div : (2 : ℤ) ∣ (2 * π₀ + 1 + (π a - π b)) := by omega
        have hcast : (((2 * π₀ + 1 + (π a - π b)) / 2 : ℤ) : ℝ) * 2 =
            ((2 * π₀ + 1 + (π a - π b) : ℤ) : ℝ) := by
          exact_mod_cast Int.ediv_mul_cancel h2div
        have hsum_val : 2 * ∑ j, (π j : ℝ) * w j = ((2 * π₀ + 1 : ℤ) : ℝ) := by
          rw [← hsum2, hodd_tot]
        push_cast at hcast hsum_val ⊢
        linarith
      have hdotM : ∑ j : Fin (2 * k), (π j : ℝ) * pM j =
          (((2 * π₀ + 1 - (π a - π b)) / 2 : ℤ) : ℝ) := by
        have hdiff : ∑ j, (π j : ℝ) * pM j = (∑ j, (π j : ℝ) * w j) - ((π a : ℝ) - (π b : ℝ)) / 2 := by
          have h1 : ∀ j : Fin (2 * k), (π j : ℝ) * pM j =
              (π j : ℝ) * w j + (if j = b then (π b : ℝ) / 2 else 0) +
                (if j = a then -(π a : ℝ) / 2 else 0) := by
            intro j
            by_cases hj1 : j = a
            · rw [hj1]; simp [pM, hab, ha]; ring
            · by_cases hj2 : j = b
              · rw [hj2]; simp [pM, hab.symm, hb]; ring
              · simp [pM, hj1, hj2]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          ring
        have h2div : (2 : ℤ) ∣ (2 * π₀ + 1 - (π a - π b)) := by omega
        have hcast : (((2 * π₀ + 1 - (π a - π b)) / 2 : ℤ) : ℝ) * 2 =
            ((2 * π₀ + 1 - (π a - π b) : ℤ) : ℝ) := by
          exact_mod_cast Int.ediv_mul_cancel h2div
        have hsum_val : 2 * ∑ j, (π j : ℝ) * w j = ((2 * π₀ + 1 : ℤ) : ℝ) := by
          rw [← hsum2, hodd_tot]
        push_cast at hcast hsum_val ⊢
        linarith
      have hw_avg : w = ((1 : ℝ) / 2) • pP + ((1 : ℝ) / 2) • pM := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hj1 : j = a
        · rw [hj1]; simp [pP, pM, hab, ha]
        · by_cases hj2 : j = b
          · rw [hj2]; simp [pP, pM, hab.symm, hb]
          · simp [pP, pM, hj1, hj2]; ring
      rw [hw_avg]
      let Sset : Set (Fin (2 * k) → ℝ) := iterClosure splitClosure t (bisubmodularRk k).polytope ∩ splitDisj π π₀
      exact convex_convexHull ℝ Sset
        (subset_convexHull ℝ Sset ⟨ih (by omega) (uLayer_swap_mem ht hw ha hb hab), hint_disj pP _ hdotP⟩)
        (subset_convexHull ℝ Sset ⟨ih (by omega) (uLayer_swap_mem ht hw hb ha hab.symm), hint_disj pM _ hdotM⟩)
        (by norm_num) (by norm_num) (by norm_num)

private lemma uLayer_subset_lsPlus (k : ℕ) (hk : 1 ≤ k) :
    ∀ t ≤ k - 1, uLayer k t ⊆ iterClosure lsPlusClosure t (bisubmodularRk k).polytope := by
  intro t ht
  induction t with
  | zero => exact uLayer_zero_subset k hk
  | succ t ih =>
    have hconv_t : Convex ℝ (iterClosure lsPlusClosure t (bisubmodularRk k).polytope) := by
      clear ih ht
      induction t with
      | zero => exact polytope_convex _
      | succ s ihs => exact lsPlusClosure_convex ihs
    intro w hw
    classical
    set F : Finset (Fin (2 * k)) := Finset.univ.filter fun i => w i = (1 : ℝ) / 2
    have hFcard : F.card = 2 * (t + 1) + 2 := uLayer_half_card hk ht hw
    have hF4 : 4 ≤ F.card := by omega
    have hF_pos : (0 : ℝ) < (F.card : ℝ) := by positivity
    have hFm1_pos : (0 : ℝ) < ((F.card : ℝ) - 1) := by
      have : (4 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF4
      linarith
    have hF2 : 1 < F.card := by omega
    obtain ⟨a₀, ha₀F, b₀, hb₀F, hab₀⟩ := Finset.one_lt_card.mp hF2
    have ha₀ : w a₀ = (1 : ℝ) / 2 := (Finset.mem_filter.mp ha₀F).2
    have hb₀ : w b₀ = (1 : ℝ) / 2 := (Finset.mem_filter.mp hb₀F).2
    have hwt : w ∈ iterClosure lsPlusClosure t (bisubmodularRk k).polytope := by
      have hp1 := ih (by omega) (uLayer_swap_mem ht hw ha₀ hb₀ hab₀)
      have hp2 := ih (by omega) (uLayer_swap_mem ht hw hb₀ ha₀ hab₀.symm)
      have havg : w = ((1 : ℝ) / 2) • (Function.update (Function.update w a₀ 1) b₀ 0) +
          ((1 : ℝ) / 2) • (Function.update (Function.update w b₀ 1) a₀ 0) := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi1 : i = a₀
        · rw [hi1]; simp [hab₀, ha₀]
        · by_cases hi2 : i = b₀
          · rw [hi2]; simp [hab₀.symm, hb₀]
          · simp [hi1, hi2]; ring
      rw [havg]
      exact hconv_t hp1 hp2 (by norm_num) (by norm_num) (by norm_num)
    have hcube : w ∈ unitCube (2 * k) := fun i => by
      rcases hw.1 i with h | h | h <;> constructor <;> linarith
    let v0 : Option (Fin (2 * k)) → ℝ := fun a => match a with | none => 1 | some i => w i
    let α : ℝ := ((1 : ℝ) / 4) * ((F.card : ℝ) / ((F.card : ℝ) - 1))
    have hα_nn : 0 ≤ α := by positivity
    let Z : Matrix (Option (Fin (2 * k))) (Option (Fin (2 * k))) ℝ := fun a b =>
      match a, b with
      | some i, some j =>
        if i ∈ F ∧ j ∈ F then α * ((if i = j then (1 : ℝ) else 0) - ((F.card : ℝ)⁻¹)) else 0
      | _, _ => 0
    let Y : Matrix (Option (Fin (2 * k))) (Option (Fin (2 * k))) ℝ := Matrix.vecMulVec v0 v0 + Z
    have hY_apply : ∀ a b, Y a b = v0 a * v0 b + Z a b := fun _ _ => rfl
    have hYpsd : Y.PosSemidef := by
      have h1 : (Matrix.vecMulVec v0 v0).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext a b; rw [Matrix.conjTranspose_apply]; simp [Matrix.vecMulVec_apply, mul_comm], fun u => ?_⟩
        have hq : star u ⬝ᵥ (Matrix.vecMulVec v0 v0).mulVec u = (∑ a, u a * v0 a) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.vecMulVec_apply, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [hq]; exact sq_nonneg _
      have h2 : Z.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by rw [Matrix.IsHermitian]; ext a b; rw [Matrix.conjTranspose_apply]; cases a <;> cases b <;> simp [Z, and_comm, eq_comm], fun u => ?_⟩
        let ubar : ℝ := ((F.card : ℝ)⁻¹) * ∑ i ∈ F, u (some i)
        have hq : star u ⬝ᵥ Z.mulVec u = α * ∑ i ∈ F, (u (some i) - ubar) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_option, Z, zero_mul,
            Finset.sum_const_zero, mul_zero, zero_add]
          have hsumZ : ∑ i : Fin (2 * k), u (some i) *
                ∑ j : Fin (2 * k),
                  (if i ∈ F ∧ j ∈ F then α * ((if i = j then (1 : ℝ) else 0) - (F.card : ℝ)⁻¹) else 0) * u (some j) =
              α * ((∑ i ∈ F, (u (some i)) ^ 2) - (F.card : ℝ)⁻¹ * (∑ i ∈ F, u (some i)) ^ 2) := by
            have hstep1 : ∀ i : Fin (2 * k), u (some i) *
                  ∑ j : Fin (2 * k),
                    (if i ∈ F ∧ j ∈ F then α * ((if i = j then (1 : ℝ) else 0) - (F.card : ℝ)⁻¹) else 0) * u (some j) =
                if i ∈ F then α * ((u (some i)) ^ 2 - (F.card : ℝ)⁻¹ * u (some i) * ∑ j ∈ F, u (some j)) else 0 := by
              intro i
              by_cases hiF : i ∈ F
              · simp only [hiF, true_and, ite_true]
                have hinner : ∑ j : Fin (2 * k),
                    (if j ∈ F then α * ((if i = j then (1 : ℝ) else 0) - (F.card : ℝ)⁻¹) else 0) * u (some j) =
                    α * (u (some i) - (F.card : ℝ)⁻¹ * ∑ j ∈ F, u (some j)) := by
                  calc ∑ j : Fin (2 * k),
                        (if j ∈ F then α * ((if i = j then (1 : ℝ) else 0) - (F.card : ℝ)⁻¹) else 0) * u (some j)
                      = ∑ j ∈ F, α * ((if i = j then (1 : ℝ) else 0) - (F.card : ℝ)⁻¹) * u (some j) := by
                        simp_rw [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
                    _ = α * (∑ j ∈ F, (if i = j then u (some j) else 0) -
                        (F.card : ℝ)⁻¹ * ∑ j ∈ F, u (some j)) := by
                        rw [mul_sub, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
                        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
                    _ = α * (u (some i) - (F.card : ℝ)⁻¹ * ∑ j ∈ F, u (some j)) := by
                        simp [Finset.sum_ite_eq, hiF]
                rw [hinner]; ring
              · simp [hiF]
            simp_rw [hstep1, Finset.sum_ite_mem, Finset.univ_inter]
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sq]
            ring
          rw [hsumZ]
          have hvar : ∑ i ∈ F, (u (some i) - ubar) ^ 2 =
              (∑ i ∈ F, (u (some i)) ^ 2) - (F.card : ℝ)⁻¹ * (∑ i ∈ F, u (some i)) ^ 2 := by
            have h1 : ∀ i ∈ F, (u (some i) - ubar) ^ 2 =
                (u (some i)) ^ 2 - 2 * ubar * u (some i) + ubar ^ 2 := fun i _ => by ring
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            simp only [ubar]
            have hne : (F.card : ℝ) ≠ 0 := ne_of_gt hF_pos
            field_simp; ring
          rw [hvar]
        rw [hq]
        exact mul_nonneg hα_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact h1.add h2
    have hYsymm : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hYpsd.1
    have hdiag_i : ∀ i : Fin (2 * k), Y (some i) (some i) = w i := by
      intro i
      rw [hY_apply]
      by_cases hiF : i ∈ F
      · have hwi : w i = (1 : ℝ) / 2 := (Finset.mem_filter.mp hiF).2
        simp only [v0, Z, hiF, and_self, ite_true, α, hwi]
        have hne1 : (F.card : ℝ) ≠ 0 := ne_of_gt hF_pos
        have hne2 : (F.card : ℝ) - 1 ≠ 0 := ne_of_gt hFm1_pos
        field_simp; ring
      · have h01 : w i = 0 ∨ w i = 1 := by
          rcases hw.1 i with h0 | h12 | h1
          · exact Or.inl h0
          · exact absurd (by simp [F, h12]) hiF
          · exact Or.inr h1
        simp only [v0, Z, hiF, false_and, ite_false, add_zero]
        rcases h01 with h | h <;> simp [h]
    refine ⟨hwt, Y, ⟨hcube, hYsymm, by rw [hY_apply]; simp [v0, Z],
      fun i => ⟨by rw [hY_apply]; simp [v0, Z], hdiag_i i⟩, ?_, ?_⟩, hYpsd⟩
    · -- Column i: uniform average of w^{(i→1, l→0)} over l ∈ F.erase i
      intro i
      by_cases hiF : i ∈ F
      · have hwi : w i = (1 : ℝ) / 2 := (Finset.mem_filter.mp hiF).2
        let S := F.erase i
        have hScard : (S.card : ℝ) = (F.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hiF, Nat.cast_sub (by omega)]; simp
        let avg : Fin (2 * k) → ℝ :=
          S.centerMass (fun _ => ((S.card : ℝ)⁻¹))
            (fun l => Function.update (Function.update w i 1) l 0)
        have havg_mem : avg ∈ iterClosure lsPlusClosure t (bisubmodularRk k).polytope := by
          refine hconv_t.centerMass_mem (fun _ _ => inv_nonneg.mpr (by rw [hScard]; exact le_of_lt hFm1_pos))
            (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by rw [hScard]; exact ne_of_gt hFm1_pos)]; norm_num)
            (fun l hl => ?_)
          have hlF : l ∈ F := Finset.mem_of_mem_erase hl
          have hli : i ≠ l := (Finset.ne_of_mem_erase hl).symm
          exact ih (by omega) (uLayer_swap_mem ht hw hwi (Finset.mem_filter.mp hlF).2 hli)
        refine ⟨avg, havg_mem, fun j => ?_⟩
        have hsumw : ∑ _l ∈ S, ((S.card : ℝ)⁻¹) = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by rw [hScard]; exact ne_of_gt hFm1_pos)]
        simp only [avg, Finset.centerMass, hsumw, inv_one, one_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · rw [hji]
          have hterm : ∀ l ∈ S, ((S.card : ℝ)⁻¹) * Function.update (Function.update w i 1) l 0 i =
              (S.card : ℝ)⁻¹ := fun l hl => by
            have hne : i ≠ l := (Finset.ne_of_mem_erase hl).symm
            simp [Function.update_of_ne hne]
          rw [Finset.sum_congr rfl hterm, hsumw, hdiag_i i, hwi, mul_one]
        · by_cases hjF : j ∈ F
          · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hji, hjF⟩
            have hwj : w j = (1 : ℝ) / 2 := (Finset.mem_filter.mp hjF).2
            have hterm : ∑ l ∈ S, ((S.card : ℝ)⁻¹) * Function.update (Function.update w i 1) l 0 j =
                (((S.card : ℝ) - 1) / (S.card : ℝ)) * (1 / 2) := by
              rw [← Finset.add_sum_erase _ _ hjS]
              rw [Function.update_self, mul_zero, zero_add]
              have hrest : ∀ l ∈ S.erase j,
                  ((S.card : ℝ)⁻¹) * Function.update (Function.update w i 1) l 0 j =
                    ((S.card : ℝ)⁻¹) * (1 / 2) := fun l hl => by
                have hne1 : j ≠ l := (Finset.ne_of_mem_erase hl).symm
                simp [Function.update_of_ne hne1, Function.update_of_ne hji, hwj]
              rw [Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
                Finset.card_erase_of_mem hjS, Nat.cast_sub (by have : S.card = F.card - 1 := Finset.card_erase_of_mem hiF; omega)]
              push_cast; ring
            rw [hterm, hScard, hY_apply]
            simp only [v0, Z, hjF, hiF, and_self, ite_true, hji, ite_false, α, hwi, hwj]
            have hne1 : (F.card : ℝ) ≠ 0 := ne_of_gt hF_pos
            have hne2 : (F.card : ℝ) - 1 ≠ 0 := ne_of_gt hFm1_pos
            field_simp; ring
          · have hterm : ∀ l ∈ S, ((S.card : ℝ)⁻¹) * Function.update (Function.update w i 1) l 0 j =
                ((S.card : ℝ)⁻¹) * w j := fun l hl => by
              have hne1 : j ≠ l := fun h => hjF (h ▸ Finset.mem_of_mem_erase hl)
              simp [Function.update_of_ne hne1, Function.update_of_ne hji]
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsumw, one_mul, hY_apply]
            simp only [v0, Z, hjF, false_and, ite_false, add_zero]
            ring
      · refine ⟨w, hwt, fun j => ?_⟩
        rw [hY_apply]
        simp only [v0, Z, hiF, and_false, ite_false, add_zero]
        ring
    · -- Column 0 - i: uniform average of w^{(l→1, i→0)} over l ∈ F.erase i
      intro i
      by_cases hiF : i ∈ F
      · have hwi : w i = (1 : ℝ) / 2 := (Finset.mem_filter.mp hiF).2
        let S := F.erase i
        have hScard : (S.card : ℝ) = (F.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hiF, Nat.cast_sub (by omega)]; simp
        let avg : Fin (2 * k) → ℝ :=
          S.centerMass (fun _ => ((S.card : ℝ)⁻¹))
            (fun l => Function.update (Function.update w l 1) i 0)
        have havg_mem : avg ∈ iterClosure lsPlusClosure t (bisubmodularRk k).polytope := by
          refine hconv_t.centerMass_mem (fun _ _ => inv_nonneg.mpr (by rw [hScard]; exact le_of_lt hFm1_pos))
            (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by rw [hScard]; exact ne_of_gt hFm1_pos)]; norm_num)
            (fun l hl => ?_)
          have hlF : l ∈ F := Finset.mem_of_mem_erase hl
          have hli : l ≠ i := Finset.ne_of_mem_erase hl
          exact ih (by omega) (uLayer_swap_mem ht hw (Finset.mem_filter.mp hlF).2 hwi hli)
        refine ⟨avg, havg_mem, fun j => ?_⟩
        have hsumw : ∑ _l ∈ S, ((S.card : ℝ)⁻¹) = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by rw [hScard]; exact ne_of_gt hFm1_pos)]
        simp only [avg, Finset.centerMass, hsumw, inv_one, one_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · rw [hji]
          have hterm : ∀ l ∈ S, ((S.card : ℝ)⁻¹) * Function.update (Function.update w l 1) i 0 i = 0 :=
            fun l _ => by simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero, mul_zero, hdiag_i i, hY_apply]
          simp [v0, Z]
        · by_cases hjF : j ∈ F
          · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hji, hjF⟩
            have hwj : w j = (1 : ℝ) / 2 := (Finset.mem_filter.mp hjF).2
            have hterm : ∑ l ∈ S, ((S.card : ℝ)⁻¹) * Function.update (Function.update w l 1) i 0 j =
                ((S.card : ℝ)⁻¹) * (1 + ((S.card : ℝ) - 1) * (1 / 2)) := by
              rw [← Finset.add_sum_erase _ _ hjS]
              rw [Function.update_of_ne hji, Function.update_self, mul_one]
              have hrest : ∀ l ∈ S.erase j,
                  ((S.card : ℝ)⁻¹) * Function.update (Function.update w l 1) i 0 j =
                    ((S.card : ℝ)⁻¹) * (1 / 2) := fun l hl => by
                have hne1 : j ≠ l := (Finset.ne_of_mem_erase hl).symm
                simp [Function.update_of_ne hji, Function.update_of_ne hne1, hwj]
              rw [Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
                Finset.card_erase_of_mem hjS, Nat.cast_sub (by have : S.card = F.card - 1 := Finset.card_erase_of_mem hiF; omega)]
              push_cast; ring
            rw [hterm, hScard, hY_apply, hY_apply]
            simp only [v0, Z, hjF, hiF, and_self, ite_true, hji, ite_false, α, hwi, hwj, add_zero]
            have hne1 : (F.card : ℝ) ≠ 0 := ne_of_gt hF_pos
            have hne2 : (F.card : ℝ) - 1 ≠ 0 := ne_of_gt hFm1_pos
            field_simp; ring
          · have hterm : ∀ l ∈ S, ((S.card : ℝ)⁻¹) * Function.update (Function.update w l 1) i 0 j =
                ((S.card : ℝ)⁻¹) * w j := fun l hl => by
              have hne1 : j ≠ l := fun h => hjF (h ▸ Finset.mem_of_mem_erase hl)
              simp [Function.update_of_ne hji, Function.update_of_ne hne1]
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsumw, one_mul, hY_apply, hY_apply]
            simp only [v0, Z, hjF, false_and, ite_false, add_zero]
            ring
      · refine ⟨w, hwt, fun j => ?_⟩
        rw [hY_apply, hY_apply]
        simp only [v0, Z, hiF, and_false, ite_false, add_zero]
        ring

private lemma halfVec_mem_uLayer (k : ℕ) : halfVec (2 * k) ∈ uLayer k (k - 1) := by
  refine ⟨fun _ => Or.inr (Or.inl rfl), ?_, ?_⟩
  · have h : (Finset.univ.filter fun i : Fin (2 * k) => halfVec (2 * k) i = 1) = ∅ := by
      ext i; simp [halfVec]
    simp [h]
  · have h : (Finset.univ.filter fun i : Fin (2 * k) => halfVec (2 * k) i = 0) = ∅ := by
      ext i; simp [halfVec]
    simp [h]

/-! ### Part 4: Uniform `k`-subset moments for `SA` (`≥ k`) and Lasserre (`≥ max(1, ⌊4k/5⌋)`) -/

private def sliceOmega (k : ℕ) : Finset (Finset (Fin (2 * k))) :=
  Finset.powersetCard k Finset.univ

private def sliceMom (k : ℕ) (A : Finset (Fin (2 * k))) : ℝ :=
  (((sliceOmega k).card : ℝ)⁻¹) * ∑ S ∈ sliceOmega k, if A ⊆ S then (1 : ℝ) else 0

private lemma sliceOmega_card_pos (k : ℕ) : 0 < (sliceOmega k).card := by
  rw [sliceOmega, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Nat.choose_pos (by omega)

private lemma sliceMom_empty (k : ℕ) : sliceMom k ∅ = 1 := by
  unfold sliceMom
  simp [inv_mul_cancel₀ (ne_of_gt (show (0 : ℝ) < ((sliceOmega k).card : ℝ) by exact_mod_cast sliceOmega_card_pos k))]

private lemma sliceMom_saExpr (k : ℕ) (g : AffineIneq (2 * k))
    (I J : Finset (Fin (2 * k))) :
    saExpr g (sliceMom k) I J =
      (((sliceOmega k).card : ℝ)⁻¹) *
        ∑ S ∈ (sliceOmega k).filter (fun S => I ⊆ S ∧ Disjoint S J),
          g.eval (fun i => if i ∈ S then 1 else 0) := by
  classical
  have hind : ∀ (S : Finset (Fin (2 * k))) (A : Finset (Fin (2 * k))),
      (if A ⊆ S then (1 : ℝ) else 0) = ∏ i ∈ A, (if i ∈ S then (1 : ℝ) else 0) := by
    intro S A
    by_cases hAS : A ⊆ S
    · rw [if_pos hAS]; symm; exact Finset.prod_eq_one fun i hi => if_pos (hAS hi)
    · rw [if_neg hAS]
      obtain ⟨i₀, hi₀A, hi₀S⟩ := Finset.not_subset.mp hAS
      symm; exact Finset.prod_eq_zero hi₀A (if_neg hi₀S)
  have hinner : ∀ K ∈ J.powerset,
      g.d * sliceMom k (I ∪ K) - ∑ r : Fin (2 * k), g.a r * sliceMom k (I ∪ K ∪ {r}) =
        (((sliceOmega k).card : ℝ)⁻¹) *
          ∑ S ∈ sliceOmega k,
            (if I ⊆ S then (1 : ℝ) else 0) * (∏ j ∈ K, if j ∈ S then (1 : ℝ) else 0) *
              g.eval (fun i => if i ∈ S then 1 else 0) := by
    intro K _
    simp only [sliceMom, AffineIneq.eval]
    have h2 : ∑ r : Fin (2 * k), g.a r * ((((sliceOmega k).card : ℝ)⁻¹) *
          ∑ S ∈ sliceOmega k, if I ∪ K ∪ {r} ⊆ S then (1 : ℝ) else 0) =
        (((sliceOmega k).card : ℝ)⁻¹) * ∑ S ∈ sliceOmega k,
          (∑ r : Fin (2 * k), g.a r * (if r ∈ S then (1 : ℝ) else 0)) *
            (if I ∪ K ⊆ S then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      trans ∑ r : Fin (2 * k), ∑ S ∈ sliceOmega k,
          (((sliceOmega k).card : ℝ)⁻¹) * (g.a r * (if r ∈ S then (1 : ℝ) else 0)) *
            (if I ∪ K ⊆ S then (1 : ℝ) else 0)
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hIK : I ∪ K ⊆ S <;> by_cases hr : r ∈ S <;>
          simp [Finset.insert_subset_iff, Finset.union_subset_iff, hIK, hr] <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    rw [h2, ← mul_assoc, mul_comm g.d _, mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← hind S K]
    by_cases hI : I ⊆ S <;> by_cases hK : K ⊆ S <;> simp [Finset.union_subset_iff, hI, hK] <;> ring
  unfold saExpr
  calc ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * (g.d * sliceMom k (I ∪ K) - ∑ r, g.a r * sliceMom k (I ∪ K ∪ {r}))
      = ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * ((((sliceOmega k).card : ℝ)⁻¹) *
          ∑ S ∈ sliceOmega k,
            (if I ⊆ S then (1 : ℝ) else 0) * (∏ j ∈ K, if j ∈ S then (1 : ℝ) else 0) *
              g.eval (fun i => if i ∈ S then 1 else 0)) :=
        Finset.sum_congr rfl fun K hK => by rw [hinner K hK]
    _ = (((sliceOmega k).card : ℝ)⁻¹) * ∑ S ∈ sliceOmega k,
          (if I ⊆ S then (1 : ℝ) else 0) *
          (∏ j ∈ J, (1 - if j ∈ S then (1 : ℝ) else 0)) *
          g.eval (fun i => if i ∈ S then 1 else 0) := by
        rw [Finset.mul_sum]
        trans ∑ K ∈ J.powerset, ∑ S ∈ sliceOmega k,
            (((sliceOmega k).card : ℝ)⁻¹) *
              ((if I ⊆ S then (1 : ℝ) else 0) *
               ((-1 : ℝ) ^ K.card * ∏ j ∈ K, if j ∈ S then (1 : ℝ) else 0) *
               g.eval (fun i => if i ∈ S then 1 else 0))
        · refine Finset.sum_congr rfl fun K _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          have hprod : ∏ j ∈ J, (1 - if j ∈ S then (1 : ℝ) else 0) =
              ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card * ∏ j ∈ K, if j ∈ S then (1 : ℝ) else 0 := by
            have h1 := Finset.prod_add (fun j => -(if j ∈ S then (1 : ℝ) else 0)) (fun _ : Fin (2 * k) => (1 : ℝ)) J
            have hsub : ∏ j ∈ J, (1 - if j ∈ S then (1 : ℝ) else 0) =
                ∏ j ∈ J, (-(if j ∈ S then (1 : ℝ) else 0) + 1) :=
              Finset.prod_congr rfl fun j _ => by ring
            rw [hsub, h1]
            refine Finset.sum_congr rfl fun K _ => by simp [Finset.prod_neg]
          rw [hprod, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    _ = (((sliceOmega k).card : ℝ)⁻¹) *
          ∑ S ∈ (sliceOmega k).filter (fun S => I ⊆ S ∧ Disjoint S J),
            g.eval (fun i => if i ∈ S then 1 else 0) := by
        congr 1
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hJind : ∏ j ∈ J, (1 - if j ∈ S then (1 : ℝ) else 0) = if Disjoint S J then 1 else 0 := by
          by_cases hdisj : Disjoint S J
          · rw [if_pos hdisj]
            exact Finset.prod_eq_one fun j hj => by
              have hnot : j ∉ S := Finset.disjoint_right.mp hdisj hj
              simp [hnot]
          · rw [if_neg hdisj]
            rw [Finset.not_disjoint_iff] at hdisj
            obtain ⟨j₀, hj₀S, hj₀J⟩ := hdisj
            exact Finset.prod_eq_zero hj₀J (by simp [hj₀S])
        rw [hJind]
        by_cases hI : I ⊆ S <;> by_cases hD : Disjoint S J <;> simp [hI, hD]

private lemma bisubmodularRk_sa_nonempty (k : ℕ) (hk : 1 ≤ k) :
    (fun i => sliceMom k {i}) ∈ saSet (bisubmodularRk k) (k - 1) := by
  classical
  refine ⟨sliceMom k, sliceMom_empty k, fun _ => rfl, ?_, ?_⟩
  · intro g hg I J hdisj hcard
    rw [sliceMom_saExpr]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    simp only [Relaxation01.allIneqs, List.mem_append] at hg
    rcases hg with hbox | hineq
    · refine Finset.sum_nonneg fun S _ => ?_
      simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hbox
      obtain ⟨i, rfl | rfl⟩ := hbox
      · by_cases hi : i ∈ S <;> simp [AffineIneq.eval, AffineIneq.boxLower, hi]
      · by_cases hi : i ∈ S <;> simp [AffineIneq.eval, AffineIneq.boxUpper, hi]
    · simp only [bisubmodularRk, parOpp, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and] at hineq
      obtain ⟨T, hTpar, rfl⟩ := hineq
      have heval_S : ∀ S ∈ sliceOmega k,
          ({ d := (T.card : ℝ) - 1, a := fun i => if i ∈ T then 1 else -1 } : AffineIneq (2 * k)).eval
            (fun i => if i ∈ S then 1 else 0) = (k : ℝ) + (T.card : ℝ) - 1 - 2 * ((S ∩ T).card : ℝ) := by
        intro S hS
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        simp only [AffineIneq.eval]
        have hsum : ∑ i : Fin (2 * k), (if i ∈ T then (1 : ℝ) else -1) * (if i ∈ S then 1 else 0) =
            2 * ((S ∩ T).card : ℝ) - (k : ℝ) := by
          have h1 : ∀ i : Fin (2 * k), (if i ∈ T then (1 : ℝ) else -1) * (if i ∈ S then 1 else 0) =
              (if i ∈ S ∩ T then (2 : ℝ) else 0) - (if i ∈ S then (1 : ℝ) else 0) := fun i => by
            by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT] <;> ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
          have h2 : ∑ i : Fin (2 * k), (if i ∈ S ∩ T then (2 : ℝ) else 0) = 2 * ((S ∩ T).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]; ring
          rw [h2, hScard]
        rw [hsum]; ring
      by_cases hTk : T.card = k
      · -- Critical case |T| = k
        set ΩIJ := (sliceOmega k).filter fun S => I ⊆ S ∧ Disjoint S J
        have hsum_eq : ∑ S ∈ ΩIJ, ({ d := (T.card : ℝ) - 1, a := fun i => if i ∈ T then 1 else -1 } : AffineIneq (2 * k)).eval
            (fun i => if i ∈ S then 1 else 0) =
            (ΩIJ.card : ℝ) * (2 * (k : ℝ) - 1) - 2 * ∑ S ∈ ΩIJ, ((S ∩ T).card : ℝ) := by
          have hcongr : ∀ S ∈ ΩIJ,
              ({ d := (T.card : ℝ) - 1, a := fun i => if i ∈ T then 1 else -1 } : AffineIneq (2 * k)).eval
                (fun i => if i ∈ S then 1 else 0) = (2 * (k : ℝ) - 1) - 2 * ((S ∩ T).card : ℝ) := by
            intro S hS
            rw [heval_S S (Finset.mem_filter.mp hS).1, hTk]; ring
          rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
        rw [hsum_eq]
        -- Bijection ΩIJ ≃ powersetCard u U where U = univ \ (I ∪ J), u = k - |I|, v = k - |J|
        set U := (Finset.univ : Finset (Fin (2 * k))) \ (I ∪ J)
        set u := k - I.card
        set v := k - J.card
        have hu1 : 1 ≤ u := by omega
        have hv1 : 1 ≤ v := by omega
        have hUcard : U.card = u + v := by
          have h1 : (I ∪ J).card = I.card + J.card := Finset.card_union_of_disjoint hdisj
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h1]
          omega
        have hΩIJ_card : ΩIJ.card = U.card.choose u := by
          have hbij : ΩIJ.card = (U.powersetCard u).card := by
            refine Finset.card_bij (fun S _ => S \ I) ?_ ?_ ?_
            · intro S hS
              obtain ⟨hSOm, hIS, hSJ⟩ := Finset.mem_filter.mp hS
              have hScard : S.card = k := (Finset.mem_powersetCard.mp hSOm).2
              rw [Finset.mem_powersetCard]
              refine ⟨fun x hx => ?_, by rw [Finset.card_sdiff_of_subset hIS, hScard]⟩
              obtain ⟨hxS, hxI⟩ := Finset.mem_sdiff.mp hx
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
                (Finset.mem_union.mp h).elim hxI (Finset.disjoint_left.mp hSJ hxS)⟩
            · intro S₁ hS₁ S₂ hS₂ heq
              have h1 := (Finset.mem_filter.mp hS₁).2.1
              have h2 := (Finset.mem_filter.mp hS₂).2.1
              rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
            · intro R hR
              obtain ⟨hRU, hRcard⟩ := Finset.mem_powersetCard.mp hR
              have hRI : Disjoint R I := Finset.disjoint_left.mpr fun x hxR hxI =>
                (Finset.mem_sdiff.mp (hRU hxR)).2 (Finset.mem_union_left J hxI)
              have hRJ : Disjoint R J := Finset.disjoint_left.mpr fun x hxR hxJ =>
                (Finset.mem_sdiff.mp (hRU hxR)).2 (Finset.mem_union_right I hxJ)
              refine ⟨R ∪ I, ?_, by rw [Finset.union_sdiff_cancel_right hRI]⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
                Finset.subset_union_right, Finset.disjoint_union_left.mpr ⟨hRJ, hdisj⟩⟩
              rw [Finset.card_union_of_disjoint hRI, hRcard]; omega
          rw [hbij, Finset.card_powersetCard]
        -- For each e ∈ U, count of S ∈ ΩIJ with e ∈ S is (U.card - 1).choose (u - 1)
        have hcount_e : ∀ e ∈ U, (ΩIJ.filter fun S => e ∈ S).card = (U.card - 1).choose (u - 1) := by
          intro e heU
          have hbij : (ΩIJ.filter fun S => e ∈ S).card = ((U.erase e).powersetCard (u - 1)).card := by
            refine Finset.card_bij (fun S _ => (S \ I).erase e) ?_ ?_ ?_
            · intro S hS
              obtain ⟨hSΩ, heS⟩ := Finset.mem_filter.mp hS
              obtain ⟨hSOm, hIS, hSJ⟩ := Finset.mem_filter.mp hSΩ
              have hScard : S.card = k := (Finset.mem_powersetCard.mp hSOm).2
              have heI : e ∉ I := fun h => (Finset.mem_sdiff.mp heU).2 (Finset.mem_union_left J h)
              have heSI : e ∈ S \ I := Finset.mem_sdiff.mpr ⟨heS, heI⟩
              rw [Finset.mem_powersetCard]
              refine ⟨fun x hx => ?_, by rw [Finset.card_erase_of_mem heSI, Finset.card_sdiff_of_subset hIS, hScard]⟩
              obtain ⟨hxe, hxSI⟩ := Finset.mem_erase.mp hx
              obtain ⟨hxS, hxI⟩ := Finset.mem_sdiff.mp hxSI
              exact Finset.mem_erase.mpr ⟨hxe, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
                (Finset.mem_union.mp h).elim hxI (Finset.disjoint_left.mp hSJ hxS)⟩⟩
            · intro S₁ hS₁ S₂ hS₂ heq
              have h1 := Finset.mem_filter.mp hS₁
              have h2 := Finset.mem_filter.mp hS₂
              have hI1 := (Finset.mem_filter.mp h1.1).2.1
              have hI2 := (Finset.mem_filter.mp h2.1).2.1
              have heI : e ∉ I := fun h => (Finset.mem_sdiff.mp heU).2 (Finset.mem_union_left J h)
              have he1 : e ∈ S₁ \ I := Finset.mem_sdiff.mpr ⟨h1.2, heI⟩
              have he2 : e ∈ S₂ \ I := Finset.mem_sdiff.mpr ⟨h2.2, heI⟩
              have hsd : S₁ \ I = S₂ \ I := by
                rw [← Finset.insert_erase he1, ← Finset.insert_erase he2, heq]
              rw [← Finset.sdiff_union_of_subset hI1, ← Finset.sdiff_union_of_subset hI2, hsd]
            · intro R hR
              obtain ⟨hRU, hRcard⟩ := Finset.mem_powersetCard.mp hR
              have heR : e ∉ R := fun h => (Finset.mem_erase.mp (hRU h)).1 rfl
              have hRsub : insert e R ⊆ U := Finset.insert_subset heU (hRU.trans (Finset.erase_subset e U))
              have hRI : Disjoint (insert e R) I := Finset.disjoint_left.mpr fun x hxR hxI =>
                (Finset.mem_sdiff.mp (hRsub hxR)).2 (Finset.mem_union_left J hxI)
              have hRJ : Disjoint (insert e R) J := Finset.disjoint_left.mpr fun x hxR hxJ =>
                (Finset.mem_sdiff.mp (hRsub hxR)).2 (Finset.mem_union_right I hxJ)
              refine ⟨insert e R ∪ I, ?_, ?_⟩
              · rw [Finset.mem_filter, Finset.mem_filter]
                refine ⟨⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
                  Finset.subset_union_right, Finset.disjoint_union_left.mpr ⟨hRJ, hdisj⟩⟩,
                  Finset.mem_union_left I (Finset.mem_insert_self e R)⟩
                rw [Finset.card_union_of_disjoint hRI, Finset.card_insert_of_notMem heR, hRcard]; omega
              · rw [Finset.union_sdiff_cancel_right hRI, Finset.erase_insert heR]
          rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem heU]
        -- Compute ∑_{S ∈ ΩIJ} |S ∩ T|
        set A := T ∩ I
        set B := T ∩ J
        set C := T \ (I ∪ J)
        have hT_part : A.card + B.card + C.card = k := by
          have h1 : (T ∩ (I ∪ J)).card + C.card = T.card := by
            rw [add_comm]; exact Finset.card_sdiff_add_card_inter T (I ∪ J)
          have h2 : T ∩ (I ∪ J) = A ∪ B := Finset.inter_union_distrib_left T I J
          have h3 : Disjoint A B := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
          rw [h2, Finset.card_union_of_disjoint h3] at h1
          omega
        have hsum_ST : ∑ S ∈ ΩIJ, ((S ∩ T).card : ℝ) =
            (A.card : ℝ) * (ΩIJ.card : ℝ) + (C.card : ℝ) * (((U.card - 1).choose (u - 1) : ℕ) : ℝ) := by
          have h1 : ∑ S ∈ ΩIJ, ((S ∩ T).card : ℝ) =
              ∑ e ∈ T, ((ΩIJ.filter fun S => e ∈ S).card : ℝ) := by
            have h2 : ∀ S ∈ ΩIJ, ((S ∩ T).card : ℝ) = ∑ e ∈ T, if e ∈ S then (1 : ℝ) else 0 := fun S _ => by
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
            rw [Finset.sum_congr rfl h2, Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => by simp [Finset.sum_boole]
          rw [h1]
          have hsplitT : T = A ∪ B ∪ C := by
            ext e; simp only [A, B, C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          have hdAB : Disjoint A B := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
          have hdABC : Disjoint (A ∪ B) C := by
            rw [Finset.disjoint_left]; intro e h1 h2
            simp only [A, B, C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at h1 h2
            rcases h1 with h | h
            · exact h2.2 (Or.inl h.2)
            · exact h2.2 (Or.inr h.2)
          rw [hsplitT, Finset.sum_union hdABC, Finset.sum_union hdAB]
          have hA : ∑ e ∈ A, ((ΩIJ.filter fun S => e ∈ S).card : ℝ) = (A.card : ℝ) * (ΩIJ.card : ℝ) := by
            have hterm : ∀ e ∈ A, (ΩIJ.filter fun S => e ∈ S) = ΩIJ := fun e he =>
              Finset.filter_true_of_mem fun S hS => (Finset.mem_filter.mp hS).2.1 (Finset.mem_inter.mp he).2
            rw [Finset.sum_congr rfl fun e he => by rw [hterm e he], Finset.sum_const, nsmul_eq_mul]
          have hB : ∑ e ∈ B, ((ΩIJ.filter fun S => e ∈ S).card : ℝ) = 0 := by
            refine Finset.sum_eq_zero fun e he => ?_
            have hemp : (ΩIJ.filter fun S => e ∈ S) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro S hS heS
              exact Finset.disjoint_left.mp (Finset.mem_filter.mp hS).2.2 heS (Finset.mem_inter.mp he).2
            simp [hemp]
          have hC : ∑ e ∈ C, ((ΩIJ.filter fun S => e ∈ S).card : ℝ) =
              (C.card : ℝ) * (((U.card - 1).choose (u - 1) : ℕ) : ℝ) := by
            have hterm : ∀ e ∈ C, ((ΩIJ.filter fun S => e ∈ S).card : ℝ) =
                (((U.card - 1).choose (u - 1) : ℕ) : ℝ) := fun e he => by
              have heU : e ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp he).2⟩
              exact_mod_cast hcount_e e heU
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          rw [hA, hB, hC, add_zero]
        -- Absorption identity: U.card * (U.card - 1).choose (u - 1) = u * U.card.choose u
        have habsorb : ((u + v : ℕ) : ℝ) * (((U.card - 1).choose (u - 1) : ℕ) : ℝ) =
            (u : ℝ) * (ΩIJ.card : ℝ) := by
          rw [hΩIJ_card, ← hUcard]
          have hnat : U.card * (U.card - 1).choose (u - 1) = u * U.card.choose u := by
            have hU1 : 1 ≤ U.card := by omega
            have h := Nat.add_one_mul_choose_eq (U.card - 1) (u - 1)
            rw [Nat.sub_add_cancel hU1, Nat.sub_add_cancel hu1] at h
            linarith
          exact_mod_cast hnat
        have huv_pos : (0 : ℝ) < ((u + v : ℕ) : ℝ) := by positivity
        have hΩ_nn : (0 : ℝ) ≤ (ΩIJ.card : ℝ) := Nat.cast_nonneg _
        -- Multiply goal by (u + v) > 0 to avoid division!
        suffices hmul : 0 ≤ ((u + v : ℕ) : ℝ) *
            ((ΩIJ.card : ℝ) * (2 * (k : ℝ) - 1) - 2 * ∑ S ∈ ΩIJ, ((S ∩ T).card : ℝ)) by
          nlinarith
        have hmul_eq : ((u + v : ℕ) : ℝ) *
            ((ΩIJ.card : ℝ) * (2 * (k : ℝ) - 1) -
              2 * ((A.card : ℝ) * (ΩIJ.card : ℝ) + (C.card : ℝ) * (((U.card - 1).choose (u - 1) : ℕ) : ℝ))) =
            ((u + v : ℕ) : ℝ) * ((ΩIJ.card : ℝ) * (2 * (k : ℝ) - 1)) -
              2 * (((u + v : ℕ) : ℝ) * ((A.card : ℝ) * (ΩIJ.card : ℝ)) +
                (C.card : ℝ) * (((u + v : ℕ) : ℝ) * (((U.card - 1).choose (u - 1) : ℕ) : ℝ))) := by ring
        rw [hsum_ST, hmul_eq, habsorb]
        have hfactor : ((u + v : ℕ) : ℝ) * ((ΩIJ.card : ℝ) * (2 * (k : ℝ) - 1)) -
            2 * (((u + v : ℕ) : ℝ) * ((A.card : ℝ) * (ΩIJ.card : ℝ)) + (C.card : ℝ) * ((u : ℝ) * (ΩIJ.card : ℝ))) =
            (ΩIJ.card : ℝ) * (((u + v : ℕ) : ℝ) * (2 * (k : ℝ) - 1 - 2 * (A.card : ℝ)) - 2 * (C.card : ℝ) * (u : ℝ)) := by
          ring
        rw [hfactor]
        refine mul_nonneg hΩ_nn ?_
        -- Algebra: 2k - 1 - 2A = 2B + 2C - 1, so (u+v)(2B + 2C - 1) - 2Cu = 2B(u+v) + 2Cv - (u+v)
        have hABC_R : (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) = (k : ℝ) := by exact_mod_cast hT_part
        have hrew : ((u + v : ℕ) : ℝ) * (2 * (k : ℝ) - 1 - 2 * (A.card : ℝ)) - 2 * (C.card : ℝ) * (u : ℝ) =
            2 * (B.card : ℝ) * ((u + v : ℕ) : ℝ) + 2 * (C.card : ℝ) * (v : ℝ) - ((u + v : ℕ) : ℝ) := by
          push_cast; rw [← hABC_R]; ring
        rw [hrew]
        by_cases hB0 : B.card = 0
        · -- B = 0 ⟹ C = k - A ≥ k - |I| = u, and 2 u v ≥ u + v since u, v ≥ 1 and u + v ≥ 2!
          have hCu : u ≤ C.card := by
            have hAI : A.card ≤ I.card := Finset.card_le_card Finset.inter_subset_right
            omega
          have hCu_R : (u : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hCu
          have hu_R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
          have hv_R : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
          have huv_ineq : (u : ℝ) + (v : ℝ) ≤ 2 * (u : ℝ) * (v : ℝ) := by nlinarith
          push_cast
          nlinarith
        · have hB1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hB0)
          have hCv : 0 ≤ (C.card : ℝ) * (v : ℝ) := by positivity
          nlinarith
      · -- Non-critical case |T| ≠ k: pointwise ≥ 1 ≥ 0!
        refine Finset.sum_nonneg fun S hS => ?_
        have hSOm := (Finset.mem_filter.mp hS).1
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hSOm).2
        rw [heval_S S hSOm]
        have hle1 : (S ∩ T).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hScard)
        have hle2 : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
        have hgap : k + 2 ≤ T.card ∨ T.card + 2 ≤ k := by omega
        rcases hgap with h1 | h2
        · have h1R : (k : ℝ) + 2 ≤ (T.card : ℝ) := by exact_mod_cast h1
          have hle1R : ((S ∩ T).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle1
          linarith
        · have h2R : (T.card : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast h2
          have hle2R : ((S ∩ T).card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hle2
          linarith
  · -- Defining equation ∑ x_i = k vanishes identically on sliceOmega k
    intro h hh I J _ _
    simp only [bisubmodularRk, List.mem_singleton] at hh
    subst hh
    rw [sliceMom_saExpr]
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun S hS => ?_
    have hScard : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    simp only [AffineIneq.eval, one_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hScard, sub_self]

/-! ### Part 5: Finite-difference vanishing and Lasserre lower bound on `R_k` -/

/-- Forward difference operator `(Δ p)(x) = p(x + 1) - p(x)` strictly lowers `natDegree`
when `natDegree p ≥ 1`. -/
private lemma poly_fin_diff_zero :
    ∀ t : ℕ, ∀ p : Polynomial ℝ, p.natDegree ≤ t →
      ∑ r ∈ Finset.range (t + 2), ((-1 : ℝ) ^ r) * ((t + 1).choose r : ℝ) * p.eval (r : ℝ) = 0 := by
  intro t
  induction t with
  | zero =>
    intro p hp
    have hconst : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
    rw [hconst]
    simp [Finset.sum_range_succ]
  | succ t ih =>
    intro p hp
    -- Define q(X) = p(X + 1) - p(X), which has natDegree ≤ t
    let q : Polynomial ℝ := p.comp (Polynomial.X + Polynomial.C 1) - p
    have hq_deg : q.natDegree ≤ t := by
      by_cases hdeg : p.natDegree = 0
      · have hc := Polynomial.eq_C_of_natDegree_eq_zero hdeg
        have hq0 : q = 0 := by
          simp only [q]
          rw [hc, Polynomial.C_comp, sub_self]
        simp [hq0]
      · have hle : p.natDegree ≤ t + 1 := hp
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro d hd
        have hcomp_deg : (p.comp (Polynomial.X + Polynomial.C 1)).natDegree = p.natDegree := by
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
        by_cases hdt : d = p.natDegree
        · -- Leading coefficient of p(X + 1) equals leading coefficient of p!
          rw [Polynomial.coeff_sub, hdt]
          have hlead : (p.comp (Polynomial.X + Polynomial.C 1)).leadingCoeff = p.leadingCoeff := by
            rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; omega),
              Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
          simp only [Polynomial.leadingCoeff, hcomp_deg] at hlead
          linarith
        · have hgt : p.natDegree < d := by omega
          rw [Polynomial.coeff_sub,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hcomp_deg]; exact hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt hgt, sub_self]
    have hih := ih q hq_deg
    -- Pascal's identity relates ∑_{r=0}^{t+2} (-1)^r C(t+2, r) p(r) to -∑_{r=0}^{t+1} (-1)^r C(t+1, r) q(r)
    have hq_eval : ∀ r : ℕ, q.eval (r : ℝ) = p.eval ((r + 1 : ℕ) : ℝ) - p.eval (r : ℝ) := fun r => by
      simp [q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
    simp_rw [hq_eval, mul_sub, Finset.sum_sub_distrib] at hih
    have hshift : ∑ r ∈ Finset.range (t + 3), ((-1 : ℝ) ^ r) * ((t + 2).choose r : ℝ) * p.eval (r : ℝ) =
        -(∑ r ∈ Finset.range (t + 2), ((-1 : ℝ) ^ r) * ((t + 1).choose r : ℝ) * p.eval ((r + 1 : ℕ) : ℝ) -
          ∑ r ∈ Finset.range (t + 2), ((-1 : ℝ) ^ r) * ((t + 1).choose r : ℝ) * p.eval (r : ℝ)) := by
      -- Split range (t + 3) = 0 + (1 .. t + 1) + (t + 2)
      conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
      conv_rhs =>
        arg 1
        arg 1
        rw [Finset.sum_range_succ]
      conv_rhs =>
        arg 1
        arg 2
        rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul,
        Nat.cast_zero]
      -- Simplify middle terms via Pascal: C(t+2, r+1) = C(t+1, r) + C(t+1, r+1)
      have hmid : ∑ r ∈ Finset.range (t + 1),
          (-1 : ℝ) ^ (r + 1) * ((t + 2).choose (r + 1) : ℝ) * p.eval ((r + 1 : ℕ) : ℝ) =
          -(∑ r ∈ Finset.range (t + 1), (-1 : ℝ) ^ r * ((t + 1).choose r : ℝ) * p.eval ((r + 1 : ℕ) : ℝ)) +
          ∑ r ∈ Finset.range (t + 1), (-1 : ℝ) ^ (r + 1) * ((t + 1).choose (r + 1) : ℝ) * p.eval ((r + 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring
      rw [hmid]
      -- Handle the top term r = t + 2
      have htop : (-1 : ℝ) ^ (t + 2) = -((-1 : ℝ) ^ (t + 1)) := by rw [pow_succ]; ring
      rw [htop]; ring
    rw [hshift, hih, neg_zero]

/-- Orbit average of `1[A ⊆ S]` on `Ω_r = {S ∈ C(2k, k) : k - |S ∩ T| = r}` is the evaluation
of a polynomial of degree `≤ |A|`. -/
private lemma orbit_indicator_poly (k : ℕ) (T A : Finset (Fin (2 * k))) (hTk : T.card = k) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ A.card ∧
      ∀ r : ℕ, r ≤ k →
        let Ωr := (sliceOmega k).filter fun S => k - (S ∩ T).card = r
        (∑ S ∈ Ωr, if A ⊆ S then (1 : ℝ) else 0) = (Ωr.card : ℝ) * Q.eval (r : ℝ) := by
  classical
  set a := (A ∩ T).card
  set b := (A \ T).card
  have hab : a + b = A.card := by
    have := Finset.card_sdiff_add_card_inter A T; omega
  have hTbar_card : (Finset.univ \ T).card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hTk]; omega
  have ha_le : a ≤ k := (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hTk)
  have hb_le : b ≤ k := by
    have hsub : A \ T ⊆ Finset.univ \ T := Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl
    exact (Finset.card_le_card hsub).trans (le_of_eq hTbar_card)
  -- Construct Q(X) = (∏_{j<a} (k - j))⁻¹ * (∏_{j<b} (k - j))⁻¹ * (∏_{j<a} (k - X - j)) * (∏_{j<b} (X - j))
  let denomA : ℝ := ∏ j ∈ Finset.range a, ((k - j : ℕ) : ℝ)
  let denomB : ℝ := ∏ j ∈ Finset.range b, ((k - j : ℕ) : ℝ)
  let polyA : Polynomial ℝ := ∏ j ∈ Finset.range a, (Polynomial.C ((k - j : ℕ) : ℝ) - Polynomial.X)
  let polyB : Polynomial ℝ := ∏ j ∈ Finset.range b, (Polynomial.X - Polynomial.C (j : ℝ))
  let Q : Polynomial ℝ := Polynomial.C (denomA⁻¹ * denomB⁻¹) * (polyA * polyB)
  have hdenomA_pos : 0 < denomA := Finset.prod_pos fun j hj => by
    have hj' : j < a := Finset.mem_range.mp hj
    have : 0 < k - j := by omega
    exact_mod_cast this
  have hdenomB_pos : 0 < denomB := Finset.prod_pos fun j hj => by
    have hj' : j < b := Finset.mem_range.mp hj
    have : 0 < k - j := by omega
    exact_mod_cast this
  refine ⟨Q, ?_, ?_⟩
  · -- natDegree Q ≤ a + b = A.card
    have hdA : polyA.natDegree ≤ a := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans (by simp)
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hdB : polyB.natDegree ≤ b := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans (by simp)
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    calc Q.natDegree
        ≤ (Polynomial.C (denomA⁻¹ * denomB⁻¹)).natDegree + (polyA * polyB).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (polyA.natDegree + polyB.natDegree) := by
          simp only [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_mul_le
      _ ≤ A.card := by omega
  · intro r hrk Ωr
    -- Count |Ωr| = C(k, k - r) * C(k, r)
    have hΩr_card : Ωr.card = k.choose (k - r) * k.choose r := by
      have hbij : Ωr.card = ((T.powersetCard (k - r)) ×ˢ ((Finset.univ \ T).powersetCard r)).card := by
        refine Finset.card_bij (fun S _ => (S ∩ T, S \ T)) ?_ ?_ ?_
        · intro S hS
          obtain ⟨hSOm, hSr⟩ := Finset.mem_filter.mp hS
          have hScard : S.card = k := (Finset.mem_powersetCard.mp hSOm).2
          have hST_le : (S ∩ T).card ≤ k := (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hTk)
          have hST_card : (S ∩ T).card = k - r := by omega
          have hSd_card : (S \ T).card = r := by
            have := Finset.card_sdiff_add_card_inter S T; omega
          exact Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hST_card⟩,
             Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl, hSd_card⟩⟩
        · intro S₁ _ S₂ _ heq
          have h1 : S₁ ∩ T = S₂ ∩ T := congr_arg Prod.fst heq
          have h2 : S₁ \ T = S₂ \ T := congr_arg Prod.snd heq
          rw [← Finset.sdiff_union_inter S₁ T, ← Finset.sdiff_union_inter S₂ T, h1, h2]
        · intro ⟨P₁, P₂⟩ hP
          obtain ⟨hP1, hP2⟩ := Finset.mem_product.mp hP
          obtain ⟨hP1T, hP1c⟩ := Finset.mem_powersetCard.mp hP1
          obtain ⟨hP2T, hP2c⟩ := Finset.mem_powersetCard.mp hP2
          have hdisj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp (hP2T hx2)).2 (hP1T hx1)
          have hinter : (P₁ ∪ P₂) ∩ T = P₁ := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨h, hxT⟩ => h.elim id (fun hx2 => absurd hxT (Finset.mem_sdiff.mp (hP2T hx2)).2),
              fun hx1 => ⟨Or.inl hx1, hP1T hx1⟩⟩
          have hsdiff : (P₁ ∪ P₂) \ T = P₂ := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun ⟨h, hxT⟩ => h.elim (fun hx1 => absurd (hP1T hx1) hxT) id,
              fun hx2 => ⟨Or.inr hx2, (Finset.mem_sdiff.mp (hP2T hx2)).2⟩⟩
          refine ⟨P₁ ∪ P₂, ?_, by simp [hinter, hsdiff]⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj, hP1c, hP2c]; omega
          · rw [hinter, hP1c]; omega
      rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hTk, hTbar_card]
    -- Count |{S ∈ Ωr : A ⊆ S}| = C(k - a, k - r - a) * C(k - b, r - b) (when a ≤ k - r ∧ b ≤ r, else 0)
    have hcount_num : (∑ S ∈ Ωr, if A ⊆ S then (1 : ℝ) else 0) =
        if a ≤ k - r ∧ b ≤ r then
          (((k - a).choose (k - r - a) * (k - b).choose (r - b) : ℕ) : ℝ)
        else 0 := by
      rw [Finset.sum_boole]
      split_ifs with hab_le
      · have hbij : (Ωr.filter fun S => A ⊆ S).card =
            (((T \ (A ∩ T)).powersetCard (k - r - a)) ×ˢ
             (((Finset.univ \ T) \ (A \ T)).powersetCard (r - b))).card := by
          refine Finset.card_bij (fun S _ => ((S ∩ T) \ (A ∩ T), (S \ T) \ (A \ T))) ?_ ?_ ?_
          · intro S hS
            obtain ⟨hSΩ, hAS⟩ := Finset.mem_filter.mp hS
            obtain ⟨hSOm, hSr⟩ := Finset.mem_filter.mp hSΩ
            have hScard : S.card = k := (Finset.mem_powersetCard.mp hSOm).2
            have hST_le : (S ∩ T).card ≤ k := (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hTk)
            have hST_card : (S ∩ T).card = k - r := by omega
            have hSd_card : (S \ T).card = r := by
              have := Finset.card_sdiff_add_card_inter S T; omega
            have hAT_sub : A ∩ T ⊆ S ∩ T := Finset.inter_subset_inter_right hAS
            have hAd_sub : A \ T ⊆ S \ T := Finset.sdiff_subset_sdiff hAS subset_rfl
            exact Finset.mem_product.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff Finset.inter_subset_right subset_rfl,
                by rw [Finset.card_sdiff_of_subset hAT_sub, hST_card]⟩,
               Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff
                (Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl) subset_rfl,
                by rw [Finset.card_sdiff_of_subset hAd_sub, hSd_card]⟩⟩
          · intro S₁ hS₁ S₂ hS₂ heq
            have hAS1 := (Finset.mem_filter.mp hS₁).2
            have hAS2 := (Finset.mem_filter.mp hS₂).2
            have h1 : (S₁ ∩ T) \ (A ∩ T) = (S₂ ∩ T) \ (A ∩ T) := congr_arg Prod.fst heq
            have h2 : (S₁ \ T) \ (A \ T) = (S₂ \ T) \ (A \ T) := congr_arg Prod.snd heq
            have hST_eq : S₁ ∩ T = S₂ ∩ T := by
              rw [← Finset.sdiff_union_of_subset (Finset.inter_subset_inter_right hAS1),
                ← Finset.sdiff_union_of_subset (Finset.inter_subset_inter_right hAS2), h1]
            have hSd_eq : S₁ \ T = S₂ \ T := by
              rw [← Finset.sdiff_union_of_subset (Finset.sdiff_subset_sdiff hAS1 subset_rfl),
                ← Finset.sdiff_union_of_subset (Finset.sdiff_subset_sdiff hAS2 subset_rfl), h2]
            rw [← Finset.sdiff_union_inter S₁ T, ← Finset.sdiff_union_inter S₂ T, hST_eq, hSd_eq]
          · intro ⟨R₁, R₂⟩ hR
            obtain ⟨hR1, hR2⟩ := Finset.mem_product.mp hR
            obtain ⟨hR1sub, hR1c⟩ := Finset.mem_powersetCard.mp hR1
            obtain ⟨hR2sub, hR2c⟩ := Finset.mem_powersetCard.mp hR2
            let P₁ := R₁ ∪ (A ∩ T)
            let P₂ := R₂ ∪ (A \ T)
            have hd1 : Disjoint R₁ (A ∩ T) := Finset.disjoint_left.mpr fun x hx =>
              (Finset.mem_sdiff.mp (hR1sub hx)).2
            have hd2 : Disjoint R₂ (A \ T) := Finset.disjoint_left.mpr fun x hx =>
              (Finset.mem_sdiff.mp (hR2sub hx)).2
            have hP1T : P₁ ⊆ T := Finset.union_subset (hR1sub.trans Finset.sdiff_subset) Finset.inter_subset_right
            have hP2T : P₂ ⊆ Finset.univ \ T := Finset.union_subset
              (hR2sub.trans Finset.sdiff_subset) (Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl)
            have hdisj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (hP2T hx2)).2 (hP1T hx1)
            have hinter : (P₁ ∪ P₂) ∩ T = P₁ := by
              ext x; simp only [Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨h, hxT⟩ => h.elim id (fun hx2 => absurd hxT (Finset.mem_sdiff.mp (hP2T hx2)).2),
                fun hx1 => ⟨Or.inl hx1, hP1T hx1⟩⟩
            have hsdiff : (P₁ ∪ P₂) \ T = P₂ := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
              exact ⟨fun ⟨h, hxT⟩ => h.elim (fun hx1 => absurd (hP1T hx1) hxT) id,
                fun hx2 => ⟨Or.inr hx2, (Finset.mem_sdiff.mp (hP2T hx2)).2⟩⟩
            refine ⟨P₁ ∪ P₂, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_filter]
              refine ⟨⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
              · rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hd1,
                  Finset.card_union_of_disjoint hd2, hR1c, hR2c]; omega
              · rw [hinter, Finset.card_union_of_disjoint hd1, hR1c]; omega
              · intro x hxA
                by_cases hxT : x ∈ T
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxA, hxT⟩))
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxA, hxT⟩))
            · simp only [hinter, hsdiff, P₁, P₂, Finset.union_sdiff_cancel_right hd1,
                Finset.union_sdiff_cancel_right hd2]
        have hc1 : (T \ (A ∩ T)).card = k - a := by
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hTk]
        have hc2 : ((Finset.univ \ T) \ (A \ T)).card = k - b := by
          rw [Finset.card_sdiff_of_subset (Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl), hTbar_card]
        rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hc1, hc2]
      · have hemp : (Ωr.filter fun S => A ⊆ S) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro S hS hAS
          obtain ⟨hSOm, hSr⟩ := Finset.mem_filter.mp hS
          have hScard : S.card = k := (Finset.mem_powersetCard.mp hSOm).2
          have hST_le : (S ∩ T).card ≤ k := (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hTk)
          have hST_card : (S ∩ T).card = k - r := by omega
          have hSd_card : (S \ T).card = r := by
            have := Finset.card_sdiff_add_card_inter S T; omega
          have ha_ok : a ≤ k - r := by
            rw [← hST_card]; exact Finset.card_le_card (Finset.inter_subset_inter_right hAS)
          have hb_ok : b ≤ r := by
            rw [← hSd_card]; exact Finset.card_le_card (Finset.sdiff_subset_sdiff hAS subset_rfl)
          exact hab_le ⟨ha_ok, hb_ok⟩
        simp [hemp]
    -- Falling-factorial identity: C(k, s) * ∏_{j<c} (s - j) = (∏_{j<c} (k - j)) * C(k - c, s - c)
    have hfall_id : ∀ (c s : ℕ), c ≤ k → s ≤ k →
        (k.choose s : ℝ) * (∏ j ∈ Finset.range c, ((s : ℝ) - (j : ℝ))) =
          (∏ j ∈ Finset.range c, ((k - j : ℕ) : ℝ)) *
            if c ≤ s then ((k - c).choose (s - c) : ℝ) else 0 := by
      intro c s hck hsk
      by_cases hcs : c ≤ s
      · rw [if_pos hcs]
        have hnat : k.choose s * (∏ j ∈ Finset.range c, (s - j)) =
            (∏ j ∈ Finset.range c, (k - j)) * (k - c).choose (s - c) := by
          induction c with
          | zero => simp
          | succ c ih =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            have h1 := ih (by omega) (by omega)
            have hstep : (k - c).choose (s - c) * (s - c) = (k - c) * (k - (c + 1)).choose (s - (c + 1)) := by
              have hsc1 : 1 ≤ s - c := by omega
              have hkc1 : 1 ≤ k - c := by omega
              have h := Nat.add_one_mul_choose_eq (k - (c + 1)) (s - (c + 1))
              have he1 : k - (c + 1) + 1 = k - c := by omega
              have he2 : s - (c + 1) + 1 = s - c := by omega
              rw [he1, he2] at h
              linarith
            calc k.choose s * ((∏ x ∈ Finset.range c, (s - x)) * (s - c))
                = (k.choose s * ∏ x ∈ Finset.range c, (s - x)) * (s - c) := by ring
              _ = (∏ x ∈ Finset.range c, (k - x)) * ((k - c).choose (s - c) * (s - c)) := by rw [h1]; ring
              _ = (∏ x ∈ Finset.range c, (k - x)) * (k - c) * (k - (c + 1)).choose (s - (c + 1)) := by
                  rw [hstep]; ring
        have hcast : (∏ j ∈ Finset.range c, ((s : ℝ) - (j : ℝ))) =
            ((∏ j ∈ Finset.range c, (s - j) : ℕ) : ℝ) := by
          rw [Nat.cast_prod]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hj' : j < c := Finset.mem_range.mp hj
          rw [Nat.cast_sub (by omega)]
        rw [hcast]
        exact_mod_cast hnat
      · rw [if_neg hcs, mul_zero]
        have hs_in : s ∈ Finset.range c := Finset.mem_range.mpr (by omega)
        have hzero : ∏ j ∈ Finset.range c, ((s : ℝ) - (j : ℝ)) = 0 :=
          Finset.prod_eq_zero hs_in (sub_self _)
        rw [hzero, mul_zero]
    rw [hcount_num, hΩr_card]
    -- Evaluate Q.eval r
    have hQeval : Q.eval (r : ℝ) =
        denomA⁻¹ * denomB⁻¹ *
          (∏ j ∈ Finset.range a, (((k - r : ℕ) : ℝ) - (j : ℝ))) *
          (∏ j ∈ Finset.range b, ((r : ℝ) - (j : ℝ))) := by
      simp only [Q, polyA, polyB, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hA_eq : ∏ j ∈ Finset.range a, (((k - j : ℕ) : ℝ) - (r : ℝ)) =
          ∏ j ∈ Finset.range a, (((k - r : ℕ) : ℝ) - (j : ℝ)) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj' : j < a := Finset.mem_range.mp hj
        rw [Nat.cast_sub (by omega), Nat.cast_sub hrk]; ring
      rw [hA_eq]; ring
    rw [hQeval]
    have hfA := hfall_id a (k - r) ha_le (Nat.sub_le k r)
    have hfB := hfall_id b r hb_le hrk
    have hneA : denomA ≠ 0 := ne_of_gt hdenomA_pos
    have hneB : denomB ≠ 0 := ne_of_gt hdenomB_pos
    have hprod_eq : (k.choose (k - r) * k.choose r : ℝ) *
        (denomA⁻¹ * denomB⁻¹ *
          (∏ j ∈ Finset.range a, (((k - r : ℕ) : ℝ) - (j : ℝ))) *
          (∏ j ∈ Finset.range b, ((r : ℝ) - (j : ℝ)))) =
        (if a ≤ k - r then ((k - a).choose (k - r - a) : ℝ) else 0) *
        (if b ≤ r then ((k - b).choose (r - b) : ℝ) else 0) := by
      have h1 : (k.choose (k - r) * k.choose r : ℝ) *
          (denomA⁻¹ * denomB⁻¹ *
            (∏ j ∈ Finset.range a, (((k - r : ℕ) : ℝ) - (j : ℝ))) *
            (∏ j ∈ Finset.range b, ((r : ℝ) - (j : ℝ)))) =
          denomA⁻¹ * ((k.choose (k - r) : ℝ) * ∏ j ∈ Finset.range a, (((k - r : ℕ) : ℝ) - (j : ℝ))) *
          (denomB⁻¹ * ((k.choose r : ℝ) * ∏ j ∈ Finset.range b, ((r : ℝ) - (j : ℝ)))) := by ring
      rw [h1, hfA, hfB]
      simp only [denomA, denomB] at hneA hneB ⊢
      field_simp
    push_cast at hprod_eq ⊢
    rw [hprod_eq]
    by_cases ha_ok : a ≤ k - r <;> by_cases hb_ok : b ≤ r <;> simp [ha_ok, hb_ok]

/-- Numerical prefactor bound: for `t = 0` or `5 * (t + 1) ≤ 4 * k`,
`∑_{r=1}^{t+1} C(t+1, r)² / ((2r - 1) C(k, r)²) ≤ 1`. -/
private lemma kraw_prefactor_le_one (k t : ℕ) (hk : 1 ≤ k) (ht : t = 0 ∨ 5 * (t + 1) ≤ 4 * k) :
    ∑ r ∈ Finset.Icc 1 (t + 1),
      (((t + 1).choose r : ℝ) ^ 2) / ((2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2) ≤ 1 := by
  by_cases ht0 : t = 0
  · subst ht0
    have hIcc : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc, Finset.sum_singleton]
    simp only [Nat.choose_self, Nat.cast_one, one_pow, Nat.choose_one_right]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hden : (1 : ℝ) ≤ (2 * (1 : ℝ) - 1) * (k : ℝ) ^ 2 := by nlinarith
    exact div_le_one_of_le₀ hden (by linarith)
  · have h54 : 5 * (t + 1) ≤ 4 * k := ht.resolve_left ht0
    have htk : t + 1 ≤ k := by omega
    set x : ℝ := ((t + 1 : ℕ) : ℝ) / (k : ℝ)
    have hx_nn : 0 ≤ x := by positivity
    have hx_le : x ≤ 4 / 5 := by
      simp only [x]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (by linarith : (t + 1) * 5 ≤ 4 * k)
    -- For every 1 ≤ r ≤ t + 1, C(t+1, r) / C(k, r) ≤ x^r
    have hratio : ∀ r ∈ Finset.Icc 1 (t + 1),
        ((t + 1).choose r : ℝ) / (k.choose r : ℝ) ≤ x ^ r := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrt : r ≤ t + 1 := (Finset.mem_Icc.mp hr).2
      have hck_pos : (0 : ℝ) < (k.choose r : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      rw [div_le_iff₀ hck_pos]
      -- Prove (t+1).choose r * k^r ≤ (t+1)^r * k.choose r by induction on r
      have hnat : ∀ s ≤ t + 1, (t + 1).choose s * k ^ s ≤ (t + 1) ^ s * k.choose s := by
        intro s hs
        induction s with
        | zero => simp
        | succ s ihs =>
          have h1 := ihs (by omega)
          -- Multiply by (t + 1 - s) * k ≤ (t + 1) * (k - s)
          have hstep : (t + 1 - s) * k ≤ (t + 1) * (k - s) := by
            have hle_t : s ≤ t + 1 := by omega
            have hle_k : s ≤ k := by omega
            zify [hle_t, hle_k]
            have htkZ : ((t + 1 : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast htk
            nlinarith
          have hch1 : (s + 1) * (t + 1).choose (s + 1) = (t + 1).choose s * (t + 1 - s) := by
            have := Nat.choose_succ_right_eq (t + 1) s; linarith
          have hch2 : (s + 1) * k.choose (s + 1) = k.choose s * (k - s) := by
            have := Nat.choose_succ_right_eq k s; linarith
          have hmul : (s + 1) * ((t + 1).choose (s + 1) * k ^ (s + 1)) ≤
              (s + 1) * ((t + 1) ^ (s + 1) * k.choose (s + 1)) := by
            calc (s + 1) * ((t + 1).choose (s + 1) * k ^ (s + 1))
                = ((s + 1) * (t + 1).choose (s + 1)) * k ^ (s + 1) := by ring
              _ = ((t + 1).choose s * k ^ s) * ((t + 1 - s) * k) := by rw [hch1, pow_succ]; ring
              _ ≤ ((t + 1) ^ s * k.choose s) * ((t + 1) * (k - s)) := Nat.mul_le_mul h1 hstep
              _ = (t + 1) ^ (s + 1) * ((s + 1) * k.choose (s + 1)) := by rw [hch2, pow_succ]; ring
              _ = (s + 1) * ((t + 1) ^ (s + 1) * k.choose (s + 1)) := by ring
          exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos s)
      have hreal : ((t + 1).choose r : ℝ) * (k : ℝ) ^ r ≤ ((t + 1 : ℕ) : ℝ) ^ r * (k.choose r : ℝ) := by
        exact_mod_cast hnat r hrt
      have hkr_pos : (0 : ℝ) < (k : ℝ) ^ r := by positivity
      simp only [x, div_pow]
      rw [div_mul_eq_mul_div, le_div_iff₀ hkr_pos]
      exact hreal
    -- Bound each term by x^(2r) / (2r - 1)
    have hterm_le : ∀ r ∈ Finset.Icc 1 (t + 1),
        (((t + 1).choose r : ℝ) ^ 2) / ((2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2) ≤
          (x ^ 2) ^ r / (2 * (r : ℝ) - 1) := by
      intro r hr
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      have h2r_pos : 0 < 2 * (r : ℝ) - 1 := by linarith
      have hrat := hratio r hr
      have hsq : (((t + 1).choose r : ℝ) / (k.choose r : ℝ)) ^ 2 ≤ (x ^ r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrat 2
      have hrew1 : (((t + 1).choose r : ℝ) ^ 2) / ((2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2) =
          (((t + 1).choose r : ℝ) / (k.choose r : ℝ)) ^ 2 / (2 * (r : ℝ) - 1) := by
        rw [div_pow, div_div, mul_comm]
      have hrew2 : (x ^ r) ^ 2 = (x ^ 2) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hrew1, ← hrew2]
      exact div_le_div_of_nonneg_right hsq (le_of_lt h2r_pos)
    calc ∑ r ∈ Finset.Icc 1 (t + 1),
          (((t + 1).choose r : ℝ) ^ 2) / ((2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2)
        ≤ ∑ r ∈ Finset.Icc 1 (t + 1), (x ^ 2) ^ r / (2 * (r : ℝ) - 1) := Finset.sum_le_sum hterm_le
      _ ≤ x ^ 2 + x ^ 4 / 3 + x ^ 6 / (5 * (1 - x ^ 2)) := by
          -- Split r = 1, r = 2, and r ≥ 3 (where 2r - 1 ≥ 5 and geom sum ≤ x^6 / (1 - x^2))
          have h12 : 2 ≤ t + 1 := by omega
          have hsplit : Finset.Icc 1 (t + 1) = {1} ∪ ({2} ∪ Finset.Icc 3 (t + 1)) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
          rw [hsplit, Finset.sum_union (by simp), Finset.sum_union (by simp),
            Finset.sum_singleton, Finset.sum_singleton]
          have htail : ∑ r ∈ Finset.Icc 3 (t + 1), (x ^ 2) ^ r / (2 * (r : ℝ) - 1) ≤
              x ^ 6 / (5 * (1 - x ^ 2)) := by
            have hle5 : ∑ r ∈ Finset.Icc 3 (t + 1), (x ^ 2) ^ r / (2 * (r : ℝ) - 1) ≤
                (1 / 5 : ℝ) * ∑ r ∈ Finset.Icc 3 (t + 1), (x ^ 2) ^ r := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun r hr => ?_
              have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
              have hdiv : 1 / (2 * (r : ℝ) - 1) ≤ 1 / 5 :=
                one_div_le_one_div_of_le (by norm_num) (by linarith)
              calc (x ^ 2) ^ r / (2 * (r : ℝ) - 1) = (1 / (2 * (r : ℝ) - 1)) * (x ^ 2) ^ r := by ring
                _ ≤ (1 / 5) * (x ^ 2) ^ r := mul_le_mul_of_nonneg_right hdiv (by positivity)
            have hgeom : ∑ r ∈ Finset.Icc 3 (t + 1), (x ^ 2) ^ r ≤ x ^ 6 / (1 - x ^ 2) := by
              have h1mx : 0 < 1 - x ^ 2 := by nlinarith
              rw [le_div_iff₀ h1mx]
              by_cases h3 : t + 1 < 3
              · have hemp : Finset.Icc 3 (t + 1) = ∅ := Finset.Icc_eq_empty (by omega)
                rw [hemp, Finset.sum_empty, zero_mul]; positivity
              · have hge3 : 3 ≤ t + 1 := by omega
                have htel : (∑ r ∈ Finset.Icc 3 (t + 1), (x ^ 2) ^ r) * (1 - x ^ 2) =
                    (x ^ 2) ^ 3 - (x ^ 2) ^ (t + 2) := by
                  have hbij : ∑ r ∈ Finset.Icc 3 (t + 1), (x ^ 2) ^ r =
                      (x ^ 2) ^ 3 * ∑ j ∈ Finset.range (t - 1), (x ^ 2) ^ j := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_bij (fun r _ => r - 3) ?_ ?_ ?_ ?_
                    · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
                    · intro r₁ h1 r₂ h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
                    · intro j hj; simp only [Finset.mem_range] at hj
                      exact ⟨j + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                    · intro r hr; simp only [Finset.mem_Icc] at hr
                      rw [← pow_add, Nat.add_sub_of_le hr.1]
                  rw [hbij, mul_assoc, geom_sum_mul_neg]
                  have he : 3 + (t - 1) = t + 2 := by omega
                  rw [mul_sub, mul_one, ← pow_add, he]
                rw [htel]
                have h6 : (x ^ 2) ^ 3 = x ^ 6 := by ring
                rw [h6]
                have hnn : 0 ≤ (x ^ 2) ^ (t + 2) := by positivity
                linarith
            calc ∑ r ∈ Finset.Icc 3 (t + 1), (x ^ 2) ^ r / (2 * (r : ℝ) - 1)
                ≤ (1 / 5) * ∑ r ∈ Finset.Icc 3 (t + 1), (x ^ 2) ^ r := hle5
              _ ≤ (1 / 5) * (x ^ 6 / (1 - x ^ 2)) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
              _ = x ^ 6 / (5 * (1 - x ^ 2)) := by
                  have : 1 - x ^ 2 ≠ 0 := by nlinarith
                  field_simp
          have h1term : (x ^ 2) ^ 1 / (2 * ((1 : ℕ) : ℝ) - 1) = x ^ 2 := by push_cast; ring
          have h2term : (x ^ 2) ^ 2 / (2 * ((2 : ℕ) : ℝ) - 1) = x ^ 4 / 3 := by push_cast; ring
          rw [h1term, h2term]
          linarith
      _ ≤ 1 := by
          have h1mx : 0 < 1 - x ^ 2 := by nlinarith
          have hx2 : x ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith
          have hx4 : x ^ 4 ≤ (4 / 5 : ℝ) ^ 4 := by nlinarith
          have hx6 : x ^ 6 ≤ (4 / 5 : ℝ) ^ 6 := by nlinarith
          have htail_num : x ^ 6 / (5 * (1 - x ^ 2)) ≤ (4 / 5 : ℝ) ^ 6 / (5 * (1 - (4 / 5 : ℝ) ^ 2)) := by
            apply div_le_div₀ (by positivity) hx6 (by norm_num) (by nlinarith)
          have hnum : (4 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 4 / 3 +
              (4 / 5 : ℝ) ^ 6 / (5 * (1 - (4 / 5 : ℝ) ^ 2)) ≤ 1 := by norm_num
          linarith

private lemma bisubmodularRk_las_nonempty (k : ℕ) (hk : 1 ≤ k) :
    (fun i => sliceMom k {i}) ∈ lasSet (bisubmodularRk k) (max 1 ((4 * k) / 5) - 1) := by
  classical
  set t := max 1 ((4 * k) / 5) - 1
  have ht_cond : t = 0 ∨ 5 * (t + 1) ≤ 4 * k := by
    by_cases h : (4 * k) / 5 ≤ 1
    · left; omega
    · right; omega
  have ht_le_k : t + 1 ≤ k := by omega
  have hcard_pos : (0 : ℝ) < ((sliceOmega k).card : ℝ) := by exact_mod_cast sliceOmega_card_pos k
  have hloc_quad : ∀ (g : AffineIneq (2 * k)) (v : SubsetsLe (2 * k) t → ℝ),
      star v ⬝ᵥ (localizingMatrix t g (sliceMom k)).mulVec v =
        (((sliceOmega k).card : ℝ)⁻¹) * ∑ S ∈ sliceOmega k,
          g.eval (fun i => if i ∈ S then 1 else 0) *
            (∑ A : SubsetsLe (2 * k) t, v A * (if A.val ⊆ S then (1 : ℝ) else 0)) ^ 2 := by
    intro g v
    have hentry : ∀ A B : SubsetsLe (2 * k) t, localizingMatrix t g (sliceMom k) A B =
        (((sliceOmega k).card : ℝ)⁻¹) * ∑ S ∈ sliceOmega k,
          g.eval (fun i => if i ∈ S then 1 else 0) *
            (if A.val ⊆ S then (1 : ℝ) else 0) * (if B.val ⊆ S then (1 : ℝ) else 0) := by
      intro A B
      simp only [localizingMatrix, sliceMom, AffineIneq.eval]
      have h2 : ∑ s : Fin (2 * k), g.a s * ((((sliceOmega k).card : ℝ)⁻¹) *
            ∑ S ∈ sliceOmega k, if A.val ∪ B.val ∪ {s} ⊆ S then (1 : ℝ) else 0) =
          (((sliceOmega k).card : ℝ)⁻¹) * ∑ S ∈ sliceOmega k,
            (∑ s : Fin (2 * k), g.a s * (if s ∈ S then (1 : ℝ) else 0)) *
              (if A.val ∪ B.val ⊆ S then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        trans ∑ s : Fin (2 * k), ∑ S ∈ sliceOmega k,
            (((sliceOmega k).card : ℝ)⁻¹) * (g.a s * (if s ∈ S then (1 : ℝ) else 0)) *
              (if A.val ∪ B.val ⊆ S then (1 : ℝ) else 0)
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hAB : A.val ∪ B.val ⊆ S <;> by_cases hs : s ∈ S <;>
            simp [Finset.insert_subset_iff, Finset.union_subset_iff, hAB, hs] <;> ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
      rw [h2, ← mul_assoc, mul_comm g.d _, mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hA : A.val ⊆ S <;> by_cases hB : B.val ⊆ S <;>
        simp [Finset.union_subset_iff, hA, hB] <;> ring
    simp only [dotProduct, Matrix.mulVec, star_trivial, hentry]
    trans (((sliceOmega k).card : ℝ)⁻¹) * ∑ S ∈ sliceOmega k,
        ∑ A : SubsetsLe (2 * k) t, ∑ B : SubsetsLe (2 * k) t,
          g.eval (fun i => if i ∈ S then 1 else 0) *
            (v A * if A.val ⊆ S then (1 : ℝ) else 0) * (v B * if B.val ⊆ S then (1 : ℝ) else 0)
    · rw [Finset.mul_sum]
      trans ∑ A : SubsetsLe (2 * k) t, ∑ S ∈ sliceOmega k, ∑ B : SubsetsLe (2 * k) t,
          (((sliceOmega k).card : ℝ)⁻¹) * (g.eval (fun i => if i ∈ S then 1 else 0) *
            (v A * if A.val ⊆ S then (1 : ℝ) else 0) * (v B * if B.val ⊆ S then (1 : ℝ) else 0))
      · refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        trans ∑ B : SubsetsLe (2 * k) t, ∑ S ∈ sliceOmega k,
            (((sliceOmega k).card : ℝ)⁻¹) * (g.eval (fun i => if i ∈ S then 1 else 0) *
              (v A * if A.val ⊆ S then (1 : ℝ) else 0) * (v B * if B.val ⊆ S then (1 : ℝ) else 0))
        · refine Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by ring
        · rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => by rw [Finset.mul_sum]
    · congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => by ring
  refine ⟨sliceMom k, sliceMom_empty k, fun _ => rfl, ?_, ?_, ?_⟩
  · -- Moment matrix PSD
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext A B; simp [momentMatrix, Finset.union_comm], fun v => ?_⟩
    have hq : star v ⬝ᵥ (momentMatrix (2 * k) t (sliceMom k)).mulVec v =
        (((sliceOmega k).card : ℝ)⁻¹) * ∑ S ∈ sliceOmega k,
          (∑ A : SubsetsLe (2 * k) (t + 1), v A * (if A.val ⊆ S then (1 : ℝ) else 0)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, momentMatrix, sliceMom]
      trans (((sliceOmega k).card : ℝ)⁻¹) * ∑ S ∈ sliceOmega k,
          ∑ A : SubsetsLe (2 * k) (t + 1), ∑ B : SubsetsLe (2 * k) (t + 1),
            (v A * if A.val ⊆ S then (1 : ℝ) else 0) * (v B * if B.val ⊆ S then (1 : ℝ) else 0)
      · rw [Finset.mul_sum]
        trans ∑ A : SubsetsLe (2 * k) (t + 1), ∑ S ∈ sliceOmega k, ∑ B : SubsetsLe (2 * k) (t + 1),
            (((sliceOmega k).card : ℝ)⁻¹) *
              ((v A * if A.val ⊆ S then (1 : ℝ) else 0) * (v B * if B.val ⊆ S then (1 : ℝ) else 0))
        · refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum]
          trans ∑ B : SubsetsLe (2 * k) (t + 1), ∑ S ∈ sliceOmega k,
              (((sliceOmega k).card : ℝ)⁻¹) *
                ((v A * if A.val ⊆ S then (1 : ℝ) else 0) * (v B * if B.val ⊆ S then (1 : ℝ) else 0))
          · refine Finset.sum_congr rfl fun B _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases hA : A.val ⊆ S <;> by_cases hB : B.val ⊆ S <;>
              simp [Finset.union_subset_iff, hA, hB] <;> ring
          · rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => by rw [Finset.mul_sum]
      · congr 1
        refine Finset.sum_congr rfl fun S _ => by rw [sq, Finset.sum_mul_sum]
    rw [hq]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hcard_pos)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · -- Localizing matrices PSD
    intro g hg
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext A B; simp [localizingMatrix, Finset.union_comm], fun v => ?_⟩
    rw [hloc_quad g v]
    refine mul_nonneg (inv_nonneg.mpr (le_of_lt hcard_pos)) ?_
    simp only [Relaxation01.allIneqs, List.mem_append] at hg
    rcases hg with hbox | hineq
    · refine Finset.sum_nonneg fun S _ => mul_nonneg ?_ (sq_nonneg _)
      simp only [AffineIneq.boxIneqs, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hbox
      obtain ⟨i, rfl | rfl⟩ := hbox
      · by_cases hi : i ∈ S <;> simp [AffineIneq.eval, AffineIneq.boxLower, hi]
      · by_cases hi : i ∈ S <;> simp [AffineIneq.eval, AffineIneq.boxUpper, hi]
    · simp only [bisubmodularRk, parOpp, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and] at hineq
      obtain ⟨T, hTpar, rfl⟩ := hineq
      have heval_S : ∀ S ∈ sliceOmega k,
          ({ d := (T.card : ℝ) - 1, a := fun i => if i ∈ T then 1 else -1 } : AffineIneq (2 * k)).eval
            (fun i => if i ∈ S then 1 else 0) = (k : ℝ) + (T.card : ℝ) - 1 - 2 * ((S ∩ T).card : ℝ) := by
        intro S hS
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        simp only [AffineIneq.eval]
        have hsum : ∑ i : Fin (2 * k), (if i ∈ T then (1 : ℝ) else -1) * (if i ∈ S then 1 else 0) =
            2 * ((S ∩ T).card : ℝ) - (k : ℝ) := by
          have h1 : ∀ i : Fin (2 * k), (if i ∈ T then (1 : ℝ) else -1) * (if i ∈ S then 1 else 0) =
              (if i ∈ S ∩ T then (2 : ℝ) else 0) - (if i ∈ S then (1 : ℝ) else 0) := fun i => by
            by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT] <;> ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
          have h2 : ∑ i : Fin (2 * k), (if i ∈ S ∩ T then (2 : ℝ) else 0) = 2 * ((S ∩ T).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]; ring
          rw [h2, hScard]
        rw [hsum]; ring
      by_cases hTk : T.card = k
      · -- Critical case |T| = k: orbit averaging + finite difference + Cauchy-Schwarz
        let f : Finset (Fin (2 * k)) → ℝ := fun S =>
          ∑ A : SubsetsLe (2 * k) t, v A * (if A.val ⊆ S then (1 : ℝ) else 0)
        -- Build the univariate polynomial Q of degree ≤ t matching the orbit average of f on Ω_r
        have hpoly_all : ∀ A : SubsetsLe (2 * k) t, ∃ QA : Polynomial ℝ, QA.natDegree ≤ t ∧
            ∀ r : ℕ, r ≤ k →
              let Ωr := (sliceOmega k).filter fun S => k - (S ∩ T).card = r
              (∑ S ∈ Ωr, if A.val ⊆ S then (1 : ℝ) else 0) = (Ωr.card : ℝ) * QA.eval (r : ℝ) := by
          intro A
          obtain ⟨QA, hdeg, hval⟩ := orbit_indicator_poly k T A.val hTk
          exact ⟨QA, hdeg.trans A.property, hval⟩
        choose Qfamily hQdeg hQval using hpoly_all
        let Q : Polynomial ℝ := ∑ A : SubsetsLe (2 * k) t, Polynomial.C (v A) * Qfamily A
        have hQ_deg : Q.natDegree ≤ t := by
          calc Q.natDegree
              ≤ (Finset.univ : Finset (SubsetsLe (2 * k) t)).sup
                  (fun A => (Polynomial.C (v A) * Qfamily A).natDegree) :=
                Polynomial.natDegree_sum_le _ _
            _ ≤ t := Finset.sup_le fun A _ => by
                calc (Polynomial.C (v A) * Qfamily A).natDegree
                    ≤ (Polynomial.C (v A)).natDegree + (Qfamily A).natDegree :=
                      Polynomial.natDegree_mul_le
                  _ ≤ t := by simp only [Polynomial.natDegree_C, zero_add]; exact hQdeg A
        have hQ_orbit : ∀ r : ℕ, r ≤ k →
            let Ωr := (sliceOmega k).filter fun S => k - (S ∩ T).card = r
            ∑ S ∈ Ωr, f S = (Ωr.card : ℝ) * Q.eval (r : ℝ) := by
          intro r hrk Ωr
          simp only [f, Q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.mul_sum, hQval A r hrk]; ring
        -- Compute |Ω_r| = C(k, r)^2
        have hΩr_card_sq : ∀ r : ℕ, r ≤ k →
            (((sliceOmega k).filter fun S => k - (S ∩ T).card = r).card : ℝ) = (k.choose r : ℝ) ^ 2 := by
          intro r hrk
          have h1 := (orbit_indicator_poly k T ∅ hTk)
          -- Compute directly from bijection
          have hTbar : (Finset.univ \ T).card = k := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hTk]; omega
          have hbij : ((sliceOmega k).filter fun S => k - (S ∩ T).card = r).card =
              ((T.powersetCard (k - r)) ×ˢ ((Finset.univ \ T).powersetCard r)).card := by
            refine Finset.card_bij (fun S _ => (S ∩ T, S \ T)) ?_ ?_ ?_
            · intro S hS
              obtain ⟨hSOm, hSr⟩ := Finset.mem_filter.mp hS
              have hScard : S.card = k := (Finset.mem_powersetCard.mp hSOm).2
              have hST_le : (S ∩ T).card ≤ k := (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hTk)
              have hST_card : (S ∩ T).card = k - r := by omega
              have hSd_card : (S \ T).card = r := by
                have := Finset.card_sdiff_add_card_inter S T; omega
              exact Finset.mem_product.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hST_card⟩,
                 Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl, hSd_card⟩⟩
            · intro S₁ _ S₂ _ heq
              have h1 : S₁ ∩ T = S₂ ∩ T := congr_arg Prod.fst heq
              have h2 : S₁ \ T = S₂ \ T := congr_arg Prod.snd heq
              rw [← Finset.sdiff_union_inter S₁ T, ← Finset.sdiff_union_inter S₂ T, h1, h2]
            · intro ⟨P₁, P₂⟩ hP
              obtain ⟨hP1, hP2⟩ := Finset.mem_product.mp hP
              obtain ⟨hP1T, hP1c⟩ := Finset.mem_powersetCard.mp hP1
              obtain ⟨hP2T, hP2c⟩ := Finset.mem_powersetCard.mp hP2
              have hdisj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
                (Finset.mem_sdiff.mp (hP2T hx2)).2 (hP1T hx1)
              have hinter : (P₁ ∪ P₂) ∩ T = P₁ := by
                ext x; simp only [Finset.mem_inter, Finset.mem_union]
                exact ⟨fun ⟨h, hxT⟩ => h.elim id (fun hx2 => absurd hxT (Finset.mem_sdiff.mp (hP2T hx2)).2),
                  fun hx1 => ⟨Or.inl hx1, hP1T hx1⟩⟩
              have hsdiff : (P₁ ∪ P₂) \ T = P₂ := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
                exact ⟨fun ⟨h, hxT⟩ => h.elim (fun hx1 => absurd (hP1T hx1) hxT) id,
                  fun hx2 => ⟨Or.inr hx2, (Finset.mem_sdiff.mp (hP2T hx2)).2⟩⟩
              refine ⟨P₁ ∪ P₂, ?_, by simp [hinter, hsdiff]⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
              · rw [Finset.card_union_of_disjoint hdisj, hP1c, hP2c]; omega
              · rw [hinter, hP1c]; omega
          rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
            hTk, hTbar, Nat.choose_symm hrk]
          push_cast; ring
        -- Partition sliceOmega k by r = k - |S ∩ T| ∈ Finset.range (k + 1)
        have hpart_sum : ∑ S ∈ sliceOmega k,
            ({ d := (T.card : ℝ) - 1, a := fun i => if i ∈ T then 1 else -1 } : AffineIneq (2 * k)).eval
              (fun i => if i ∈ S then 1 else 0) * (f S) ^ 2 =
            ∑ r ∈ Finset.range (k + 1),
              (2 * (r : ℝ) - 1) * ∑ S ∈ (sliceOmega k).filter (fun S => k - (S ∩ T).card = r), (f S) ^ 2 := by
          have hmaps : ∀ S ∈ sliceOmega k, k - (S ∩ T).card ∈ Finset.range (k + 1) := fun S _ =>
            Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          obtain ⟨hSOm, hSr⟩ := Finset.mem_filter.mp hS
          rw [heval_S S hSOm, hTk]
          have hST_le : (S ∩ T).card ≤ k := (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hTk)
          have hr_eq : (r : ℝ) = (k : ℝ) - ((S ∩ T).card : ℝ) := by
            rw [← hSr, Nat.cast_sub hST_le]
          rw [hr_eq]; ring
        change 0 ≤ ∑ S ∈ sliceOmega k,
          ({ d := (T.card : ℝ) - 1, a := fun i => if i ∈ T then 1 else -1 } : AffineIneq (2 * k)).eval
            (fun i => if i ∈ S then 1 else 0) * (f S) ^ 2
        rw [hpart_sum, Finset.sum_range_succ']
        -- At r = 0: Ω_0 = {T} is a singleton!
        have hΩ0 : (sliceOmega k).filter (fun S => k - (S ∩ T).card = 0) = {T} := by
          ext S
          simp only [Finset.mem_filter, sliceOmega, Finset.mem_powersetCard, Finset.subset_univ,
            true_and, Finset.mem_singleton]
          constructor
          · intro ⟨hSc, h0⟩
            have hST_eq : (S ∩ T).card = T.card := by
              have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := T))
              omega
            have hTsub : T ⊆ S := (Finset.eq_of_subset_of_card_le Finset.inter_subset_right hST_eq.ge) ▸
              Finset.inter_subset_left
            exact (Finset.eq_of_subset_of_card_le hTsub (by omega)).symm
          · rintro rfl; simp [hTk]
        have hfT : f T = Q.eval 0 := by
          have h := hQ_orbit 0 (Nat.zero_le k)
          simp only [hΩ0, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul,
            Nat.cast_zero] at h
          exact h
        have hr0_term : (2 * ((0 : ℕ) : ℝ) - 1) *
            ∑ S ∈ (sliceOmega k).filter (fun S => k - (S ∩ T).card = 0), (f S) ^ 2 = -(Q.eval 0) ^ 2 := by
          rw [hΩ0, Finset.sum_singleton, hfT]; ring
        rw [hr0_term]
        -- For r ≥ 1, orbit Cauchy-Schwarz gives ∑_{S ∈ Ωr} f(S)² ≥ |Ωr| * Q(r)² = C(k,r)² * Q(r)²
        have horbit_cs : ∀ r ∈ Finset.Icc 1 (t + 1),
            (2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2 * (Q.eval (r : ℝ)) ^ 2 ≤
              (2 * (r : ℝ) - 1) * ∑ S ∈ (sliceOmega k).filter (fun S => k - (S ∩ T).card = r), (f S) ^ 2 := by
          intro r hr
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2.trans ht_le_k
          have h2r_pos : 0 < 2 * (r : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            linarith
          set Ωr := (sliceOmega k).filter fun S => k - (S ∩ T).card = r
          have hcard_eq : (Ωr.card : ℝ) = (k.choose r : ℝ) ^ 2 := hΩr_card_sq r hrk
          have hcard_pos' : 0 < (Ωr.card : ℝ) := by
            rw [hcard_eq]; exact sq_pos_of_pos (by exact_mod_cast Nat.choose_pos hrk)
          have hcs : (Ωr.card : ℝ) * (Q.eval (r : ℝ)) ^ 2 ≤ ∑ S ∈ Ωr, (f S) ^ 2 := by
            have hvar : 0 ≤ ∑ S ∈ Ωr, (f S - Q.eval (r : ℝ)) ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hexp : ∑ S ∈ Ωr, (f S - Q.eval (r : ℝ)) ^ 2 =
                (∑ S ∈ Ωr, (f S) ^ 2) - (Ωr.card : ℝ) * (Q.eval (r : ℝ)) ^ 2 := by
              have h1 : ∀ S ∈ Ωr, (f S - Q.eval (r : ℝ)) ^ 2 =
                  (f S) ^ 2 - 2 * Q.eval (r : ℝ) * f S + (Q.eval (r : ℝ)) ^ 2 := fun _ _ => by ring
              rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                ← Finset.mul_sum, hQ_orbit r hrk, Finset.sum_const, nsmul_eq_mul]
              ring
            linarith
          rw [← hcard_eq, mul_assoc]
          exact mul_le_mul_of_nonneg_left hcs (le_of_lt h2r_pos)
        -- Drop terms with r > t + 1 (all ≥ 0)
        have hdrop : ∑ r ∈ Finset.Icc 1 (t + 1),
            (2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2 * (Q.eval (r : ℝ)) ^ 2 ≤
            ∑ r ∈ Finset.range k,
              (2 * ((r + 1 : ℕ) : ℝ) - 1) *
                ∑ S ∈ (sliceOmega k).filter (fun S => k - (S ∩ T).card = r + 1), (f S) ^ 2 := by
          calc ∑ r ∈ Finset.Icc 1 (t + 1),
                (2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2 * (Q.eval (r : ℝ)) ^ 2
              ≤ ∑ r ∈ Finset.Icc 1 (t + 1),
                (2 * (r : ℝ) - 1) * ∑ S ∈ (sliceOmega k).filter (fun S => k - (S ∩ T).card = r), (f S) ^ 2 :=
                Finset.sum_le_sum horbit_cs
            _ ≤ ∑ r ∈ Finset.Icc 1 k,
                (2 * (r : ℝ) - 1) * ∑ S ∈ (sliceOmega k).filter (fun S => k - (S ∩ T).card = r), (f S) ^ 2 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ht_le_k) fun r hr _ => ?_
                have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
                exact mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ = ∑ r ∈ Finset.range k,
                (2 * ((r + 1 : ℕ) : ℝ) - 1) *
                  ∑ S ∈ (sliceOmega k).filter (fun S => k - (S ∩ T).card = r + 1), (f S) ^ 2 := by
                refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
                · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
                · intro r₁ h1 r₂ h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
                · intro j hj; simp only [Finset.mem_range] at hj
                  exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro r hr; simp only [Finset.mem_Icc] at hr
                  rw [Nat.sub_add_cancel hr.1]
        -- Finite difference + Cauchy-Schwarz: Q(0)² ≤ prefactor * ∑_{r=1}^{t+1} (2r-1) C(k,r)² Q(r)²
        have hdiff0 := poly_fin_diff_zero t Q hQ_deg
        rw [Finset.sum_range_succ'] at hdiff0
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero] at hdiff0
        have hQ0_eq : Q.eval 0 =
            ∑ r ∈ Finset.Icc 1 (t + 1), -((-1 : ℝ) ^ r * ((t + 1).choose r : ℝ) * Q.eval (r : ℝ)) := by
          have hbij : ∑ r ∈ Finset.range (t + 1),
              (-1 : ℝ) ^ (r + 1) * ((t + 1).choose (r + 1) : ℝ) * Q.eval ((r + 1 : ℕ) : ℝ) =
              ∑ r ∈ Finset.Icc 1 (t + 1), (-1 : ℝ) ^ r * ((t + 1).choose r : ℝ) * Q.eval (r : ℝ) := by
            refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
            · intro r hr; simp only [Finset.mem_range] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro r₁ _ r₂ _ heq; omega
            · intro r hr; simp only [Finset.mem_Icc] at hr
              exact ⟨r - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hr.1⟩
            · intro _ _; rfl
          rw [hbij] at hdiff0
          rw [Finset.sum_neg_distrib]; linarith
        have hCS_Q : (Q.eval 0) ^ 2 ≤
            (∑ r ∈ Finset.Icc 1 (t + 1),
              (((t + 1).choose r : ℝ) ^ 2) / ((2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2)) *
            (∑ r ∈ Finset.Icc 1 (t + 1),
              (2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2 * (Q.eval (r : ℝ)) ^ 2) := by
          let aF : ℕ → ℝ := fun r =>
            -((-1 : ℝ) ^ r * ((t + 1).choose r : ℝ)) / Real.sqrt ((2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2)
          let bF : ℕ → ℝ := fun r =>
            Real.sqrt ((2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2) * Q.eval (r : ℝ)
          have hprod : Q.eval 0 = ∑ r ∈ Finset.Icc 1 (t + 1), aF r * bF r := by
            rw [hQ0_eq]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2.trans ht_le_k
            have h2r_pos : 0 < 2 * (r : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
              linarith
            have hck_pos : (0 : ℝ) < (k.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrk
            have hsq_pos : 0 < Real.sqrt ((2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2) :=
              Real.sqrt_pos.mpr (mul_pos h2r_pos (sq_pos_of_pos hck_pos))
            simp only [aF, bF]
            field_simp [ne_of_gt hsq_pos]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (t + 1)) aF bF
          rw [← hprod] at hcs
          have ha_sq : ∑ r ∈ Finset.Icc 1 (t + 1), (aF r) ^ 2 =
              ∑ r ∈ Finset.Icc 1 (t + 1),
                (((t + 1).choose r : ℝ) ^ 2) / ((2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have h2r_nn : 0 ≤ 2 * (r : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
              linarith
            simp only [aF, div_pow, neg_sq, mul_pow, Real.sq_sqrt (mul_nonneg h2r_nn (sq_nonneg _))]
            have hneg1 : ((-1 : ℝ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [hneg1, one_mul]
          have hb_sq : ∑ r ∈ Finset.Icc 1 (t + 1), (bF r) ^ 2 =
              ∑ r ∈ Finset.Icc 1 (t + 1),
                (2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2 * (Q.eval (r : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have h2r_nn : 0 ≤ 2 * (r : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
              linarith
            simp only [bF, mul_pow, Real.sq_sqrt (mul_nonneg h2r_nn (sq_nonneg _))]
          rw [ha_sq, hb_sq] at hcs
          exact hcs
        have hpref := kraw_prefactor_le_one k t hk ht_cond
        have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (t + 1),
            (2 * (r : ℝ) - 1) * (k.choose r : ℝ) ^ 2 * (Q.eval (r : ℝ)) ^ 2 :=
          Finset.sum_nonneg fun r hr => by
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
            exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
        nlinarith
      · -- Non-critical case |T| ≠ k: pointwise ≥ 1 ≥ 0!
        refine Finset.sum_nonneg fun S hS => mul_nonneg ?_ (sq_nonneg _)
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        rw [heval_S S hS]
        have hle1 : (S ∩ T).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hScard)
        have hle2 : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
        have hgap : k + 2 ≤ T.card ∨ T.card + 2 ≤ k := by omega
        rcases hgap with h1 | h2
        · have h1R : (k : ℝ) + 2 ≤ (T.card : ℝ) := by exact_mod_cast h1
          have hle1R : ((S ∩ T).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle1
          linarith
        · have h2R : (T.card : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast h2
          have hle2R : ((S ∩ T).card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hle2
          linarith
  · -- Defining equation ∑ x_i = k vanishes identically on sliceOmega k
    intro h hh
    simp only [bisubmodularRk, List.mem_singleton] at hh
    subst hh
    ext A B
    simp only [localizingMatrix, sliceMom, Matrix.zero_apply]
    have h2 : ∑ s : Fin (2 * k), (1 : ℝ) * ((((sliceOmega k).card : ℝ)⁻¹) *
          ∑ S ∈ sliceOmega k, if A.val ∪ B.val ∪ {s} ⊆ S then (1 : ℝ) else 0) =
        (((sliceOmega k).card : ℝ)⁻¹) * ∑ S ∈ sliceOmega k,
          (k : ℝ) * (if A.val ∪ B.val ⊆ S then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      trans ∑ s : Fin (2 * k), ∑ S ∈ sliceOmega k,
          (((sliceOmega k).card : ℝ)⁻¹) * (if s ∈ S then (1 : ℝ) else 0) *
            (if A.val ∪ B.val ⊆ S then (1 : ℝ) else 0)
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hAB : A.val ∪ B.val ⊆ S <;> by_cases hs : s ∈ S <;>
          simp [Finset.insert_subset_iff, Finset.union_subset_iff, hAB, hs] <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.univ_inter, hScard]
        ring
    rw [h2, ← mul_assoc, mul_comm (k : ℝ) _, mul_assoc, ← mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    simp

/-! ### Part 6: Lasserre upper bound `lasRank (bisubmodularRk k) ≤ k` -/

private lemma bisubmodularRk_lasRank_le (k : ℕ) :
    lasRank (bisubmodularRk k) ≤ (k : ℕ∞) := by
  classical
  apply hierarchyRank_le_of_eq
  rw [bisubmodularRk_intHull_empty, Set.eq_empty_iff_forall_notMem]
  rintro x ⟨y, hy0, _, hM, hineq, heq⟩
  have heq0 : localizingMatrix k { d := (k : ℝ), a := fun _ => 1 } y = 0 :=
    heq _ (by simp [bisubmodularRk])
  -- Step 1: For every k-set T, y T = 0
  have hyT_zero : ∀ T : Finset (Fin (2 * k)), T.card = k → y T = 0 := by
    intro T hTcard
    have hnn : 0 ≤ y T := by
      have h : 0 ≤ momentMatrix (2 * k) k y ⟨T, by omega⟩ ⟨T, by omega⟩ := hM.diag_nonneg
      simpa [momentMatrix] using h
    -- From equation localizing matrix at (T, T): ∑_{j ∉ T} y (T ∪ {j}) = 0
    have htail0 : ∑ j ∈ Finset.univ \ T, y (T ∪ {j}) = 0 := by
      have h0 := congr_fun (congr_fun heq0 ⟨T, le_of_eq hTcard⟩) ⟨T, le_of_eq hTcard⟩
      simp only [localizingMatrix, Matrix.zero_apply, Finset.union_idempotent, one_mul] at h0
      have hsplit : ∑ s : Fin (2 * k), y (T ∪ {s}) =
          (T.card : ℝ) * y T + ∑ j ∈ Finset.univ \ T, y (T ∪ {j}) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ T), add_comm]
        congr 1
        have hTsum : ∑ s ∈ T, y (T ∪ {s}) = ∑ _s ∈ T, y T :=
          Finset.sum_congr rfl fun s hs => by
            rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hs)]
        rw [hTsum, Finset.sum_const, nsmul_eq_mul]
      rw [hsplit, hTcard] at h0
      linarith
    -- From facet g_T at (T, T): 0 ≤ (k - 1) y T - (k y T - 0) = -y T
    let gT : AffineIneq (2 * k) := { d := (T.card : ℝ) - 1, a := fun i => if i ∈ T then 1 else -1 }
    have hgT : gT ∈ (bisubmodularRk k).allIneqs := by
      simp only [Relaxation01.allIneqs, List.mem_append, bisubmodularRk, parOpp, List.mem_map,
        Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      right; exact ⟨T, by rw [hTcard], rfl⟩
    have hdiag : 0 ≤ localizingMatrix k gT y ⟨T, le_of_eq hTcard⟩ ⟨T, le_of_eq hTcard⟩ :=
      (hineq gT hgT).diag_nonneg
    simp only [localizingMatrix, gT, Finset.union_idempotent] at hdiag
    have hsum_g : ∑ s : Fin (2 * k), (if s ∈ T then (1 : ℝ) else -1) * y (T ∪ {s}) =
        (T.card : ℝ) * y T - ∑ j ∈ Finset.univ \ T, y (T ∪ {j}) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ T), add_comm]
      have h1 : ∑ s ∈ T, (if s ∈ T then (1 : ℝ) else -1) * y (T ∪ {s}) = (T.card : ℝ) * y T := by
        have hcongr : ∀ s ∈ T, (if s ∈ T then (1 : ℝ) else -1) * y (T ∪ {s}) = y T := fun s hs => by
          rw [if_pos hs, one_mul, Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hs)]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ j ∈ Finset.univ \ T, (if j ∈ T then (1 : ℝ) else -1) * y (T ∪ {j}) =
          -∑ j ∈ Finset.univ \ T, y (T ∪ {j}) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => by
          rw [if_neg (Finset.mem_sdiff.mp hj).2]; ring
      rw [h1, h2]; ring
    rw [hsum_g, htail0, sub_zero] at hdiag
    linarith
  -- Step 2: Falling-factorial induction: ∑_{|T| = m} y T = C(k, m) for all m ≤ k
  have hsum_m : ∀ m ≤ k, ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin (2 * k))), y T =
      (k.choose m : ℝ) := by
    intro m hm
    induction m with
    | zero => simp [hy0]
    | succ m ih =>
      have hih := ih (by omega)
      -- For every T of size m, eq_k at (T, ∅) gives ∑_{j ∉ T} y (insert j T) = (k - m) * y T
      have hrow : ∀ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin (2 * k))),
          ∑ j ∈ Finset.univ \ T, y (insert j T) = ((k - m : ℕ) : ℝ) * y T := by
        intro T hT
        have hTcard : T.card = m := (Finset.mem_powersetCard.mp hT).2
        have h0 := congr_fun (congr_fun heq0 ⟨T, by omega⟩) ⟨∅, Nat.zero_le k⟩
        simp only [localizingMatrix, Matrix.zero_apply, Finset.union_empty, one_mul] at h0
        have hsplit : ∑ s : Fin (2 * k), y (T ∪ {s}) =
            (m : ℝ) * y T + ∑ j ∈ Finset.univ \ T, y (insert j T) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ T), add_comm]
          congr 1
          · have h1 : ∀ s ∈ T, y (T ∪ {s}) = y T := fun s hs => by
              rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hs)]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hTcard]
          · refine Finset.sum_congr rfl fun j _ => by congr 1; ext a; simp [or_comm]
        rw [hsplit] at h0
        rw [Nat.cast_sub (by omega)]
        linarith
      -- Double counting: ∑_{|T|=m} ∑_{j ∉ T} y (insert j T) = (m + 1) * ∑_{|U|=m+1} y U
      have hdouble : ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin (2 * k))),
          ∑ j ∈ Finset.univ \ T, y (insert j T) =
          ((m + 1 : ℕ) : ℝ) * ∑ U ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin (2 * k))), y U := by
        trans ∑ x ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin (2 * k)))).sigma (fun T => Finset.univ \ T),
            y (insert x.2 x.1)
        · rw [Finset.sum_sigma]
        trans ∑ u ∈ (Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin (2 * k)))).sigma (fun U => U),
            y u.1
        · refine Finset.sum_bij (fun x _ => ⟨insert x.2 x.1, x.2⟩) ?_ ?_ ?_ ?_
          · intro ⟨T, j⟩ hTj
            simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
              Finset.mem_sdiff, Finset.mem_univ] at hTj ⊢
            exact ⟨by rw [Finset.card_insert_of_notMem hTj.2, hTj.1], Finset.mem_insert_self j T⟩
          · intro ⟨T₁, j₁⟩ h1 ⟨T₂, j₂⟩ h2 heq'
            simp only [Sigma.mk.inj_iff] at heq'
            have hj1 : j₁ ∉ T₁ := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h1).2).2
            have hj2 : j₂ ∉ T₂ := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h2).2).2
            have hjeq : j₁ = j₂ := eq_of_heq heq'.2
            subst hjeq
            have hTeq : T₁ = T₂ := by
              have := congr_arg (fun S => S.erase j₁) heq'.1
              simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
            subst hTeq; rfl
          · intro ⟨U, j⟩ hUj
            simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hUj
            refine ⟨⟨U.erase j, j⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
                Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase]
              exact ⟨by rw [Finset.card_erase_of_mem hUj.2, hUj.1]; omega, fun h => h.1 rfl⟩
            · simp [Finset.insert_erase hUj.2]
          · intro _ _; rfl
        · rw [Finset.sum_sigma]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U hU => ?_
          dsimp only
          rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hU).2]
      have hcomb : ((m + 1 : ℕ) : ℝ) *
          ∑ U ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin (2 * k))), y U =
          ((m + 1 : ℕ) : ℝ) * (k.choose (m + 1) : ℝ) := by
        rw [← hdouble, Finset.sum_congr rfl hrow, ← Finset.mul_sum, hih]
        have hch : (k - m) * k.choose m = (m + 1) * k.choose (m + 1) := by
          have := Nat.choose_succ_right_eq k m; linarith
        exact_mod_cast hch
      exact mul_left_cancel₀ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0) hcomb
  -- Contradiction at m = k: 0 = 1
  have h1 := hsum_m k le_rfl
  have h0 : ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (2 * k))), y T = 0 :=
    Finset.sum_eq_zero fun T hT => hyT_zero T (Finset.mem_powersetCard.mp hT).2
  rw [h0, Nat.choose_self, Nat.cast_one] at h1
  norm_num at h1

/-! ### Part 6b: Bisubmodular polyhedra for `unifBaseBisubmod k` and `parOppBisubmod k` -/

private lemma unifBaseBisubmod_isBisubmodular (k : ℕ) :
    IsBisubmodular (unifBaseBisubmod k) := by
  classical
  constructor
  · simp [unifBaseBisubmod]; omega
  · intro A₁ B₁ A₂ B₂ h1 h2
    have hdisj1 : ∀ i, i ∈ A₁ → i ∈ B₁ → False := fun i ha hb => Finset.disjoint_left.mp h1 ha hb
    have hdisj2 : ∀ i, i ∈ A₂ → i ∈ B₂ → False := fun i ha hb => Finset.disjoint_left.mp h2 ha hb
    set rAA : ℕ := ∑ i : Fin (2 * k), if i ∈ A₁ ∧ i ∈ A₂ then 1 else 0
    set rAB : ℕ := ∑ i : Fin (2 * k), if i ∈ A₁ ∧ i ∈ B₂ then 1 else 0
    set rAO : ℕ := ∑ i : Fin (2 * k), if i ∈ A₁ ∧ i ∉ A₂ ∧ i ∉ B₂ then 1 else 0
    set rBA : ℕ := ∑ i : Fin (2 * k), if i ∈ B₁ ∧ i ∈ A₂ then 1 else 0
    set rBB : ℕ := ∑ i : Fin (2 * k), if i ∈ B₁ ∧ i ∈ B₂ then 1 else 0
    set rBO : ℕ := ∑ i : Fin (2 * k), if i ∈ B₁ ∧ i ∉ A₂ ∧ i ∉ B₂ then 1 else 0
    set rOA : ℕ := ∑ i : Fin (2 * k), if i ∉ A₁ ∧ i ∉ B₁ ∧ i ∈ A₂ then 1 else 0
    set rOB : ℕ := ∑ i : Fin (2 * k), if i ∉ A₁ ∧ i ∉ B₁ ∧ i ∈ B₂ then 1 else 0
    set rOO : ℕ := ∑ i : Fin (2 * k), if i ∉ A₁ ∧ i ∉ B₁ ∧ i ∉ A₂ ∧ i ∉ B₂ then 1 else 0
    have hcard_sum : ∀ S : Finset (Fin (2 * k)), S.card = ∑ i : Fin (2 * k), if i ∈ S then 1 else 0 := fun S => by
      simp [Finset.sum_boole]
    have hA1 : A₁.card = rAA + rAB + rAO := by
      rw [hcard_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha1 : i ∈ A₁ <;> by_cases ha2 : i ∈ A₂ <;> by_cases hb2 : i ∈ B₂ <;>
        simp [ha1, ha2, hb2]
      exact absurd hb2 (fun hb => hdisj2 i ha2 hb)
    have hB1 : B₁.card = rBA + rBB + rBO := by
      rw [hcard_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hb1 : i ∈ B₁ <;> by_cases ha2 : i ∈ A₂ <;> by_cases hb2 : i ∈ B₂ <;>
        simp [hb1, ha2, hb2]
      exact absurd hb2 (fun hb => hdisj2 i ha2 hb)
    have hA2 : A₂.card = rAA + rBA + rOA := by
      rw [hcard_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha1 : i ∈ A₁ <;> by_cases hb1 : i ∈ B₁ <;> by_cases ha2 : i ∈ A₂ <;>
        simp [ha1, hb1, ha2]
      exact absurd hb1 (fun hb => hdisj1 i ha1 hb)
    have hB2 : B₂.card = rAB + rBB + rOB := by
      rw [hcard_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha1 : i ∈ A₁ <;> by_cases hb1 : i ∈ B₁ <;> by_cases hb2 : i ∈ B₂ <;>
        simp [ha1, hb1, hb2]
      exact absurd hb1 (fun hb => hdisj1 i ha1 hb)
    have hAi : (A₁ ∩ A₂).card = rAA := by
      rw [hcard_sum]; refine Finset.sum_congr rfl fun i _ => by simp
    have hBi : (B₁ ∩ B₂).card = rBB := by
      rw [hcard_sum]; refine Finset.sum_congr rfl fun i _ => by simp
    have hAu : ((A₁ ∪ A₂) \ (B₁ ∪ B₂)).card = rAA + rAO + rOA := by
      rw [hcard_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha1 : i ∈ A₁ <;> by_cases hb1 : i ∈ B₁ <;> by_cases ha2 : i ∈ A₂ <;> by_cases hb2 : i ∈ B₂
      all_goals first
        | exact absurd hb1 (fun hb => hdisj1 i ha1 hb)
        | exact absurd hb2 (fun hb => hdisj2 i ha2 hb)
        | simp [ha1, hb1, ha2, hb2]
    have hBu : ((B₁ ∪ B₂) \ (A₁ ∪ A₂)).card = rBB + rBO + rOB := by
      rw [hcard_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha1 : i ∈ A₁ <;> by_cases hb1 : i ∈ B₁ <;> by_cases ha2 : i ∈ A₂ <;> by_cases hb2 : i ∈ B₂
      all_goals first
        | exact absurd hb1 (fun hb => hdisj1 i ha1 hb)
        | exact absurd hb2 (fun hb => hdisj2 i ha2 hb)
        | simp [ha1, hb1, ha2, hb2]
    have htot : 2 * k = rAA + rAB + rAO + rBA + rBB + rBO + rOA + rOB + rOO := by
      have h2k : 2 * k = ∑ _i : Fin (2 * k), (1 : ℕ) := by simp
      rw [h2k]
      simp only [rAA, rAB, rAO, rBA, rBB, rBO, rOA, rOB, rOO, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha1 : i ∈ A₁ <;> by_cases hb1 : i ∈ B₁ <;> by_cases ha2 : i ∈ A₂ <;> by_cases hb2 : i ∈ B₂
      all_goals first
        | exact absurd hb1 (fun hb => hdisj1 i ha1 hb)
        | exact absurd hb2 (fun hb => hdisj2 i ha2 hb)
        | simp [ha1, hb1, ha2, hb2]
    simp only [unifBaseBisubmod, hA1, hB1, hA2, hB2, hAi, hBi, hAu, hBu]
    omega

private lemma unifBaseBisubmod_polyhedron_eq (k : ℕ) (hk : 1 ≤ k) :
    bisubmodularPolyhedron (unifBaseBisubmod k) =
      {x : Fin (2 * k) → ℝ | x ∈ unitCube (2 * k) ∧ ∑ i, x i = (k : ℝ)} := by
  ext x
  constructor
  · intro hx
    have hbox : x ∈ unitCube (2 * k) := fun i => by
      have hhi := hx {i} ∅ (Finset.disjoint_empty_right _)
      have hlo := hx ∅ {i} (Finset.disjoint_empty_left _)
      have hval1 : unifBaseBisubmod k {i} ∅ = 1 := by
        simp only [unifBaseBisubmod, Finset.card_singleton, Finset.card_empty, Nat.sub_zero]; omega
      have hval2 : unifBaseBisubmod k ∅ {i} = 0 := by
        simp only [unifBaseBisubmod, Finset.card_singleton, Finset.card_empty]; omega
      rw [hval1] at hhi; rw [hval2] at hlo
      simp only [Finset.sum_singleton, Finset.sum_empty, sub_zero, zero_sub, Int.cast_one,
        Int.cast_zero] at hhi hlo
      exact ⟨by linarith, hhi⟩
    have hle := hx Finset.univ ∅ (Finset.disjoint_empty_right _)
    have hge := hx ∅ Finset.univ (Finset.disjoint_empty_left _)
    have hval3 : unifBaseBisubmod k Finset.univ ∅ = (k : ℤ) := by
      simp only [unifBaseBisubmod, Finset.card_univ, Fintype.card_fin, Finset.card_empty, Nat.sub_zero]; omega
    have hval4 : unifBaseBisubmod k ∅ Finset.univ = -(k : ℤ) := by
      simp only [unifBaseBisubmod, Finset.card_univ, Fintype.card_fin, Finset.card_empty, Nat.sub_self]; omega
    rw [hval3] at hle; rw [hval4] at hge
    simp only [Finset.sum_empty, sub_zero, zero_sub, Int.cast_natCast, Int.cast_neg] at hle hge
    exact ⟨hbox, le_antisymm hle (by linarith)⟩
  · rintro ⟨hbox, hsum⟩ A B _
    have hA_le_card : ∑ i ∈ A, x i ≤ (A.card : ℝ) :=
      (Finset.sum_le_sum fun i _ => (hbox i).2).trans (by simp)
    have hA_le_k : ∑ i ∈ A, x i ≤ (k : ℝ) := by
      rw [← hsum]; exact Finset.sum_le_univ_sum_of_nonneg fun i => (hbox i).1
    have hB_ge_0 : 0 ≤ ∑ i ∈ B, x i := Finset.sum_nonneg fun i _ => (hbox i).1
    have hB_ge_sub : (B.card : ℝ) - (k : ℝ) ≤ ∑ i ∈ B, x i := by
      have hcompl : ∑ i ∈ Finset.univ \ B, x i ≤ ((Finset.univ \ B).card : ℝ) :=
        (Finset.sum_le_sum fun i _ => (hbox i).2).trans (by simp)
      have hcard_c : (Finset.univ \ B).card = 2 * k - B.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hBle : B.card ≤ 2 * k := (Finset.card_le_univ B).trans (by simp)
      have hsplit : ∑ i ∈ B, x i + ∑ i ∈ Finset.univ \ B, x i = (k : ℝ) := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ B), hsum]
      rw [hcard_c, Nat.cast_sub hBle] at hcompl
      push_cast at hcompl
      linarith
    have hBle : B.card ≤ 2 * k := (Finset.card_le_univ B).trans (by simp)
    rcases le_total A.card k with hAk | hAk <;> rcases le_total (2 * k - B.card) k with hBk | hBk
    · have hval : unifBaseBisubmod k A B = (A.card : ℤ) + (k : ℤ) - (B.card : ℤ) := by
        simp only [unifBaseBisubmod]; omega
      rw [hval]; push_cast; linarith
    · have hval : unifBaseBisubmod k A B = (A.card : ℤ) := by
        simp only [unifBaseBisubmod]; omega
      rw [hval]; push_cast; linarith
    · have hval : unifBaseBisubmod k A B = 2 * (k : ℤ) - (B.card : ℤ) := by
        simp only [unifBaseBisubmod]; omega
      rw [hval]; push_cast; linarith
    · have hval : unifBaseBisubmod k A B = (k : ℤ) := by
        simp only [unifBaseBisubmod]; omega
      rw [hval]; push_cast; linarith

private lemma unifBase_eq_convexHull (k : ℕ) :
    {x : Fin (2 * k) → ℝ | x ∈ unitCube (2 * k) ∧ ∑ i, x i = (k : ℝ)} =
      convexHull ℝ {x : Fin (2 * k) → ℝ | x ∈ binaryCube (2 * k) ∧ ∑ i, x i = (k : ℝ)} := by
  classical
  let V : Set (Fin (2 * k) → ℝ) := {x | x ∈ binaryCube (2 * k) ∧ ∑ i, x i = (k : ℝ)}
  let P : Set (Fin (2 * k) → ℝ) := {x | x ∈ unitCube (2 * k) ∧ ∑ i, x i = (k : ℝ)}
  have hPconv : Convex ℝ P := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [(hx.1 i).1, (hy.1 i).1], by nlinarith [(hx.1 i).2, (hy.1 i).2]⟩, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2]
    calc a * (k : ℝ) + b * (k : ℝ) = (a + b) * (k : ℝ) := by ring
      _ = (k : ℝ) := by rw [hab, one_mul]
  apply Set.Subset.antisymm
  · -- Induction on number of fractional coordinates
    suffices ∀ m : ℕ, ∀ x ∈ P, (Finset.univ.filter fun i : Fin (2 * k) => 0 < x i ∧ x i < 1).card ≤ m →
        x ∈ convexHull ℝ V from fun x hx => this (2 * k) x hx ((Finset.card_le_univ _).trans (by simp))
    intro m
    induction m with
    | zero =>
      intro x hx hm
      have hemp : (Finset.univ.filter fun i : Fin (2 * k) => 0 < x i ∧ x i < 1) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
      refine subset_convexHull ℝ V ⟨fun i => ?_, hx.2⟩
      by_contra hnot
      have h0 : x i ≠ 0 := fun h => hnot (Or.inl h)
      have h1 : x i ≠ 1 := fun h => hnot (Or.inr h)
      have hmem : i ∈ Finset.univ.filter (fun i : Fin (2 * k) => 0 < x i ∧ x i < 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hx.1 i).1 h0.symm,
          lt_of_le_of_ne (hx.1 i).2 h1⟩
      rw [hemp] at hmem; exact Finset.notMem_empty i hmem
    | succ m ih =>
      intro x hx hm
      set F := Finset.univ.filter fun i : Fin (2 * k) => 0 < x i ∧ x i < 1
      by_cases hF0 : F.card = 0
      · exact ih x hx (by change F.card ≤ m; omega)
      · -- Cannot have |F| = 1 because ∑ x_i = k is an integer
        have hF2 : 1 < F.card := by
          by_contra hle1
          have hF1 : F.card = 1 := by omega
          obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
          have ha_mem : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
          have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp ha_mem).2
          have hrest_int : ∀ i ∈ Finset.univ.erase a, x i = 0 ∨ x i = 1 := fun i hi => by
            by_contra hnot
            have h0 : x i ≠ 0 := fun h => hnot (Or.inl h)
            have h1 : x i ≠ 1 := fun h => hnot (Or.inr h)
            have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_le_of_ne (hx.1 i).1 h0.symm, lt_of_le_of_ne (hx.1 i).2 h1⟩
            rw [haF, Finset.mem_singleton] at hiF
            exact (Finset.ne_of_mem_erase hi) hiF
          have hrest_sum : ∑ i ∈ Finset.univ.erase a, x i =
              (((Finset.univ.erase a).filter fun i => x i = 1).card : ℝ) := by
            have hterm : ∀ i ∈ Finset.univ.erase a, x i = if x i = 1 then (1 : ℝ) else 0 := fun i hi => by
              rcases hrest_int i hi with h | h <;> simp [h]
            rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
          have htot : x a + ∑ i ∈ Finset.univ.erase a, x i = (k : ℝ) := by
            rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hx.2]
          rw [hrest_sum] at htot
          set c := ((Finset.univ.erase a).filter fun i => x i = 1).card
          have hxa_eq : x a = (k : ℝ) - (c : ℝ) := by linarith
          rcases le_or_gt k c with hkc | hkc
          · have : (k : ℝ) ≤ (c : ℝ) := by exact_mod_cast hkc
            linarith
          · have : (c : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkc
            linarith
        obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
        have ha : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
        have hb : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
        let δ₁ : ℝ := min (1 - x a) (x b)
        let δ₂ : ℝ := min (x a) (1 - x b)
        have hδ₁ : 0 < δ₁ := lt_min (by linarith) hb.1
        have hδ₂ : 0 < δ₂ := lt_min ha.1 (by linarith)
        let y₁ : Fin (2 * k) → ℝ := Function.update (Function.update x a (x a + δ₁)) b (x b - δ₁)
        let y₂ : Fin (2 * k) → ℝ := Function.update (Function.update x a (x a - δ₂)) b (x b + δ₂)
        have hy₁_mem : y₁ ∈ P := by
          refine ⟨fun i => ?_, ?_⟩
          · by_cases hib : i = b
            · rw [hib]; simp only [y₁, Function.update_self]; constructor
              · linarith [min_le_right (1 - x a) (x b)]
              · linarith
            · by_cases hia : i = a
              · rw [hia]; simp only [y₁, Function.update_of_ne hab, Function.update_self]; constructor
                · linarith
                · linarith [min_le_left (1 - x a) (x b)]
              · simp only [y₁, Function.update_of_ne hib, Function.update_of_ne hia]; exact hx.1 i
          · have hdiff : ∀ i : Fin (2 * k), y₁ i = x i + (if i = a then δ₁ else 0) + (if i = b then -δ₁ else 0) := by
              intro i
              by_cases hib : i = b
              · rw [hib]; simp [y₁, hab.symm]; ring
              · by_cases hia : i = a
                · rw [hia]; simp [y₁, hab]
                · simp [y₁, hib, hia]
            simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hx.2]
            ring
        have hy₂_mem : y₂ ∈ P := by
          refine ⟨fun i => ?_, ?_⟩
          · by_cases hib : i = b
            · rw [hib]; simp only [y₂, Function.update_self]; constructor
              · linarith
              · linarith [min_le_right (x a) (1 - x b)]
            · by_cases hia : i = a
              · rw [hia]; simp only [y₂, Function.update_of_ne hab, Function.update_self]; constructor
                · linarith [min_le_left (x a) (1 - x b)]
                · linarith
              · simp only [y₂, Function.update_of_ne hib, Function.update_of_ne hia]; exact hx.1 i
          · have hdiff : ∀ i : Fin (2 * k), y₂ i = x i + (if i = a then -δ₂ else 0) + (if i = b then δ₂ else 0) := by
              intro i
              by_cases hib : i = b
              · rw [hib]; simp [y₂, hab.symm]
              · by_cases hia : i = a
                · rw [hia]; simp [y₂, hab]; ring
                · simp [y₂, hib, hia]
            simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hx.2]
            ring
        have hF1_sub : (Finset.univ.filter fun i : Fin (2 * k) => 0 < y₁ i ∧ y₁ i < 1) ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun i hi => ?_, ?_⟩
          · have hyi := (Finset.mem_filter.mp hi).2
            by_cases hib : i = b
            · exact hib ▸ hbF
            · by_cases hia : i = a
              · exact hia ▸ haF
              · simp only [y₁, Function.update_of_ne hib, Function.update_of_ne hia] at hyi
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩
          · intro heq
            rcases min_cases (1 - x a) (x b) with ⟨hδ, _⟩ | ⟨hδ, _⟩
            · have ha1 : y₁ a = 1 := by simp [y₁, Function.update_of_ne hab, δ₁, hδ]
              have ha_in : a ∈ Finset.univ.filter (fun i : Fin (2 * k) => 0 < y₁ i ∧ y₁ i < 1) := heq.symm ▸ haF
              linarith [(Finset.mem_filter.mp ha_in).2.2]
            · have hb0 : y₁ b = 0 := by simp [y₁, δ₁, hδ]
              have hb_in : b ∈ Finset.univ.filter (fun i : Fin (2 * k) => 0 < y₁ i ∧ y₁ i < 1) := heq.symm ▸ hbF
              linarith [(Finset.mem_filter.mp hb_in).2.1]
        have hF2_sub : (Finset.univ.filter fun i : Fin (2 * k) => 0 < y₂ i ∧ y₂ i < 1) ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun i hi => ?_, ?_⟩
          · have hyi := (Finset.mem_filter.mp hi).2
            by_cases hib : i = b
            · exact hib ▸ hbF
            · by_cases hia : i = a
              · exact hia ▸ haF
              · simp only [y₂, Function.update_of_ne hib, Function.update_of_ne hia] at hyi
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩
          · intro heq
            rcases min_cases (x a) (1 - x b) with ⟨hδ, _⟩ | ⟨hδ, _⟩
            · have ha0 : y₂ a = 0 := by simp [y₂, Function.update_of_ne hab, δ₂, hδ]
              have ha_in : a ∈ Finset.univ.filter (fun i : Fin (2 * k) => 0 < y₂ i ∧ y₂ i < 1) := heq.symm ▸ haF
              linarith [(Finset.mem_filter.mp ha_in).2.1]
            · have hb1 : y₂ b = 1 := by simp [y₂, δ₂, hδ]
              have hb_in : b ∈ Finset.univ.filter (fun i : Fin (2 * k) => 0 < y₂ i ∧ y₂ i < 1) := heq.symm ▸ hbF
              linarith [(Finset.mem_filter.mp hb_in).2.2]
        have hy₁_hull : y₁ ∈ convexHull ℝ V := ih y₁ hy₁_mem (by have := Finset.card_lt_card hF1_sub; omega)
        have hy₂_hull : y₂ ∈ convexHull ℝ V := ih y₂ hy₂_mem (by have := Finset.card_lt_card hF2_sub; omega)
        have hcomb : x = (δ₂ / (δ₁ + δ₂)) • y₁ + (δ₁ / (δ₁ + δ₂)) • y₂ := by
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hne : δ₁ + δ₂ ≠ 0 := by linarith
          by_cases hib : i = b
          · rw [hib]; simp only [y₁, y₂, Function.update_self]; field_simp; ring
          · by_cases hia : i = a
            · rw [hia]; simp only [y₁, y₂, Function.update_of_ne hab, Function.update_self]; field_simp; ring
            · simp only [y₁, y₂, Function.update_of_ne hib, Function.update_of_ne hia]; field_simp; ring
        rw [hcomb]
        exact convex_convexHull ℝ V hy₁_hull hy₂_hull
          (div_nonneg (le_of_lt hδ₂) (by linarith))
          (div_nonneg (le_of_lt hδ₁) (by linarith))
          (by
            have hne : δ₁ + δ₂ ≠ 0 := by linarith
            field_simp; ring)
  · exact convexHull_min (fun x hx => ⟨fun i => by rcases hx.1 i with h | h <;> simp [h], hx.2⟩) hPconv

private lemma parOpp_polytope_eq_bisubmod (k : ℕ) (hk : 1 ≤ k) :
    (parOpp k).polytope = bisubmodularPolyhedron (parOppBisubmod k) := by
  classical
  ext x
  constructor
  · intro hx A B hdisj
    simp only [parOppBisubmod]
    split_ifs with hcond
    · have hB_eq : B = Finset.univ \ A := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · intro hiB hiA; exact Finset.disjoint_left.mp hdisj hiA hiB
        · intro hiA
          have hmem : i ∈ A ∪ B := by rw [hcond.1]; exact Finset.mem_univ i
          exact (Finset.mem_union.mp hmem).resolve_left hiA
      have hg : ({ d := (A.card : ℝ) - 1, a := fun i => if i ∈ A then 1 else -1 } : AffineIneq (2 * k)) ∈
          (parOpp k).ineqs := by
        simp only [parOpp, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨A, hcond.2, rfl⟩
      have hev := hx.2.1 _ hg
      simp only [AffineIneq.eval] at hev
      have hsplit : ∑ i : Fin (2 * k), (if i ∈ A then (1 : ℝ) else -1) * x i =
          ∑ i ∈ A, x i - ∑ i ∈ B, x i := by
        rw [← Finset.sum_sdiff (Finset.subset_univ A), add_comm, ← hB_eq]
        have h1 : ∑ i ∈ A, (if i ∈ A then (1 : ℝ) else -1) * x i = ∑ i ∈ A, x i :=
          Finset.sum_congr rfl fun i hi => by simp [hi]
        have h2 : ∑ i ∈ B, (if i ∈ A then (1 : ℝ) else -1) * x i = -∑ i ∈ B, x i := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => by
            have hni : i ∉ A := Finset.disjoint_right.mp hdisj hi
            simp [hni]
        rw [h1, h2]; ring
      push_cast; linarith
    · have h1 : ∑ i ∈ A, x i ≤ (A.card : ℝ) :=
        (Finset.sum_le_sum fun i _ => (hx.1 i).2).trans (by simp)
      have h2 : 0 ≤ ∑ i ∈ B, x i := Finset.sum_nonneg fun i _ => (hx.1 i).1
      push_cast; linarith
  · intro hx
    have hbox : x ∈ unitCube (2 * k) := fun i => by
      have hne_univ : ({i} : Finset (Fin (2 * k))) ≠ Finset.univ := by
        intro h
        have hc := congr_arg Finset.card h
        simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
        omega
      have hhi := hx {i} ∅ (Finset.disjoint_empty_right _)
      have hlo := hx ∅ {i} (Finset.disjoint_empty_left _)
      simp only [parOppBisubmod, Finset.union_empty, Finset.empty_union, hne_univ, false_and,
        ite_false, Finset.sum_singleton, Finset.sum_empty, sub_zero, zero_sub,
        Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, Int.cast_one,
        Int.cast_zero] at hhi hlo
      exact ⟨by linarith, hhi⟩
    refine ⟨hbox, ?_, by simp [parOpp]⟩
    intro g hg
    simp only [parOpp, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨T, hTpar, rfl⟩ := hg
    have hsub := hx T (Finset.univ \ T) disjoint_sdiff_self_right
    have hunion : T ∪ (Finset.univ \ T) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ T)
    simp only [parOppBisubmod, hunion, hTpar, and_self, ite_true, Int.cast_sub, Int.cast_natCast,
      Int.cast_one] at hsub
    simp only [AffineIneq.eval]
    have hsplit : ∑ i : Fin (2 * k), (if i ∈ T then (1 : ℝ) else -1) * x i =
        ∑ i ∈ T, x i - ∑ i ∈ Finset.univ \ T, x i := by
      rw [← Finset.sum_sdiff (Finset.subset_univ T), add_comm]
      have h1 : ∑ i ∈ T, (if i ∈ T then (1 : ℝ) else -1) * x i = ∑ i ∈ T, x i :=
        Finset.sum_congr rfl fun i hi => by simp [hi]
      have h2 : ∑ i ∈ Finset.univ \ T, (if i ∈ T then (1 : ℝ) else -1) * x i =
          -∑ i ∈ Finset.univ \ T, x i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
      rw [h1, h2]; ring
    linarith

private lemma parOpp_bisubmod_arith (k a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ)
    (h9 : 2 * k = a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) :
    (if a1 + a5 = 2 * k ∧ a1 % 2 = k % 2 then (a1 : ℤ) - 1 else (a1 : ℤ)) +
    (if a1 + a3 + a7 + (a5 + a6 + a8) = 2 * k ∧ (a1 + a3 + a7) % 2 = k % 2
      then ((a1 + a3 + a7 : ℕ) : ℤ) - 1 else ((a1 + a3 + a7 : ℕ) : ℤ)) ≤
    (if a1 + a2 + a3 + (a4 + a5 + a6) = 2 * k ∧ (a1 + a2 + a3) % 2 = k % 2
      then ((a1 + a2 + a3 : ℕ) : ℤ) - 1 else ((a1 + a2 + a3 : ℕ) : ℤ)) +
    (if a1 + a4 + a7 + (a2 + a5 + a8) = 2 * k ∧ (a1 + a4 + a7) % 2 = k % 2
      then ((a1 + a4 + a7 : ℕ) : ℤ) - 1 else ((a1 + a4 + a7 : ℕ) : ℤ)) := by
  split_ifs <;> omega

private lemma parOppBisubmod_isBisubmodular (k : ℕ) (hk : 1 ≤ k) :
    IsBisubmodular (parOppBisubmod k) := by
  classical
  constructor
  · have hne : (∅ : Finset (Fin (2 * k))) ≠ Finset.univ := by
      intro h
      have hc := congr_arg Finset.card h
      simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hc
      omega
    simp [parOppBisubmod, hne]
  · intro A₁ B₁ A₂ B₂ h1 h2
    have hdisj1 : ∀ i, i ∈ A₁ → i ∈ B₁ → False := fun i ha hb => Finset.disjoint_left.mp h1 ha hb
    have hdisj2 : ∀ i, i ∈ A₂ → i ∈ B₂ → False := fun i ha hb => Finset.disjoint_left.mp h2 ha hb
    set rAA : ℕ := ∑ i : Fin (2 * k), if i ∈ A₁ ∧ i ∈ A₂ then 1 else 0
    set rAB : ℕ := ∑ i : Fin (2 * k), if i ∈ A₁ ∧ i ∈ B₂ then 1 else 0
    set rAO : ℕ := ∑ i : Fin (2 * k), if i ∈ A₁ ∧ i ∉ A₂ ∧ i ∉ B₂ then 1 else 0
    set rBA : ℕ := ∑ i : Fin (2 * k), if i ∈ B₁ ∧ i ∈ A₂ then 1 else 0
    set rBB : ℕ := ∑ i : Fin (2 * k), if i ∈ B₁ ∧ i ∈ B₂ then 1 else 0
    set rBO : ℕ := ∑ i : Fin (2 * k), if i ∈ B₁ ∧ i ∉ A₂ ∧ i ∉ B₂ then 1 else 0
    set rOA : ℕ := ∑ i : Fin (2 * k), if i ∉ A₁ ∧ i ∉ B₁ ∧ i ∈ A₂ then 1 else 0
    set rOB : ℕ := ∑ i : Fin (2 * k), if i ∉ A₁ ∧ i ∉ B₁ ∧ i ∈ B₂ then 1 else 0
    set rOO : ℕ := ∑ i : Fin (2 * k), if i ∉ A₁ ∧ i ∉ B₁ ∧ i ∉ A₂ ∧ i ∉ B₂ then 1 else 0
    have hcard_sum : ∀ S : Finset (Fin (2 * k)), S.card = ∑ i : Fin (2 * k), if i ∈ S then 1 else 0 := fun S => by
      simp [Finset.sum_boole]
    have hA1 : A₁.card = rAA + rAB + rAO := by
      rw [hcard_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha1 : i ∈ A₁ <;> by_cases ha2 : i ∈ A₂ <;> by_cases hb2 : i ∈ B₂ <;>
        simp [ha1, ha2, hb2]
      exact absurd hb2 (fun hb => hdisj2 i ha2 hb)
    have hB1 : B₁.card = rBA + rBB + rBO := by
      rw [hcard_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hb1 : i ∈ B₁ <;> by_cases ha2 : i ∈ A₂ <;> by_cases hb2 : i ∈ B₂ <;>
        simp [hb1, ha2, hb2]
      exact absurd hb2 (fun hb => hdisj2 i ha2 hb)
    have hA2 : A₂.card = rAA + rBA + rOA := by
      rw [hcard_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha1 : i ∈ A₁ <;> by_cases hb1 : i ∈ B₁ <;> by_cases ha2 : i ∈ A₂ <;>
        simp [ha1, hb1, ha2]
      exact absurd hb1 (fun hb => hdisj1 i ha1 hb)
    have hB2 : B₂.card = rAB + rBB + rOB := by
      rw [hcard_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha1 : i ∈ A₁ <;> by_cases hb1 : i ∈ B₁ <;> by_cases hb2 : i ∈ B₂ <;>
        simp [ha1, hb1, hb2]
      exact absurd hb1 (fun hb => hdisj1 i ha1 hb)
    have hAi : (A₁ ∩ A₂).card = rAA := by
      rw [hcard_sum]; refine Finset.sum_congr rfl fun i _ => by simp
    have hBi : (B₁ ∩ B₂).card = rBB := by
      rw [hcard_sum]; refine Finset.sum_congr rfl fun i _ => by simp
    have hAu : ((A₁ ∪ A₂) \ (B₁ ∪ B₂)).card = rAA + rAO + rOA := by
      rw [hcard_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha1 : i ∈ A₁ <;> by_cases hb1 : i ∈ B₁ <;> by_cases ha2 : i ∈ A₂ <;> by_cases hb2 : i ∈ B₂
      all_goals first
        | exact absurd hb1 (fun hb => hdisj1 i ha1 hb)
        | exact absurd hb2 (fun hb => hdisj2 i ha2 hb)
        | simp [ha1, hb1, ha2, hb2]
    have hBu : ((B₁ ∪ B₂) \ (A₁ ∪ A₂)).card = rBB + rBO + rOB := by
      rw [hcard_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha1 : i ∈ A₁ <;> by_cases hb1 : i ∈ B₁ <;> by_cases ha2 : i ∈ A₂ <;> by_cases hb2 : i ∈ B₂
      all_goals first
        | exact absurd hb1 (fun hb => hdisj1 i ha1 hb)
        | exact absurd hb2 (fun hb => hdisj2 i ha2 hb)
        | simp [ha1, hb1, ha2, hb2]
    have htot : 2 * k = rAA + rAB + rAO + rBA + rBB + rBO + rOA + rOB + rOO := by
      have h2k : 2 * k = ∑ _i : Fin (2 * k), (1 : ℕ) := by simp
      rw [h2k]
      simp only [rAA, rAB, rAO, rBA, rBB, rBO, rOA, rOB, rOO, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha1 : i ∈ A₁ <;> by_cases hb1 : i ∈ B₁ <;> by_cases ha2 : i ∈ A₂ <;> by_cases hb2 : i ∈ B₂
      all_goals first
        | exact absurd hb1 (fun hb => hdisj1 i ha1 hb)
        | exact absurd hb2 (fun hb => hdisj2 i ha2 hb)
        | simp [ha1, hb1, ha2, hb2]
    have heq_univ_iff : ∀ S : Finset (Fin (2 * k)), S = Finset.univ ↔ S.card = 2 * k := fun S =>
      ⟨fun h => by rw [h, Finset.card_univ, Fintype.card_fin],
       fun h => Finset.eq_univ_of_card S (by simpa using h)⟩
    have hdi : Disjoint (A₁ ∩ A₂) (B₁ ∩ B₂) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left h1
    have hdu : Disjoint ((A₁ ∪ A₂) \ (B₁ ∪ B₂)) ((B₁ ∪ B₂) \ (A₁ ∪ A₂)) :=
      Finset.disjoint_left.mpr fun i hL hR => (Finset.mem_sdiff.mp hL).2 (Finset.mem_sdiff.mp hR).1
    have hu1 : (A₁ ∪ B₁ = Finset.univ) ↔ rAA + rAB + rAO + (rBA + rBB + rBO) = 2 * k := by
      rw [heq_univ_iff, Finset.card_union_of_disjoint h1, hA1, hB1]
    have hu2 : (A₂ ∪ B₂ = Finset.univ) ↔ rAA + rBA + rOA + (rAB + rBB + rOB) = 2 * k := by
      rw [heq_univ_iff, Finset.card_union_of_disjoint h2, hA2, hB2]
    have hui : (A₁ ∩ A₂ ∪ B₁ ∩ B₂ = Finset.univ) ↔ rAA + rBB = 2 * k := by
      rw [heq_univ_iff, Finset.card_union_of_disjoint hdi, hAi, hBi]
    have huu : (((A₁ ∪ A₂) \ (B₁ ∪ B₂)) ∪ ((B₁ ∪ B₂) \ (A₁ ∪ A₂)) = Finset.univ) ↔
        rAA + rAO + rOA + (rBB + rBO + rOB) = 2 * k := by
      rw [heq_univ_iff, Finset.card_union_of_disjoint hdu, hAu, hBu]
    simp only [parOppBisubmod, hu1, hu2, hui, huu, hA1, hA2, hAi, hAu]
    exact parOpp_bisubmod_arith k rAA rAB rAO rBA rBB rBO rOA rOB rOO htot

/-- Complete proof of Claim `C17` (`lem_par_opp_facets`): Jeroslow's facet characterization of
`PAR_{2k}^{(opp)}`, bisubmodular polyhedron equality, and strict irredundancy for `k ≥ 2`. -/
theorem lem_par_opp_facets (k : ℕ) (hk : 1 ≤ k) :
    (parOpp k).polytope = convexHull ℝ (parOppVerts k) ∧
    IsBisubmodular (parOppBisubmod k) ∧
    (parOpp k).polytope = bisubmodularPolyhedron (parOppBisubmod k) ∧
    (2 ≤ k →
      (parOpp k).ineqs.Nodup ∧
      ∀ g ∈ (parOpp k).ineqs,
        ∃ x' : Fin (2 * k) → ℝ,
          (∀ i : Fin (2 * k), 0 < x' i ∧ x' i < 1) ∧
          g.eval x' < 0 ∧
          (∀ g' ∈ (parOpp k).ineqs, g' ≠ g → 0 < g'.eval x')) := by
  classical
  refine ⟨parOpp_polytope_eq_convexHull k, parOppBisubmod_isBisubmodular k hk,
    parOpp_polytope_eq_bisubmod k hk, ?_⟩
  intro hk2
  constructor
  · -- (parOpp k).ineqs.Nodup
    refine List.Nodup.map ?_ (Finset.nodup_toList _)
    intro T₁ T₂ heq
    have ha : (fun i : Fin (2 * k) => if i ∈ T₁ then (1 : ℝ) else -1) =
        (fun i => if i ∈ T₂ then (1 : ℝ) else -1) := congr_arg AffineIneq.a heq
    ext i
    have hi := congr_fun ha i
    by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [h1, h2] at hi ⊢ <;> linarith
  · -- Strict irredundancy witness x'_i = 1 - ε (i ∈ T), ε (i ∉ T) with ε = 1 / (4k)
    intro g hg
    simp only [parOpp, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨T, hTpar, rfl⟩ := hg
    let ε : ℝ := 1 / (4 * (k : ℝ))
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < 1 / 2 := by
      simp only [ε]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    let x' : Fin (2 * k) → ℝ := fun i => if i ∈ T then 1 - ε else ε
    refine ⟨x', fun i => by by_cases hi : i ∈ T <;> simp only [x', hi, ite_true, ite_false] <;> constructor <;> linarith,
      ?_, ?_⟩
    · -- g_T.eval x' = 2kε - 1 = -1/2 < 0
      rw [l1VertDist_eq_eval]
      have hl1 : l1VertDist x' T = 2 * (k : ℝ) * ε := by
        unfold l1VertDist
        have hterm : ∀ i : Fin (2 * k), (if i ∈ T then 1 - x' i else x' i) = ε := fun i => by
          by_cases hi : i ∈ T <;> simp [x', hi]
        rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      have h2kε : 2 * (k : ℝ) * ε = 1 / 2 := by
        simp only [ε]; field_simp; ring
      rw [hl1, h2kε]; norm_num
    · -- For any T' ≠ T of the same parity, |T △ T'| ≥ 2 so g_{T'}.eval x' ≥ 2(1 - ε) - 1 - ... > 0
      intro g' hg' hne
      simp only [parOpp, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hg'
      obtain ⟨T', hT'par, rfl⟩ := hg'
      have hTT' : T' ≠ T := fun h => hne (by subst h; rfl)
      rw [l1VertDist_eq_eval]
      -- Compute l1VertDist x' T' = |T' △ T| * (1 - ε) + (2k - |T' △ T|) * ε
      set D : Finset (Fin (2 * k)) := symmDiff T' T
      have hD_even : D.card % 2 = 0 := by
        have h1 : D.card = (T' \ T).card + (T \ T').card := by
          have hd : Disjoint (T' \ T) (T \ T') :=
            Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
          rw [show D = (T' \ T) ∪ (T \ T') from Finset.symmDiff_def T' T, Finset.card_union_of_disjoint hd]
        have h2 := Finset.card_sdiff_add_card_inter T' T
        have h3 := Finset.card_sdiff_add_card_inter T T'
        rw [Finset.inter_comm] at h3
        omega
      have hD_ne : D ≠ ∅ := fun h => hTT' (symmDiff_eq_bot.mp h)
      have hD_ge2 : 2 ≤ D.card := by
        have hpos : 0 < D.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD_ne)
        omega
      have hl1 : l1VertDist x' T' = (D.card : ℝ) * (1 - 2 * ε) + 2 * (k : ℝ) * ε := by
        unfold l1VertDist
        have hterm : ∀ i : Fin (2 * k), (if i ∈ T' then 1 - x' i else x' i) =
            (if i ∈ D then (1 - 2 * ε) else 0) + ε := fun i => by
          by_cases h1 : i ∈ T' <;> by_cases h2 : i ∈ T <;>
            simp [D, Finset.mem_symmDiff, x', h1, h2] <;> ring
        rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hDsum : ∑ i : Fin (2 * k), (if i ∈ D then 1 - 2 * ε else 0) = (D.card : ℝ) * (1 - 2 * ε) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
        rw [hDsum]; push_cast; ring
      have h2kε : 2 * (k : ℝ) * ε = 1 / 2 := by
        simp only [ε]; field_simp; ring
      have hD_R : (2 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD_ge2
      have h1m2ε : (0 : ℝ) < 1 - 2 * ε := by linarith
      have hprod_ge : 2 * (1 - 2 * ε) ≤ (D.card : ℝ) * (1 - 2 * ε) := by nlinarith
      have h4ε : 4 * ε ≤ 1 / 2 := by
        simp only [ε]
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        rw [show 4 * (1 / (4 * (k : ℝ))) = 1 / (k : ℝ) by field_simp]
        rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
      rw [hl1, h2kε]
      linarith

/-! ### Part 7: Assembly of Claim `C19` (`thm_seven_cliffs_a`) -/

/-- Complete proof of Claim `C19` (`thm_seven_cliffs_a`). -/
theorem thm_seven_cliffs_a (k : ℕ) (hk : 1 ≤ k) :
    let R := bisubmodularRk k
    IsBisubmodular (unifBaseBisubmod k) ∧
    bisubmodularPolyhedron (unifBaseBisubmod k) =
      {x : Fin (2 * k) → ℝ | x ∈ unitCube (2 * k) ∧ ∑ i, x i = (k : ℝ)} ∧
    bisubmodularPolyhedron (unifBaseBisubmod k) =
      convexHull ℝ {x : Fin (2 * k) → ℝ | x ∈ binaryCube (2 * k) ∧ ∑ i, x i = (k : ℝ)} ∧
    R.polytope =
      bisubmodularPolyhedron (parOppBisubmod k) ∩ bisubmodularPolyhedron (unifBaseBisubmod k) ∧
    R.intHull = ∅ ∧
    cgRank R = (k : ℕ∞) ∧
    splitRank R = (k : ℕ∞) ∧
    (k : ℕ∞) ≤ bccRank R ∧
    (k : ℕ∞) ≤ lsRank R ∧
    (k : ℕ∞) ≤ lsPlusRank R ∧
    (k : ℕ∞) ≤ saRank R ∧
    ((max 1 ((4 * k) / 5) : ℕ) : ℕ∞) ≤ lasRank R ∧
    lasRank R ≤ (k : ℕ∞) := by
  intro R
  have hbisub_u : IsBisubmodular (unifBaseBisubmod k) := unifBaseBisubmod_isBisubmodular k
  have hpoly_u : bisubmodularPolyhedron (unifBaseBisubmod k) =
      {x : Fin (2 * k) → ℝ | x ∈ unitCube (2 * k) ∧ ∑ i, x i = (k : ℝ)} :=
    unifBaseBisubmod_polyhedron_eq k hk
  have hhull_u : bisubmodularPolyhedron (unifBaseBisubmod k) =
      convexHull ℝ {x : Fin (2 * k) → ℝ | x ∈ binaryCube (2 * k) ∧ ∑ i, x i = (k : ℝ)} := by
    rw [hpoly_u, unifBase_eq_convexHull k]
  have hR_inter : R.polytope =
      bisubmodularPolyhedron (parOppBisubmod k) ∩ bisubmodularPolyhedron (unifBaseBisubmod k) := by
    rw [← parOpp_polytope_eq_bisubmod k hk, hpoly_u]
    ext x
    dsimp only [R]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Relaxation01.polytope, bisubmodularRk,
      parOpp, List.mem_singleton, forall_eq, AffineIneq.eval, one_mul, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · rintro ⟨hbox, hineq, heq⟩
      exact ⟨⟨hbox, hineq⟩, hbox, by linarith⟩
    · rintro ⟨⟨hbox, hineq⟩, _, hsum⟩
      exact ⟨hbox, hineq, by linarith⟩
  have hint : R.intHull = ∅ := bisubmodularRk_intHull_empty k
  have hcg_le : cgRank R ≤ (k : ℕ∞) := bisubmodularRk_cgRank_le k hk
  have hsc_ge : (k : ℕ∞) ≤ splitRank R := by
    have h := le_hierarchyRank_of_mem_not_mem
      (H := fun t => iterClosure splitClosure t R.polytope) (target := R.intHull)
      (iterClosure_antitone (fun _ => Set.inter_subset_left) _)
      (uLayer_subset_split k hk (k - 1) le_rfl (halfVec_mem_uLayer k)) (by rw [hint]; simp)
    rw [Nat.sub_add_cancel hk] at h; exact h
  have hlsp_ge : (k : ℕ∞) ≤ lsPlusRank R := by
    have h := le_hierarchyRank_of_mem_not_mem
      (H := fun t => iterClosure lsPlusClosure t R.polytope) (target := R.intHull)
      (iterClosure_antitone (fun _ => fun _ hx => hx.1) _)
      (uLayer_subset_lsPlus k hk (k - 1) le_rfl (halfVec_mem_uLayer k)) (by rw [hint]; simp)
    rw [Nat.sub_add_cancel hk] at h; exact h
  have hsa_ge : (k : ℕ∞) ≤ saRank R := by
    have h := le_hierarchyRank_of_mem_not_mem
      (H := fun t => saSet R t) (target := R.intHull)
      (saSet_antitone R)
      (bisubmodularRk_sa_nonempty k hk) (by rw [hint]; simp)
    rw [Nat.sub_add_cancel hk] at h; exact h
  have hlas_ge : ((max 1 ((4 * k) / 5) : ℕ) : ℕ∞) ≤ lasRank R := by
    have h := le_hierarchyRank_of_mem_not_mem
      (H := fun t => lasSet R t) (target := R.intHull)
      (lasSet_antitone R)
      (bisubmodularRk_las_nonempty k hk) (by rw [hint]; simp)
    have hpos : 1 ≤ max 1 ((4 * k) / 5) := le_max_left _ _
    rw [Nat.sub_add_cancel hpos] at h; exact h
  have hlas_le : lasRank R ≤ (k : ℕ∞) := bisubmodularRk_lasRank_le k
  have hsc_le_cg : splitRank R ≤ cgRank R := splitRank_le_cgRank R
  have hls_ge : (k : ℕ∞) ≤ lsRank R := hlsp_ge.trans (lsPlusRank_le_lsRank R)
  have hbcc_ge : (k : ℕ∞) ≤ bccRank R := hls_ge.trans (lsRank_le_bccRank R)
  exact ⟨hbisub_u, hpoly_u, hhull_u, hR_inter, hint,
         le_antisymm hcg_le (hsc_ge.trans hsc_le_cg),
         le_antisymm (hsc_le_cg.trans hcg_le) hsc_ge,
         hbcc_ge, hls_ge, hlsp_ge, hsa_ge, hlas_ge, hlas_le⟩

end Hierarchies.Proofs.Bisubmodular
