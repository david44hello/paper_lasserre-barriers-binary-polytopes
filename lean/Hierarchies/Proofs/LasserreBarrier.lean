-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Hierarchies.Defs.PolytopeFamilies
public import Hierarchies.Proofs.HierarchyProps

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Dual-BCH Independence, Cropped Hypercube Equivalence, and Universal Lasserre Barrier Core

Contains:
- `lem_bch_indep_proved` (C11): antipodal symmetry, support bound `≤ 2(n + 1)^r`, and exact
  `(2r + 1)`-wise independence of the extended binary dual-BCH distribution `D_BCH^+(n, r)`.
- `lem_psym_cropped_cube_proved` (C13): exact polytope equality
  `P_sym(n, r) = Q_{n, (n - c_opt(n, r)) / 2}`.
- Walsh--Fourier Möbius inversion and spin-moment change of basis for arbitrary moment vectors.
- Universal `W₀(c)` Lasserre lower bound via Abel summation (`halfVec_mem_lasSet_of_W0_quad_bound`).
- Unified `(2r + 1)`-wise independent degree-`r` SOS refutation for both `P` and `Q(P)`
  (`lasSet_empty_of_indep_dist` and `lasSet_coneLift_subset_zero_of_indep_dist`).
-/

open scoped BigOperators
open Matrix

noncomputable section

namespace Hierarchies.Proofs

/-! ## Section 1: Dual-BCH `(2r + 1)`-wise Independence (C11) -/

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2Sign, h10, h11]

lemma zmod2Sign_add_one (a : ZMod 2) :
    zmod2Sign (a + 1) = -zmod2Sign a := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> simp [zmod2Sign, h10, h11]

lemma zmod2Sign_sq (a : ZMod 2) : zmod2Sign a * zmod2Sign a = 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> simp [zmod2Sign, h10]

lemma zmod2Sign_prod {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    ∏ i ∈ s, zmod2Sign (f i) = zmod2Sign (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmod2Sign]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zmod2Sign_add, ih]

/-- Character sum over a finite additive group vanishes for every non-trivial homomorphism into `ZMod 2`. -/
lemma sum_zmod2Sign_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (L : G →+ ZMod 2) (v₀ : G) (hv₀ : L v₀ = 1) :
    ∑ v : G, zmod2Sign (L v) = 0 := by
  have hshift : ∑ v : G, zmod2Sign (L v) = ∑ v : G, zmod2Sign (L (v + v₀)) := by
    refine Fintype.sum_equiv (Equiv.addRight v₀).symm _ _ (fun v => by simp)
  have hneg : ∑ v : G, zmod2Sign (L (v + v₀)) = -∑ v : G, zmod2Sign (L v) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_add, hv₀, zmod2Sign_add_one]
  linarith

/-- Frobenius squaring in `GaloisField 2 m` extends odd power sums `∑ α_i^{2j+1} = 0` (`j < r`)
to all power sums `∑ α_i^k = 0` for `1 ≤ k ≤ 2r`. -/
lemma galoisField2_power_sum_zero {m r : ℕ} {α : Type*} (S : Finset α) (f : α → GaloisField 2 m)
    (hodd : ∀ j : Fin r, ∑ i ∈ S, (f i) ^ (2 * j.val + 1) = 0) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 2 * r → ∑ i ∈ S, (f i) ^ k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1 hkr
    by_cases hpar : k % 2 = 1
    · have hj : k / 2 < r := by omega
      have hkeq : 2 * (k / 2) + 1 = k := by omega
      have h := hodd ⟨k / 2, hj⟩
      simpa [hkeq] using h
    · have hk2 : 1 ≤ k / 2 := by omega
      have hklt : k / 2 < k := by omega
      have hkle : k / 2 ≤ 2 * r := by omega
      have hhalf := ih (k / 2) hklt hk2 hkle
      have hkeq : 2 * (k / 2) = k := by omega
      have hchar : CharP (GaloisField 2 m) 2 := inferInstance
      have hfrob : (∑ i ∈ S, (f i) ^ (k / 2)) ^ 2 = ∑ i ∈ S, ((f i) ^ (k / 2)) ^ 2 := by
        have hF := map_sum (frobenius (GaloisField 2 m) 2) (fun i => (f i) ^ (k / 2)) S
        simp only [frobenius_def] at hF
        exact hF
      have hpow : ∀ i ∈ S, ((f i) ^ (k / 2)) ^ 2 = (f i) ^ k := fun i _ => by
        rw [← pow_mul, show k / 2 * 2 = k by omega]
      rw [← Finset.sum_congr rfl hpow, ← hfrob, hhalf, zero_pow (by norm_num)]

/-- A nonempty finite set of distinct nonzero elements in a field cannot have all power sums
`∑ a_i^k = 0` for `1 ≤ k ≤ |S|` (Vandermonde nonsingularity). -/
lemma exists_power_sum_ne_zero_of_injective {K : Type*} [Field K] {ι : Type*}
    (S : Finset ι) (hS : S.Nonempty) (a : ι → K)
    (hinj : Set.InjOn a (S : Set ι)) (hne0 : ∀ i ∈ S, a i ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ S.card ∧ ∑ i ∈ S, (a i) ^ k ≠ 0 := by
  by_contra hall
  push_neg at hall
  set t := S.card
  have ht : 0 < t := Finset.card_pos.mpr hS
  let e : Fin t ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let v : Fin t → K := fun p => a (e p).val
  have hv_inj : Function.Injective v := by
    intro p q hpq
    have h1 := hinj (e p).property (e q).property hpq
    exact e.injective (Subtype.ext h1)
  have hv_ne0 : ∀ p : Fin t, v p ≠ 0 := fun p => hne0 (e p).val (e p).property
  let V : Matrix (Fin t) (Fin t) K := Matrix.vandermonde v
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hne : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr (fun h => hne (hv_inj h.symm))
  have hmul : Vᵀ.mulVec v = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hsum : (∑ p : Fin t, v p ^ j.val * v p) = ∑ i ∈ S, a i ^ (j.val + 1) := by
      have h1 : ∀ p : Fin t, v p ^ j.val * v p = a (e p).val ^ (j.val + 1) := fun p => by
        rw [pow_succ]
      simp_rw [h1]
      rw [← Finset.sum_attach S (fun i => a i ^ (j.val + 1))]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum]
    exact hall (j.val + 1) (by omega) (by omega)
  have hdetT : Vᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hv0 : v = 0 := by
    have hinv : IsUnit Vᵀ.det := isUnit_iff_ne_zero.mpr hdetT
    have h1 := congrArg (Vᵀ⁻¹.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact h1
  have h0 : v ⟨0, ht⟩ = 0 := congrFun hv0 ⟨0, ht⟩
  exact hv_ne0 ⟨0, ht⟩ h0

/-- Existence of a linear functional separating a nonzero vector in a finite-dimensional vector space. -/
lemma exists_linearMap_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {x : V} (hx : x ≠ 0) :
    ∃ φ : V →ₗ[K] K, φ x ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace K V
  have hne : ∃ i, b.repr x i ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hx
    have h0 : b.repr x = 0 := Finsupp.ext hall
    exact b.repr.injective (by rw [h0, map_zero])
  rcases hne with ⟨i, hi⟩
  exact ⟨b.coord i, hi⟩

/-- Cardinality of `BCHParam m r` is `2 * 2^{m * r} = 2 * ((2^m - 1) + 1)^r`. -/
lemma card_bchParam (m r : ℕ) (hm0 : m ≠ 0) :
    letI : Fintype (BCHParam m r) := Fintype.ofFinite _
    Fintype.card (BCHParam m r) = 2 * ((2 ^ m - 1) + 1) ^ r := by
  classical
  letI : Fintype (BCHParam m r) := Fintype.ofFinite _
  have : Finite (GaloisField 2 m →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f => (f : GaloisField 2 m → ZMod 2)) DFunLike.coe_injective
  letI : Fintype (GaloisField 2 m →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 m) = m := GaloisField.finrank 2 hm0
  let b : Module.Basis (Fin m) (ZMod 2) (GaloisField 2 m) :=
    (Module.finBasis (ZMod 2) (GaloisField 2 m)).reindex (finCongr hfin)
  let eDual : (GaloisField 2 m →ₗ[ZMod 2] ZMod 2) ≃ (Fin m → ZMod 2) :=
    { toFun := fun φ i => φ (b i)
      invFun := fun v => b.constr (ZMod 2) v
      left_inv := fun φ => b.ext fun i => by simp
      right_inv := fun v => by ext i; simp }
  have hdual_card : Fintype.card (GaloisField 2 m →ₗ[ZMod 2] ZMod 2) = 2 ^ m := by
    rw [Fintype.card_congr eDual, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  have hsub : (2 ^ m - 1) + 1 = 2 ^ m := Nat.sub_add_cancel h1
  rw [hsub]
  calc Fintype.card (BCHParam m r)
      = Fintype.card (ZMod 2) * Fintype.card (Fin r → (GaloisField 2 m →ₗ[ZMod 2] ZMod 2)) := by
          convert Fintype.card_prod (ZMod 2) (Fin r → (GaloisField 2 m →ₗ[ZMod 2] ZMod 2))
    _ = 2 * (Fintype.card (GaloisField 2 m →ₗ[ZMod 2] ZMod 2)) ^ r := by
          rw [ZMod.card, Fintype.card_fun, Fintype.card_fin]
    _ = 2 * (2 ^ m) ^ r := by rw [hdual_card]

/-- C11 (`lem_bch_indep`): Extended binary dual-BCH distribution `D_BCH^+(n, r)` has support
of size `≤ 2(n + 1)^r`, is antipodally symmetric, and is exact `(2r + 1)`-wise independent. -/
theorem lem_bch_indep_proved (m r : ℕ) (hm : 3 ≤ m) (hr1 : 1 ≤ r) (hr : 2 * r ≤ (2 ^ m - 1) - 1) :
    have hm0 : m ≠ 0 := by omega
    (pKraw m r hm0).nonBoxFacetCount ≤ 2 * ((2 ^ m - 1) + 1) ^ r ∧
    (∀ v : BCHParam m r, ∃ v' : BCHParam m r,
      bchSignVec m r hm0 v' = fun i => -bchSignVec m r hm0 v i) ∧
    (∀ S : Finset (Fin (2 ^ m - 1)), S.Nonempty → S.card ≤ 2 * r + 1 →
      letI : Fintype (BCHParam m r) := Fintype.ofFinite _
      ∑ v : BCHParam m r, ∏ i ∈ S, bchSignVec m r hm0 v i = 0) := by
  have hm0 : m ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- Support size bound
    classical
    letI : Fintype (BCHParam m r) := Fintype.ofFinite _
    dsimp only [pKraw, Relaxation01.nonBoxFacetCount]
    rw [List.length_map, Finset.length_toList]
    have hcard := card_bchParam m r hm0
    calc (Finset.univ.image (bchSignVec m r hm0)).card
        ≤ (Finset.univ : Finset (BCHParam m r)).card := Finset.card_image_le
      _ = 2 * ((2 ^ m - 1) + 1) ^ r := by
          rw [Finset.card_univ]
          exact hcard
  · -- Antipodal symmetry
    intro v
    refine ⟨(v.1 + 1, v.2), ?_⟩
    funext i
    simp only [bchSignVec]
    rw [show (v.1 + 1) + ∑ j : Fin r, v.2 j (((bchAlpha m hm0 i : (GaloisField 2 m)ˣ) : GaloisField 2 m) ^ (2 * j.val + 1)) =
      (v.1 + ∑ j : Fin r, v.2 j (((bchAlpha m hm0 i : (GaloisField 2 m)ˣ) : GaloisField 2 m) ^ (2 * j.val + 1))) + 1 by ring]
    exact zmod2Sign_add_one _
  · -- Exact (2r + 1)-wise independence
    intro S hS hScard
    letI : Fintype (BCHParam m r) := Fintype.ofFinite _
    let α : Fin (2 ^ m - 1) → GaloisField 2 m :=
      fun i => ((bchAlpha m hm0 i : (GaloisField 2 m)ˣ) : GaloisField 2 m)
    -- Define the linear functional L : BCHParam m r →+ ZMod 2
    let L : BCHParam m r →+ ZMod 2 :=
      { toFun := fun v => ∑ i ∈ S, (v.1 + ∑ j : Fin r, v.2 j (α i ^ (2 * j.val + 1)))
        map_zero' := by simp
        map_add' := fun u v => by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, LinearMap.add_apply]
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_add_distrib]
          ring }
    have hprod_eq : ∀ v : BCHParam m r,
        ∏ i ∈ S, bchSignVec m r hm0 v i = zmod2Sign (L v) := fun v => by
      simpa [bchSignVec, L, α] using zmod2Sign_prod S (fun i => v.1 + ∑ j : Fin r, v.2 j (α i ^ (2 * j.val + 1)))
    simp_rw [hprod_eq]
    -- Show L is nontrivial: find v₀ with L v₀ = 1
    have hL_ne : ∃ v₀ : BCHParam m r, L v₀ = 1 := by
      by_cases hpar : S.card % 2 = 1
      · refine ⟨(1, 0), ?_⟩
        simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, LinearMap.zero_apply,
          Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h1 : (S.card : ZMod 2) = ((S.card % 2 : ℕ) : ZMod 2) := by
          rw [ZMod.natCast_mod]
        rw [h1, hpar]
        rfl
      · -- Even cardinality: 2 ≤ S.card ≤ 2r
        have hScard_le : S.card ≤ 2 * r := by omega
        have hα_inj : Set.InjOn α (S : Set (Fin (2 ^ m - 1))) := by
          intro i _ j _ hij
          exact (bchAlpha m hm0).injective (Units.ext hij)
        have hα_ne0 : ∀ i ∈ S, α i ≠ 0 := fun i _ => Units.ne_zero (bchAlpha m hm0 i)
        have hex_k := exists_power_sum_ne_zero_of_injective S hS α hα_inj hα_ne0
        -- Hence some odd power j < r has nonzero sum
        have hex_j : ∃ j : Fin r, ∑ i ∈ S, (α i) ^ (2 * j.val + 1) ≠ 0 := by
          by_contra hall
          push_neg at hall
          rcases hex_k with ⟨k, hk1, hkS, hkne⟩
          exact hkne (galoisField2_power_sum_zero S α hall k hk1 (le_trans hkS hScard_le))
        rcases hex_j with ⟨j₀, hj₀⟩
        haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        haveI : Module.Finite (ZMod 2) (GaloisField 2 m) := Module.Finite.of_finite
        rcases exists_linearMap_ne_zero (K := ZMod 2) hj₀ with ⟨φ, hφ⟩
        have hφ1 : φ (∑ i ∈ S, (α i) ^ (2 * j₀.val + 1)) = 1 := by
          generalize hval : φ (∑ i ∈ S, (α i) ^ (2 * j₀.val + 1)) = c at hφ ⊢
          fin_cases c
          · exact absurd rfl hφ
          · rfl
        classical
        refine ⟨(0, fun j => if j = j₀ then φ else 0), ?_⟩
        simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_add]
        have hinner : ∀ i ∈ S,
            (∑ j : Fin r, (if j = j₀ then φ else 0) (α i ^ (2 * j.val + 1))) =
              φ (α i ^ (2 * j₀.val + 1)) := fun i _ => by
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        rw [Finset.sum_congr rfl hinner, ← map_sum]
        exact hφ1
    rcases hL_ne with ⟨v₀, hv₀⟩
    exact sum_zmod2Sign_eq_zero L v₀ hv₀

/-! ## Section 2: `P_sym(n, r)` equals Cropped Hypercube (C13) -/

lemma eval_spinHalfspace {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    (spinHalfspace a c).eval x = c - ∑ i : Fin n, a i * (2 * x i - 1) := by
  simp only [spinHalfspace, AffineIneq.eval]
  have h : (∑ i : Fin n, a i * (2 * x i - 1)) =
      (∑ i : Fin n, 2 * a i * x i) - ∑ i : Fin n, a i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- C13 (`lem_psym_cropped_cube`): `P_sym(n, r)` coincides with the cropped hypercube
`Q_{n, (n - c_opt(n, r)) / 2}`. -/
theorem lem_psym_cropped_cube_proved (n r : ℕ) :
    (pSym n r).polytope =
      (croppedCube n (((n : ℝ) - (cOpt n r : ℝ)) / 2)).polytope := by
  classical
  ext x
  simp only [Relaxation01.polytope, pSym, croppedCube, Set.mem_setOf_eq, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, true_and, List.not_mem_nil, false_implies,
    forall_const, and_true]
  constructor
  · rintro ⟨hx, hineq, _⟩
    refine ⟨hx, ?_, fun _ => trivial⟩
    rintro g ⟨I, rfl⟩
    let s : Fin n → Bool := fun i => decide (i ∈ I)
    have hs := hineq (spinHalfspace (fun i => if s i then 1 else -1) (cOpt n r : ℝ)) ⟨s, rfl⟩
    rw [eval_spinHalfspace] at hs
    have hsum :
        (∑ i : Fin n, (if s i then (1 : ℝ) else -1) * (2 * x i - 1)) =
        (n : ℝ) - 2 * ((I.card : ℝ) - ∑ i : Fin n, (if i ∈ I then (1 : ℝ) else -1) * x i) := by
      have hcard : (I.card : ℝ) = ∑ i : Fin n, if i ∈ I then (1 : ℝ) else 0 := by
        simp [Finset.sum_boole]
      have hn : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      rw [hcard, hn, mul_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I <;> simp [s, hi] <;> ring
    simp only [AffineIneq.eval]
    linarith
  · rintro ⟨hx, hineq, _⟩
    refine ⟨hx, ?_, fun _ => trivial⟩
    rintro g ⟨s, rfl⟩
    let I : Finset (Fin n) := Finset.univ.filter fun i => s i = true
    have hI := hineq { d := (I.card : ℝ) - (((n : ℝ) - (cOpt n r : ℝ)) / 2),
                       a := fun i => if i ∈ I then 1 else -1 } ⟨I, rfl⟩
    simp only [AffineIneq.eval] at hI
    rw [eval_spinHalfspace]
    have hsum :
        (∑ i : Fin n, (if s i then (1 : ℝ) else -1) * (2 * x i - 1)) =
        (n : ℝ) - 2 * ((I.card : ℝ) - ∑ i : Fin n, (if i ∈ I then (1 : ℝ) else -1) * x i) := by
      have hcard : (I.card : ℝ) = ∑ i : Fin n, if i ∈ I then (1 : ℝ) else 0 := by
        simp [Finset.sum_boole]
      have hn : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      rw [hcard, hn, mul_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : s i = true <;> simp [I, hi] <;> ring
    linarith

/-! ## Section 3: Spin-Moment Change of Basis and Möbius Inversion -/

/-- Spin change-of-basis coefficient `T_{A, I} = (-1)^{|A| - |I|} 2^{|I|}` for `I ⊆ A`. -/
def spinCoeff {n : ℕ} (A I : Finset (Fin n)) : ℝ :=
  if I ⊆ A then (-1 : ℝ) ^ (A.card - I.card) * (2 : ℝ) ^ I.card else 0

/-- Spin moment `ỹ_A = ∑_{I ⊆ A} (-1)^{|A| - |I|} 2^{|I|} y_I`. -/
def spinMoment {n : ℕ} (y : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ I ∈ A.powerset, spinCoeff A I * y I

/-- Indicator moment vector of a binary vertex `U ⊆ Fin n`: `indMoment U S = 1` iff `S ⊆ U`. -/
def indMoment {n : ℕ} (U S : Finset (Fin n)) : ℝ :=
  if S ⊆ U then 1 else 0

/-- Walsh character of `A` evaluated at the binary vertex `U`: `∏_{i ∈ A} (1 if i ∈ U else -1)`. -/
def subsetWalsh {n : ℕ} (A U : Finset (Fin n)) : ℝ :=
  ∏ i ∈ A, if i ∈ U then (1 : ℝ) else -1

/-- Möbius inverse of an arbitrary moment function `y : Finset (Fin n) → ℝ`. -/
def mobiusCoeff {n : ℕ} (y : Finset (Fin n) → ℝ) (U : Finset (Fin n)) : ℝ :=
  ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => U ⊆ T),
    (-1 : ℝ) ^ (T.card - U.card) * y T

lemma sum_subset_alt_sign {n : ℕ} (S T : Finset (Fin n)) (hST : S ⊆ T) :
    ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => S ⊆ U ∧ U ⊆ T),
      (-1 : ℝ) ^ (T.card - U.card) = if T = S then 1 else 0 := by
  have hbij :
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => S ⊆ U ∧ U ⊆ T),
        (-1 : ℝ) ^ (T.card - U.card) =
      ∑ D ∈ (T \ S).powerset, (-1 : ℝ) ^ D.card := by
    refine Finset.sum_nbij (fun U => T \ U) ?_ ?_ ?_ ?_
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hx.1, fun hxS => hx.2 (hU.1 hxS)⟩
    · intro U₁ hU₁ U₂ hU₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU₁ hU₂
      dsimp only at hEq
      ext x
      constructor
      · intro hx
        by_contra hx2
        have hxT : x ∈ T := hU₁.2 hx
        have hmem : x ∈ T \ U₂ := Finset.mem_sdiff.mpr ⟨hxT, hx2⟩
        rw [← hEq] at hmem
        exact (Finset.mem_sdiff.mp hmem).2 hx
      · intro hx
        by_contra hx1
        have hxT : x ∈ T := hU₂.2 hx
        have hmem : x ∈ T \ U₁ := Finset.mem_sdiff.mpr ⟨hxT, hx1⟩
        rw [hEq] at hmem
        exact (Finset.mem_sdiff.mp hmem).2 hx
    · intro D hD
      rw [Finset.mem_coe, Finset.mem_powerset] at hD
      refine ⟨T \ D, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, Finset.sdiff_subset⟩
        intro x hxS
        rw [Finset.mem_sdiff]
        exact ⟨hST hxS, fun hxD => (Finset.mem_sdiff.mp (hD hxD)).2 hxS⟩
      · ext x
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hxT, hnot⟩
          by_contra hxD
          exact hnot ⟨hxT, hxD⟩
        · intro hxD
          exact ⟨(Finset.mem_sdiff.mp (hD hxD)).1, fun h => h.2 hxD⟩
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
      rw [Finset.card_sdiff_of_subset hU.2]
  rw [hbij]
  have hpow : ∑ D ∈ (T \ S).powerset, (-1 : ℝ) ^ D.card = ((-1 : ℝ) + (1 : ℝ)) ^ (T \ S).card := by
    have h1 := Finset.prod_add (fun _ : Fin n => (-1 : ℝ)) (fun _ : Fin n => (1 : ℝ)) (T \ S)
    simp only [Finset.prod_const_one, mul_one, Finset.prod_const] at h1
    exact h1.symm
  rw [hpow]
  by_cases hTS : T = S
  · subst hTS; simp
  · have hne : (T \ S).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hTS (Finset.Subset.antisymm h hST))
    have hcard_ne : (T \ S).card ≠ 0 := Finset.card_ne_zero.mpr hne
    rw [if_neg hTS, show (-1 : ℝ) + 1 = 0 by ring, zero_pow hcard_ne]

/-- Every moment function `y : Finset (Fin n) → ℝ` expands as a linear combination of indicator
moments `indMoment U`. -/
lemma moment_eq_sum_mobius_indMoment {n : ℕ} (y : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    y S = ∑ U : Finset (Fin n), mobiusCoeff y U * indMoment U S := by
  simp only [mobiusCoeff, indMoment]
  calc y S
      = ∑ T : Finset (Fin n), y T * (if T = S then 1 else 0) := by
          rw [Finset.sum_eq_single S]
          · simp
          · intro T _ hTS; simp [hTS]
          · intro h; exact absurd (Finset.mem_univ S) h
    _ = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => S ⊆ T),
          y T * (if T = S then 1 else 0) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro T _ hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          have hne : T ≠ S := fun h => hnot (h ▸ Finset.Subset.refl S)
          simp [hne]
    _ = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => S ⊆ T),
          y T * ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => S ⊆ U ∧ U ⊆ T),
            (-1 : ℝ) ^ (T.card - U.card) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          rw [sum_subset_alt_sign S T hT]
    _ = ∑ T : Finset (Fin n), ∑ U : Finset (Fin n),
          if S ⊆ U ∧ U ⊆ T then (-1 : ℝ) ^ (T.card - U.card) * y T else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases hST : S ⊆ T
          · rw [if_pos hST, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun U _ => ?_
            split_ifs <;> ring
          · rw [if_neg hST]
            symm
            refine Finset.sum_eq_zero fun U _ => ?_
            rw [if_neg]
            intro h
            exact hST (h.1.trans h.2)
    _ = ∑ U : Finset (Fin n), ∑ T : Finset (Fin n),
          if S ⊆ U ∧ U ⊆ T then (-1 : ℝ) ^ (T.card - U.card) * y T else 0 :=
          Finset.sum_comm
    _ = ∑ U : Finset (Fin n),
          (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => U ⊆ T),
            (-1 : ℝ) ^ (T.card - U.card) * y T) * (if S ⊆ U then 1 else 0) := by
          refine Finset.sum_congr rfl fun U _ => ?_
          by_cases hSU : S ⊆ U
          · rw [if_pos hSU, mul_one, Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ => by simp [hSU]
          · rw [if_neg hSU, mul_zero]
            refine Finset.sum_eq_zero fun T _ => by simp [hSU]

lemma indMoment_union {n : ℕ} (U I J : Finset (Fin n)) :
    indMoment U (I ∪ J) = indMoment U I * indMoment U J := by
  simp only [indMoment, Finset.union_subset_iff]
  by_cases hI : I ⊆ U <;> by_cases hJ : J ⊆ U <;> simp [hI, hJ]

lemma spinMoment_indMoment {n : ℕ} (U A : Finset (Fin n)) :
    spinMoment (indMoment U) A = subsetWalsh A U := by
  simp only [spinMoment, spinCoeff, indMoment, subsetWalsh]
  have h1 := Finset.prod_add (fun i : Fin n => if i ∈ U then (2 : ℝ) else 0)
    (fun _ : Fin n => (-1 : ℝ)) A
  have hL : (∏ i ∈ A, ((if i ∈ U then (2 : ℝ) else 0) + (-1 : ℝ))) =
      ∏ i ∈ A, if i ∈ U then (1 : ℝ) else -1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ U <;> simp [hi] <;> norm_num
  rw [← hL, h1]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hIA : I ⊆ A := Finset.mem_powerset.mp hI
  rw [if_pos hIA]
  have hcard : (A \ I).card = A.card - I.card := Finset.card_sdiff_of_subset hIA
  have hprod_neg : (∏ _x ∈ A \ I, (-1 : ℝ)) = (-1 : ℝ) ^ (A.card - I.card) := by
    rw [Finset.prod_const, hcard]
  have hprod_two : (∏ x ∈ I, if x ∈ U then (2 : ℝ) else 0) =
      (2 : ℝ) ^ I.card * (if I ⊆ U then 1 else 0) := by
    by_cases hIU : I ⊆ U
    · rw [if_pos hIU, mul_one]
      calc (∏ x ∈ I, if x ∈ U then (2 : ℝ) else 0)
          = ∏ _x ∈ I, (2 : ℝ) := Finset.prod_congr rfl fun x hx => if_pos (hIU hx)
        _ = (2 : ℝ) ^ I.card := Finset.prod_const _
    · rw [if_neg hIU, mul_zero]
      have hex : ∃ x ∈ I, x ∉ U := by
        by_contra hall; push_neg at hall; exact hIU hall
      rcases hex with ⟨x, hxI, hxU⟩
      exact Finset.prod_eq_zero hxI (if_neg hxU)
  rw [hprod_neg, hprod_two]
  ring

lemma subsetWalsh_mul {n : ℕ} (A B U : Finset (Fin n)) :
    subsetWalsh A U * subsetWalsh B U = subsetWalsh (symmDiff A B) U := by
  simp only [subsetWalsh]
  have h1 : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have h2 : B = (B \ A) ∪ (A ∩ B) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
  have hd1 : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have hd2 : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A
  have hd3 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hsym : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
  have hpA : (∏ i ∈ A, if i ∈ U then (1 : ℝ) else -1) =
      (∏ i ∈ A \ B, if i ∈ U then (1 : ℝ) else -1) *
      (∏ i ∈ A ∩ B, if i ∈ U then (1 : ℝ) else -1) := by
    conv_lhs => rw [h1]
    exact Finset.prod_union hd1
  have hpB : (∏ i ∈ B, if i ∈ U then (1 : ℝ) else -1) =
      (∏ i ∈ B \ A, if i ∈ U then (1 : ℝ) else -1) *
      (∏ i ∈ A ∩ B, if i ∈ U then (1 : ℝ) else -1) := by
    conv_lhs => rw [h2]
    exact Finset.prod_union hd2
  have hsq : (∏ i ∈ A ∩ B, if i ∈ U then (1 : ℝ) else -1) *
      (∏ i ∈ A ∩ B, if i ∈ U then (1 : ℝ) else -1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ U <;> simp [hi]
  rw [hpA, hpB, hsym, Finset.prod_union hd3]
  calc ((∏ i ∈ A \ B, if i ∈ U then (1 : ℝ) else -1) *
          (∏ i ∈ A ∩ B, if i ∈ U then (1 : ℝ) else -1)) *
        ((∏ i ∈ B \ A, if i ∈ U then (1 : ℝ) else -1) *
          (∏ i ∈ A ∩ B, if i ∈ U then (1 : ℝ) else -1))
      = ((∏ i ∈ A \ B, if i ∈ U then (1 : ℝ) else -1) *
          (∏ i ∈ B \ A, if i ∈ U then (1 : ℝ) else -1)) *
        ((∏ i ∈ A ∩ B, if i ∈ U then (1 : ℝ) else -1) *
          (∏ i ∈ A ∩ B, if i ∈ U then (1 : ℝ) else -1)) := by ring
    _ = (∏ i ∈ A \ B, if i ∈ U then (1 : ℝ) else -1) *
          (∏ i ∈ B \ A, if i ∈ U then (1 : ℝ) else -1) := by rw [hsq, mul_one]

/-- Spin-moment product identity for ANY arbitrary function `y : Finset (Fin n) → ℝ`. -/
lemma spinCoeff_mul_moment {n : ℕ} (y : Finset (Fin n) → ℝ) (A B : Finset (Fin n)) :
    ∑ I ∈ A.powerset, ∑ J ∈ B.powerset, spinCoeff A I * spinCoeff B J * y (I ∪ J) =
      spinMoment y (symmDiff A B) := by
  have hLHS :
      ∑ I ∈ A.powerset, ∑ J ∈ B.powerset, spinCoeff A I * spinCoeff B J * y (I ∪ J) =
      ∑ U : Finset (Fin n), mobiusCoeff y U *
        (∑ I ∈ A.powerset, ∑ J ∈ B.powerset, spinCoeff A I * spinCoeff B J * indMoment U (I ∪ J)) := by
    simp_rw [moment_eq_sum_mobius_indMoment y, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext J
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
  have hRHS :
      spinMoment y (symmDiff A B) =
      ∑ U : Finset (Fin n), mobiusCoeff y U * spinMoment (indMoment U) (symmDiff A B) := by
    simp only [spinMoment]
    simp_rw [moment_eq_sum_mobius_indMoment y, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun U _ => ?_
  congr 1
  simp_rw [indMoment_union]
  have hfact :
      (∑ I ∈ A.powerset, ∑ J ∈ B.powerset, spinCoeff A I * spinCoeff B J * (indMoment U I * indMoment U J)) =
      (∑ I ∈ A.powerset, spinCoeff A I * indMoment U I) *
        (∑ J ∈ B.powerset, spinCoeff B J * indMoment U J) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring
  rw [hfact]
  change spinMoment (indMoment U) A * spinMoment (indMoment U) B =
    spinMoment (indMoment U) (symmDiff A B)
  rw [spinMoment_indMoment, spinMoment_indMoment, spinMoment_indMoment, subsetWalsh_mul]

/-- Spin-moment multiplication by `χ_k = 2 x_k - 1` for ANY arbitrary `y : Finset (Fin n) → ℝ`. -/
lemma spinCoeff_mul_moment_spin {n : ℕ} (y : Finset (Fin n) → ℝ) (A B : Finset (Fin n))
    (k : Fin n) :
    ∑ I ∈ A.powerset, ∑ J ∈ B.powerset,
      spinCoeff A I * spinCoeff B J * (2 * y (I ∪ J ∪ {k}) - y (I ∪ J)) =
      spinMoment y (symmDiff (symmDiff A B) {k}) := by
  have hLHS :
      ∑ I ∈ A.powerset, ∑ J ∈ B.powerset,
        spinCoeff A I * spinCoeff B J * (2 * y (I ∪ J ∪ {k}) - y (I ∪ J)) =
      ∑ U : Finset (Fin n), mobiusCoeff y U *
        (∑ I ∈ A.powerset, ∑ J ∈ B.powerset,
          spinCoeff A I * spinCoeff B J * (2 * indMoment U (I ∪ J ∪ {k}) - indMoment U (I ∪ J))) := by
    have hpt : ∀ S : Finset (Fin n),
        2 * y (S ∪ {k}) - y S =
        ∑ U : Finset (Fin n), mobiusCoeff y U * (2 * indMoment U (S ∪ {k}) - indMoment U S) := by
      intro S
      rw [moment_eq_sum_mobius_indMoment y (S ∪ {k}), moment_eq_sum_mobius_indMoment y S,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun U _ => by ring
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext J
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
  have hRHS :
      spinMoment y (symmDiff (symmDiff A B) {k}) =
      ∑ U : Finset (Fin n), mobiusCoeff y U *
        spinMoment (indMoment U) (symmDiff (symmDiff A B) {k}) := by
    simp only [spinMoment]
    simp_rw [moment_eq_sum_mobius_indMoment y, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun U _ => ?_
  congr 1
  have hchi : ∀ I J : Finset (Fin n),
      2 * indMoment U (I ∪ J ∪ {k}) - indMoment U (I ∪ J) =
      (if k ∈ U then (1 : ℝ) else -1) * (indMoment U I * indMoment U J) := fun I J => by
    rw [indMoment_union, indMoment_union]
    have hk_ind : indMoment U {k} = if k ∈ U then 1 else 0 := by
      simp [indMoment]
    rw [hk_ind]
    by_cases hk : k ∈ U <;> simp only [hk, ↓reduceIte] <;> ring
  simp_rw [hchi]
  have hfact :
      (∑ I ∈ A.powerset, ∑ J ∈ B.powerset,
        spinCoeff A I * spinCoeff B J * ((if k ∈ U then (1 : ℝ) else -1) * (indMoment U I * indMoment U J))) =
      (if k ∈ U then (1 : ℝ) else -1) *
        ((∑ I ∈ A.powerset, spinCoeff A I * indMoment U I) *
          (∑ J ∈ B.powerset, spinCoeff B J * indMoment U J)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring
  rw [hfact]
  change (if k ∈ U then (1 : ℝ) else -1) *
      (spinMoment (indMoment U) A * spinMoment (indMoment U) B) =
    spinMoment (indMoment U) (symmDiff (symmDiff A B) {k})
  rw [spinMoment_indMoment, spinMoment_indMoment, spinMoment_indMoment]
  have hk_w : (if k ∈ U then (1 : ℝ) else -1) = subsetWalsh ({k} : Finset (Fin n)) U := by
    simp [subsetWalsh]
  rw [hk_w, subsetWalsh_mul, mul_comm, subsetWalsh_mul]

/-- Spin-basis quadratic form of `localizingMatrix r (spinHalfspace a c) y`. -/
lemma localizingMatrix_spinHalfspace_spinBasis {n r : ℕ}
    (a : Fin n → ℝ) (c : ℝ) (y : Finset (Fin n) → ℝ) (v : SubsetsLe n r → ℝ) :
    let u : SubsetsLe n r → ℝ := fun I =>
      ∑ A : SubsetsLe n r, spinCoeff A.val I.val * v A
    (∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
      u I * localizingMatrix r (spinHalfspace a c) y I J * u J) =
    c * (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
      v A * v B * spinMoment y (symmDiff A.val B.val)) -
    ∑ k : Fin n, a k * (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
      v A * v B * spinMoment y (symmDiff (symmDiff A.val B.val) {k})) := by
  intro u
  have hloc : ∀ I J : SubsetsLe n r,
      localizingMatrix r (spinHalfspace a c) y I J =
      c * y (I.val ∪ J.val) -
        ∑ k : Fin n, a k * (2 * y (I.val ∪ J.val ∪ {k}) - y (I.val ∪ J.val)) := by
    intro I J
    simp only [localizingMatrix, spinHalfspace]
    have h1 : (∑ k : Fin n, a k * (2 * y (I.val ∪ J.val ∪ {k}) - y (I.val ∪ J.val))) =
        (∑ k : Fin n, 2 * a k * y (I.val ∪ J.val ∪ {k})) -
        (∑ k : Fin n, a k) * y (I.val ∪ J.val) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  simp_rw [hloc]
  -- Expand u I and u J, swapping sums to put A, B outside
  have hexp : ∀ F : Finset (Fin n) → Finset (Fin n) → ℝ,
      (∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r, u I * F I.val J.val * u J) =
      ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, v A * v B *
        (∑ I ∈ A.val.powerset, ∑ J ∈ B.val.powerset,
          spinCoeff A.val I * spinCoeff B.val J * F I J) := by
    intro F
    have h1 :
        (∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r, u I * F I.val J.val * u J) =
        ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, v A * v B *
          (∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
            spinCoeff A.val I.val * spinCoeff B.val J.val * F I.val J.val) := by
      simp only [u]
      calc ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
            (∑ A : SubsetsLe n r, spinCoeff A.val I.val * v A) * F I.val J.val *
              (∑ B : SubsetsLe n r, spinCoeff B.val J.val * v B)
          = ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r, ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
              v A * v B * (spinCoeff A.val I.val * spinCoeff B.val J.val * F I.val J.val) := by
              refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun B _ => by ring
        _ = ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
              v A * v B * (spinCoeff A.val I.val * spinCoeff B.val J.val * F I.val J.val) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext J; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext I; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
        _ = ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, v A * v B *
              (∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
                spinCoeff A.val I.val * spinCoeff B.val J.val * F I.val J.val) := by
              refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun I _ => ?_
              rw [Finset.mul_sum]
    rw [h1]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    congr 1
    -- Restrict sum over SubsetsLe n r to A.val.powerset and B.val.powerset
    have hsub : ∀ (C : SubsetsLe n r) (G : Finset (Fin n) → ℝ),
        (∑ I : SubsetsLe n r, spinCoeff C.val I.val * G I.val) =
        ∑ I ∈ C.val.powerset, spinCoeff C.val I * G I := by
      intro C G
      have hfilt : (∑ I : SubsetsLe n r, spinCoeff C.val I.val * G I.val) =
          ∑ I ∈ Finset.univ.filter (fun I : SubsetsLe n r => I.val ⊆ C.val),
            spinCoeff C.val I.val * G I.val := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro I _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        simp [spinCoeff, hnot]
      rw [hfilt]
      refine Finset.sum_nbij (fun I => I.val) ?_ ?_ ?_ ?_
      · intro I hI
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
        exact Finset.mem_powerset.mpr hI
      · intro I₁ _ I₂ _ hEq; exact Subtype.ext hEq
      · intro I hI
        have hIC : I ⊆ C.val := Finset.mem_powerset.mp (Finset.mem_coe.mp hI)
        have hcard : I.card ≤ r := le_trans (Finset.card_le_card hIC) C.property
        refine ⟨⟨I, hcard⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hIC
      · intro _ _; rfl
    calc ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
          spinCoeff A.val I.val * spinCoeff B.val J.val * F I.val J.val
        = ∑ I : SubsetsLe n r, spinCoeff A.val I.val *
            (∑ J : SubsetsLe n r, spinCoeff B.val J.val * F I.val J.val) := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ => by ring
      _ = ∑ I ∈ A.val.powerset, spinCoeff A.val I *
            (∑ J ∈ B.val.powerset, spinCoeff B.val J * F I J) := by
            rw [hsub A (fun I => ∑ J : SubsetsLe n r, spinCoeff B.val J.val * F I J)]
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [hsub B (fun J => F I J)]
      _ = ∑ I ∈ A.val.powerset, ∑ J ∈ B.val.powerset,
            spinCoeff A.val I * spinCoeff B.val J * F I J := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ => by ring
  -- Now split the localizingMatrix sum into the `c` term and the `a k` sum
  have hsplit :
      (∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
        u I * (c * y (I.val ∪ J.val) -
          ∑ k : Fin n, a k * (2 * y (I.val ∪ J.val ∪ {k}) - y (I.val ∪ J.val))) * u J) =
      c * (∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r, u I * y (I.val ∪ J.val) * u J) -
      ∑ k : Fin n, a k * (∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
        u I * (2 * y (I.val ∪ J.val ∪ {k}) - y (I.val ∪ J.val)) * u J) := by
    have hpt : ∀ I J : SubsetsLe n r,
        u I * (c * y (I.val ∪ J.val) -
          ∑ k : Fin n, a k * (2 * y (I.val ∪ J.val ∪ {k}) - y (I.val ∪ J.val))) * u J =
        c * (u I * y (I.val ∪ J.val) * u J) -
          ∑ k : Fin n, a k * (u I * (2 * y (I.val ∪ J.val ∪ {k}) - y (I.val ∪ J.val)) * u J) := by
      intro I J
      generalize u I = xI
      generalize u J = xJ
      rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext J; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.mul_sum]
  rw [hsplit]
  rw [hexp (fun I J => y (I ∪ J))]
  simp_rw [spinCoeff_mul_moment]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [hexp (fun I J => 2 * y (I ∪ J ∪ {k}) - y (I ∪ J))]
  simp_rw [spinCoeff_mul_moment_spin]

/-! ## Section 4: Universal `W₀(c)` Lasserre Lower Bound via Abel Summation -/

/-- Uniform Rademacher moment vector `y_S = 2^{-|S|}`. -/
def unifMoment {n : ℕ} (S : Finset (Fin n)) : ℝ :=
  ((2 : ℝ)⁻¹) ^ S.card

/-- Uniform Rademacher moment equals average of `indMoment U S` over all `U ⊆ Fin n`. -/
lemma unifMoment_eq_avg_indMoment {n : ℕ} (S : Finset (Fin n)) :
    unifMoment S = ((2 : ℝ)⁻¹) ^ n * ∑ U : Finset (Fin n), indMoment U S := by
  have hcount : (∑ U : Finset (Fin n), indMoment U S) = (2 : ℝ) ^ (n - S.card) := by
    have hfilt : (∑ U : Finset (Fin n), indMoment U S) =
        ((Finset.univ.filter (fun U : Finset (Fin n) => S ⊆ U)).card : ℝ) := by
      simp [indMoment, Finset.sum_boole]
    rw [hfilt]
    have hbij : (Finset.univ.filter (fun U : Finset (Fin n) => S ⊆ U)).card =
        (Finset.univ \ S).powerset.card := by
      refine Finset.card_bij (fun U _ => U \ S) ?_ ?_ ?_
      · intro U hU
        rw [Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨Finset.mem_univ _, hx.2⟩
      · intro U₁ hU₁ U₂ hU₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU₁ hU₂
        ext x
        by_cases hxS : x ∈ S
        · exact ⟨fun _ => hU₂ hxS, fun _ => hU₁ hxS⟩
        · have h1 : x ∈ U₁ \ S ↔ x ∈ U₂ \ S := by rw [hEq]
          simp [hxS] at h1
          exact h1
      · intro D hD
        rw [Finset.mem_powerset] at hD
        refine ⟨D ∪ S, ?_, ?_⟩
        · simp [Finset.subset_union_right]
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxD | hxS, hnot⟩
            · exact hxD
            · exact absurd hxS hnot
          · intro hxD
            exact ⟨Or.inl hxD, (Finset.mem_sdiff.mp (hD hxD)).2⟩
    rw [hbij, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin]
    norm_cast
  rw [hcount, unifMoment]
  have hle : S.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  rw [inv_pow, inv_pow]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2s : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  field_simp [h2, h2s]
  rw [← pow_add, Nat.add_sub_cancel' hle]

/-- Orthogonality of `subsetWalsh`: `∑ U, subsetWalsh A U = if A = ∅ then 2^n else 0`. -/
lemma sum_subsetWalsh {n : ℕ} (A : Finset (Fin n)) :
    ∑ U : Finset (Fin n), subsetWalsh A U = if A = ∅ then (2 : ℝ) ^ n else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp [subsetWalsh, Fintype.card_fin]
  · rw [if_neg hA]
    have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    rcases hne with ⟨i₀, hi₀⟩
    let toggle : Finset (Fin n) ≃ Finset (Fin n) :=
      { toFun := fun U => symmDiff U {i₀}
        invFun := fun U => symmDiff U {i₀}
        left_inv := fun U => by simp [symmDiff_symmDiff_cancel_right]
        right_inv := fun U => by simp [symmDiff_symmDiff_cancel_right] }
    have hshift : ∑ U : Finset (Fin n), subsetWalsh A U =
        ∑ U : Finset (Fin n), subsetWalsh A (toggle U) :=
      Fintype.sum_equiv toggle.symm _ _ (fun U => by simp)
    have hneg : ∀ U : Finset (Fin n), subsetWalsh A (toggle U) = -subsetWalsh A U := by
      intro U
      simp only [subsetWalsh]
      rw [← Finset.mul_prod_erase A _ hi₀, ← Finset.mul_prod_erase A _ hi₀]
      have hrest : (∏ i ∈ A.erase i₀, if i ∈ toggle U then (1 : ℝ) else -1) =
          ∏ i ∈ A.erase i₀, if i ∈ U then (1 : ℝ) else -1 := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne_i : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hmem : i ∈ toggle U ↔ i ∈ U := by
          simp [toggle, Finset.mem_symmDiff, hne_i]
        simp [hmem]
      rw [hrest]
      have hmem0 : i₀ ∈ toggle U ↔ i₀ ∉ U := by
        simp [toggle, Finset.mem_symmDiff]
      by_cases hU : i₀ ∈ U <;> simp [hmem0, hU]
    simp_rw [hneg, Finset.sum_neg_distrib] at hshift
    linarith

/-- Every degree-`≤ r` polynomial in `x` expands in the `subsetWalsh` basis of degree `≤ r`. -/
lemma bitPoly_eq_walsh_expansion {n r : ℕ} (u : SubsetsLe n r → ℝ) :
    ∃ v : SubsetsLe n r → ℝ, ∀ U : Finset (Fin n),
      (∑ I : SubsetsLe n r, u I * indMoment U I.val) =
      ∑ A : SubsetsLe n r, v A * subsetWalsh A.val U := by
  -- For each I, indMoment U I = 2^{-|I|} ∑_{A ⊆ I} subsetWalsh A U
  have hind : ∀ (I U : Finset (Fin n)),
      indMoment U I = ((2 : ℝ)⁻¹) ^ I.card * ∑ A ∈ I.powerset, subsetWalsh A U := by
    intro I U
    have hprod : (∏ i ∈ I, ((if i ∈ U then (1 : ℝ) else -1) + (1 : ℝ))) =
        ∑ A ∈ I.powerset, subsetWalsh A U := by
      have h1 := Finset.prod_add (fun i : Fin n => if i ∈ U then (1 : ℝ) else -1)
        (fun _ : Fin n => (1 : ℝ)) I
      rw [h1]
      refine Finset.sum_congr rfl fun A _ => ?_
      simp [subsetWalsh]
    rw [← hprod]
    have hval : (∏ i ∈ I, ((if i ∈ U then (1 : ℝ) else -1) + (1 : ℝ))) =
        (2 : ℝ) ^ I.card * indMoment U I := by
      by_cases hIU : I ⊆ U
      · simp only [indMoment, if_pos hIU, mul_one]
        calc (∏ i ∈ I, ((if i ∈ U then (1 : ℝ) else -1) + (1 : ℝ)))
            = ∏ _i ∈ I, (2 : ℝ) := Finset.prod_congr rfl fun i hi => by
                simp [hIU hi]; norm_num
          _ = (2 : ℝ) ^ I.card := Finset.prod_const _
      · simp only [indMoment, if_neg hIU, mul_zero]
        have hex : ∃ i ∈ I, i ∉ U := by
          by_contra hall; push_neg at hall; exact hIU hall
        rcases hex with ⟨i, hiI, hiU⟩
        exact Finset.prod_eq_zero hiI (by simp [hiU])
    rw [hval, inv_pow]
    have h2 : (2 : ℝ) ^ I.card ≠ 0 := by positivity
    field_simp [h2]
  refine ⟨fun A => ∑ I : SubsetsLe n r, if A.val ⊆ I.val then u I * ((2 : ℝ)⁻¹) ^ I.val.card else 0, ?_⟩
  intro U
  simp_rw [hind]
  calc ∑ I : SubsetsLe n r, u I * (((2 : ℝ)⁻¹) ^ I.val.card * ∑ A ∈ I.val.powerset, subsetWalsh A U)
      = ∑ I : SubsetsLe n r, ∑ A : SubsetsLe n r,
          (if A.val ⊆ I.val then u I * ((2 : ℝ)⁻¹) ^ I.val.card else 0) * subsetWalsh A.val U := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          symm
          have hfilt :
              (∑ A : SubsetsLe n r,
                (if A.val ⊆ I.val then u I * ((2 : ℝ)⁻¹) ^ I.val.card else 0) * subsetWalsh A.val U) =
              ∑ A ∈ Finset.univ.filter (fun A : SubsetsLe n r => A.val ⊆ I.val),
                u I * ((2 : ℝ)⁻¹) ^ I.val.card * subsetWalsh A.val U := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
          rw [hfilt]
          refine Finset.sum_nbij (fun A => A.val) ?_ ?_ ?_ ?_
          · intro A hA
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
            exact Finset.mem_powerset.mpr hA
          · intro A₁ _ A₂ _ hEq; exact Subtype.ext hEq
          · intro A hA
            have hAI : A ⊆ I.val := Finset.mem_powerset.mp (Finset.mem_coe.mp hA)
            have hcard : A.card ≤ r := le_trans (Finset.card_le_card hAI) I.property
            refine ⟨⟨A, hcard⟩, ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hAI
          · intro _ _; rfl
    _ = ∑ A : SubsetsLe n r, ∑ I : SubsetsLe n r,
          (if A.val ⊆ I.val then u I * ((2 : ℝ)⁻¹) ^ I.val.card else 0) * subsetWalsh A.val U :=
          Finset.sum_comm
    _ = ∑ A : SubsetsLe n r,
          (∑ I : SubsetsLe n r, if A.val ⊆ I.val then u I * ((2 : ℝ)⁻¹) ^ I.val.card else 0) *
            subsetWalsh A.val U := by
          refine Finset.sum_congr rfl fun A _ => by rw [Finset.sum_mul]

/-- Parseval and weighted-adjacency identities for `subsetWalsh` expansions. -/
lemma subsetWalsh_parseval_and_adj {n r : ℕ} (a : Fin n → ℝ) (v : SubsetsLe n r → ℝ) :
    let f : Finset (Fin n) → ℝ := fun U => ∑ A : SubsetsLe n r, v A * subsetWalsh A.val U
    (∑ U : Finset (Fin n), f U ^ 2 = (2 : ℝ) ^ n * ∑ A : SubsetsLe n r, v A ^ 2) ∧
    (∑ U : Finset (Fin n), (∑ i : Fin n, a i * (if i ∈ U then (1 : ℝ) else -1)) * f U ^ 2 =
      (2 : ℝ) ^ n * ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
        v A * weightedCubeAdj n r a A B * v B) := by
  intro f
  constructor
  · have hexp : ∀ U : Finset (Fin n),
        f U ^ 2 = ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
          v A * v B * subsetWalsh (symmDiff A.val B.val) U := fun U => by
      simp only [f, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [← subsetWalsh_mul]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
    calc ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, ∑ U : Finset (Fin n),
          v A * v B * subsetWalsh (symmDiff A.val B.val) U
        = ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
            v A * v B * (if symmDiff A.val B.val = ∅ then (2 : ℝ) ^ n else 0) := by
            refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
            rw [← Finset.mul_sum, sum_subsetWalsh]
      _ = ∑ A : SubsetsLe n r, (2 : ℝ) ^ n * v A ^ 2 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.sum_eq_single A]
            · simp [symmDiff_self, sq]; ring
            · intro B _ hBA
              have hne : symmDiff A.val B.val ≠ ∅ := by
                intro h
                exact hBA (Subtype.ext (symmDiff_eq_bot.mp h).symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ A) h
      _ = (2 : ℝ) ^ n * ∑ A : SubsetsLe n r, v A ^ 2 := by rw [Finset.mul_sum]
  · have hexp : ∀ U : Finset (Fin n),
        (∑ i : Fin n, a i * (if i ∈ U then (1 : ℝ) else -1)) * f U ^ 2 =
        ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, ∑ i : Fin n,
          v A * v B * a i * subsetWalsh (symmDiff (symmDiff A.val B.val) {i}) U := fun U => by
      have hf2 : f U ^ 2 = ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
          v A * v B * subsetWalsh (symmDiff A.val B.val) U := by
        simp only [f, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [← subsetWalsh_mul]; ring
      rw [hf2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_w : (if i ∈ U then (1 : ℝ) else -1) = subsetWalsh ({i} : Finset (Fin n)) U := by
        simp [subsetWalsh]
      rw [hi_w]
      calc (a i * subsetWalsh {i} U) * (v A * v B * subsetWalsh (symmDiff A.val B.val) U)
          = v A * v B * a i * (subsetWalsh (symmDiff A.val B.val) U * subsetWalsh {i} U) := by ring
        _ = v A * v B * a i * subsetWalsh (symmDiff (symmDiff A.val B.val) {i}) U := by
            rw [subsetWalsh_mul]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext A; arg 2; ext B; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [weightedCubeAdj]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, sum_subsetWalsh]
    have hiff : symmDiff (symmDiff A.val B.val) {i} = ∅ ↔ symmDiff A.val B.val = {i} :=
      symmDiff_eq_bot
    by_cases h : symmDiff A.val B.val = {i}
    · rw [if_pos (hiff.mpr h), if_pos h]; ring
    · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]; ring

/-- Single-coordinate weighted adjacency has quadratic form bounded by `‖v‖₂²`. -/
lemma weightedCubeAdj_single_quad_le {n r : ℕ} (j : Fin n) (s : ℝ) (hs : |s| ≤ 1)
    (v : SubsetsLe n r → ℝ) :
    (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
      v A * weightedCubeAdj n r (fun i => if i = j then s else 0) A B * v B) ≤
    ∑ A : SubsetsLe n r, v A ^ 2 := by
  -- For each A, at most one B satisfies symmDiff A.val B.val = {j}, namely symmDiff A.val {j}
  have hrow : ∀ A : SubsetsLe n r,
      (∑ B : SubsetsLe n r,
        v A * weightedCubeAdj n r (fun i => if i = j then s else 0) A B * v B) =
      if h : (symmDiff A.val {j}).card ≤ r then
        s * v A * v ⟨symmDiff A.val {j}, h⟩
      else 0 := by
    intro A
    have hentry : ∀ B : SubsetsLe n r,
        weightedCubeAdj n r (fun i => if i = j then s else 0) A B =
        if symmDiff A.val B.val = {j} then s else 0 := by
      intro B
      simp only [weightedCubeAdj]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hentry]
    split_ifs with h
    · let B₀ : SubsetsLe n r := ⟨symmDiff A.val {j}, h⟩
      rw [Finset.sum_eq_single B₀]
      · have hsym : symmDiff A.val B₀.val = {j} := by
          simp [B₀, symmDiff_symmDiff_cancel_left]
        rw [if_pos hsym]; ring
      · intro B _ hB
        have hne : symmDiff A.val B.val ≠ {j} := by
          intro heq
          apply hB
          apply Subtype.ext
          have h1 : B.val = symmDiff A.val {j} := by
            rw [← heq, symmDiff_symmDiff_cancel_left]
          exact h1
        rw [if_neg hne]; ring
      · intro hnot; exact absurd (Finset.mem_univ B₀) hnot
    · refine Finset.sum_eq_zero fun B _ => ?_
      have hne : symmDiff A.val B.val ≠ {j} := by
        intro heq
        have h1 : B.val = symmDiff A.val {j} := by
          rw [← heq, symmDiff_symmDiff_cancel_left]
        exact h (h1 ▸ B.property)
      rw [if_neg hne]; ring
  simp_rw [hrow]
  -- Apply AM-GM: s * v A * v B ≤ (v A^2 + v B^2) / 2
  have hamgm : ∀ A : SubsetsLe n r,
      (if h : (symmDiff A.val {j}).card ≤ r then s * v A * v ⟨symmDiff A.val {j}, h⟩ else 0) ≤
      if h : (symmDiff A.val {j}).card ≤ r then
        (v A ^ 2 + v ⟨symmDiff A.val {j}, h⟩ ^ 2) / 2
      else 0 := by
    intro A
    split_ifs with h
    · have h1 : s * v A * v ⟨symmDiff A.val {j}, h⟩ ≤ |s * v A * v ⟨symmDiff A.val {j}, h⟩| :=
        le_abs_self _
      have h2 : |s * v A * v ⟨symmDiff A.val {j}, h⟩| ≤ |v A| * |v ⟨symmDiff A.val {j}, h⟩| := by
        rw [abs_mul, abs_mul]
        calc |s| * |v A| * |v ⟨symmDiff A.val {j}, h⟩|
            ≤ 1 * |v A| * |v ⟨symmDiff A.val {j}, h⟩| := by gcongr
          _ = |v A| * |v ⟨symmDiff A.val {j}, h⟩| := by ring
      have h3 : |v A| * |v ⟨symmDiff A.val {j}, h⟩| ≤ (v A ^ 2 + v ⟨symmDiff A.val {j}, h⟩ ^ 2) / 2 := by
        have hsq : 0 ≤ (|v A| - |v ⟨symmDiff A.val {j}, h⟩|) ^ 2 := sq_nonneg _
        have habs1 : |v A| ^ 2 = v A ^ 2 := sq_abs _
        have habs2 : |v ⟨symmDiff A.val {j}, h⟩| ^ 2 = v ⟨symmDiff A.val {j}, h⟩ ^ 2 := sq_abs _
        linarith
      linarith
    · exact le_refl 0
  have hstep1 := Finset.sum_le_sum fun A (_ : A ∈ Finset.univ) => hamgm A
  -- Show the RHS sum equals ∑_{A ∈ good} v A^2 ≤ ∑_A v A^2 using the involution A ↦ symmDiff A {j}
  let good : Finset (SubsetsLe n r) :=
    Finset.univ.filter fun A : SubsetsLe n r => (symmDiff A.val {j}).card ≤ r
  have hgood_sum :
      (∑ A : SubsetsLe n r,
        if h : (symmDiff A.val {j}).card ≤ r then
          (v A ^ 2 + v ⟨symmDiff A.val {j}, h⟩ ^ 2) / 2
        else 0) =
      ∑ A ∈ good, v A ^ 2 := by
    have hsplit_g :
        (∑ A : SubsetsLe n r,
          if h : (symmDiff A.val {j}).card ≤ r then
            (v A ^ 2 + v ⟨symmDiff A.val {j}, h⟩ ^ 2) / 2
          else 0) =
        (∑ A ∈ good, v A ^ 2 / 2) +
          ∑ A ∈ good, (if h : (symmDiff A.val {j}).card ≤ r then v ⟨symmDiff A.val {j}, h⟩ ^ 2 / 2 else 0) := by
      rw [← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ => ?_
      split_ifs <;> ring
    have hinv :
        (∑ A ∈ good,
          if h : (symmDiff A.val {j}).card ≤ r then v ⟨symmDiff A.val {j}, h⟩ ^ 2 / 2 else 0) =
        ∑ A ∈ good, v A ^ 2 / 2 := by
      refine Finset.sum_nbij
        (fun A => if h : (symmDiff A.val {j}).card ≤ r then ⟨symmDiff A.val {j}, h⟩ else A)
        ?_ ?_ ?_ ?_
      · intro A hA
        have hAg : (symmDiff A.val {j}).card ≤ r := (Finset.mem_filter.mp hA).2
        simp only [dif_pos hAg, good, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [symmDiff_symmDiff_cancel_right]
        exact A.property
      · intro A₁ hA₁ A₂ hA₂ hEq
        have h1 : (symmDiff A₁.val {j}).card ≤ r := (Finset.mem_filter.mp hA₁).2
        have h2 : (symmDiff A₂.val {j}).card ≤ r := (Finset.mem_filter.mp hA₂).2
        simp only [dif_pos h1, dif_pos h2, Subtype.mk.injEq] at hEq
        apply Subtype.ext
        calc A₁.val = symmDiff (symmDiff A₁.val {j}) {j} := (symmDiff_symmDiff_cancel_right _ _).symm
          _ = symmDiff (symmDiff A₂.val {j}) {j} := by rw [hEq]
          _ = A₂.val := symmDiff_symmDiff_cancel_right _ _
      · intro B hB
        have hBg : (symmDiff B.val {j}).card ≤ r := (Finset.mem_filter.mp hB).2
        let A : SubsetsLe n r := ⟨symmDiff B.val {j}, hBg⟩
        have hAg : (symmDiff A.val {j}).card ≤ r := by
          simp only [A, symmDiff_symmDiff_cancel_right]
          exact B.property
        refine ⟨A, ?_, ?_⟩
        · simp [good, hAg]
        · simp only [dif_pos hAg]
          apply Subtype.ext
          simp [A, symmDiff_symmDiff_cancel_right]
      · intro A hA
        have hAg : (symmDiff A.val {j}).card ≤ r := (Finset.mem_filter.mp hA).2
        simp only [dif_pos hAg]
    rw [hsplit_g, hinv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => by ring
  have hle_univ : ∑ A ∈ good, v A ^ 2 ≤ ∑ A : SubsetsLe n r, v A ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun A => sq_nonneg (v A))
  linarith

/-- Sign-vector quadratic form bound: for any `s : Fin n → ℝ` with values in `{-1, 0, +1}`,
its quadratic form on `Q_n^{≤ r}` is bounded by BOTH `|supp s|` and any upper bound `K` on the
quadratic form of `A_1(Q_n^{≤ r})`. -/
lemma weightedCubeAdj_sign_quad_le {n r : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i : Fin n, s i = 1 ∨ s i = -1 ∨ s i = 0)
    (K : ℝ)
    (hK : ∀ w : SubsetsLe n r → ℝ,
      (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
        w A * weightedCubeAdj n r (fun _ => 1) A B * w B) ≤ K * ∑ A : SubsetsLe n r, w A ^ 2)
    (v : SubsetsLe n r → ℝ) :
    let supp := Finset.univ.filter fun i : Fin n => s i ≠ 0
    (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
      v A * weightedCubeAdj n r s A B * v B) ≤
      min (supp.card : ℝ) K * ∑ A : SubsetsLe n r, v A ^ 2 := by
  intro supp
  rw [min_mul_of_nonneg _ _ (Finset.sum_nonneg fun A _ => sq_nonneg (v A))]
  refine le_min ?_ ?_
  · -- Bound 1: ≤ |supp| * ‖v‖₂²
    have hdecomp : ∀ A B : SubsetsLe n r,
        weightedCubeAdj n r s A B =
        ∑ j ∈ supp, weightedCubeAdj n r (fun i => if i = j then s j else 0) A B := by
      intro A B
      simp only [weightedCubeAdj]
      have hterm : ∀ j ∈ supp,
          (∑ i : Fin n, if symmDiff A.val B.val = {i} then (if i = j then s j else 0) else 0) =
          if symmDiff A.val B.val = {j} then s j else 0 := by
        intro j _
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [Finset.sum_congr rfl hterm]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hnot
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      simp [hnot]
    simp_rw [hdecomp]
    calc ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
          v A * (∑ j ∈ supp, weightedCubeAdj n r (fun i => if i = j then s j else 0) A B) * v B
        = ∑ j ∈ supp, ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
            v A * weightedCubeAdj n r (fun i => if i = j then s j else 0) A B * v B := by
            conv_lhs =>
              arg 2; ext A; arg 2; ext B
              rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext B; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ ≤ ∑ _j ∈ supp, ∑ A : SubsetsLe n r, v A ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have habs : |s j| ≤ 1 := by
              rcases hs j with h | h | h <;> simp [h]
            exact weightedCubeAdj_single_quad_le j (s j) habs v
      _ = (supp.card : ℝ) * ∑ A : SubsetsLe n r, v A ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
  · -- Bound 2: ≤ K * ‖v‖₂² via |s_i| ≤ 1 and entrywise nonnegativity of A_1
    let w : SubsetsLe n r → ℝ := fun A => |v A|
    have hw_sq : ∀ A : SubsetsLe n r, w A ^ 2 = v A ^ 2 := fun A => sq_abs (v A)
    have hle :
        (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, v A * weightedCubeAdj n r s A B * v B) ≤
        ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
          w A * weightedCubeAdj n r (fun _ => 1) A B * w B := by
      refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
      have h1 : v A * weightedCubeAdj n r s A B * v B ≤ |v A * weightedCubeAdj n r s A B * v B| :=
        le_abs_self _
      have h2 : |weightedCubeAdj n r s A B| ≤ weightedCubeAdj n r (fun _ => 1) A B := by
        simp only [weightedCubeAdj]
        calc |∑ i : Fin n, if symmDiff A.val B.val = {i} then s i else 0|
            ≤ ∑ i : Fin n, |if symmDiff A.val B.val = {i} then s i else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, if symmDiff A.val B.val = {i} then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs
              · rcases hs i with h | h | h <;> simp [h]
              · simp
      calc v A * weightedCubeAdj n r s A B * v B
          ≤ |v A * weightedCubeAdj n r s A B * v B| := h1
        _ = |v A| * |weightedCubeAdj n r s A B| * |v B| := by rw [abs_mul, abs_mul]
        _ ≤ |v A| * weightedCubeAdj n r (fun _ => 1) A B * |v B| := by
            gcongr
    have hKw := hK w
    simp_rw [hw_sq] at hKw
    linarith

/-- Universal `W₀(c)` Lasserre lower bound: if `1 ≤ c`, `W₀(c) ⊆ P`, and `A_1(Q_n^{≤ r})`
has quadratic form bounded by `c`, then `1/2 ∈ Las_r(P)`. -/
theorem halfVec_mem_lasSet_of_W0_quad_bound {n r c : ℕ} (P : Relaxation01 n)
    (hc1 : 1 ≤ c) (hW : W0 n c ⊆ P.polytope)
    (hK : ∀ w : SubsetsLe n r → ℝ,
      (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
        w A * weightedCubeAdj n r (fun _ => 1) A B * w B) ≤ (c : ℝ) * ∑ A : SubsetsLe n r, w A ^ 2) :
    halfVec n ∈ lasSet P r := by
  refine ⟨unifMoment, ?_, ?_, ?_, ?_, ?_⟩
  · simp [unifMoment]
  · intro i; simp [unifMoment, halfVec]
  · -- Moment matrix M_{r+1}(unifMoment) ⪰ 0
    rw [posSemidef_iff_sum]
    refine ⟨?_, ?_⟩
    · ext I J; simp [momentMatrix, Finset.union_comm]
    · intro u
      have hquad :
          (∑ I : SubsetsLe n (r + 1), ∑ J : SubsetsLe n (r + 1),
            u I * momentMatrix n r unifMoment I J * u J) =
          ((2 : ℝ)⁻¹) ^ n * ∑ U : Finset (Fin n),
            (∑ I : SubsetsLe n (r + 1), u I * indMoment U I.val) ^ 2 := by
        simp only [momentMatrix]
        simp_rw [unifMoment_eq_avg_indMoment]
        calc ∑ I : SubsetsLe n (r + 1), ∑ J : SubsetsLe n (r + 1),
              u I * (((2 : ℝ)⁻¹) ^ n * ∑ U : Finset (Fin n), indMoment U (I.val ∪ J.val)) * u J
            = ((2 : ℝ)⁻¹) ^ n * ∑ U : Finset (Fin n),
                ∑ I : SubsetsLe n (r + 1), ∑ J : SubsetsLe n (r + 1),
                  u I * indMoment U I.val * (u J * indMoment U J.val) := by
                conv_lhs =>
                  arg 2; ext I; arg 2; ext J
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                conv_lhs => arg 2; ext J; rw [Finset.sum_comm]
                rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun U _ => ?_
                rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun I _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun J _ => ?_
                rw [indMoment_union]; ring
          _ = ((2 : ℝ)⁻¹) ^ n * ∑ U : Finset (Fin n),
                (∑ I : SubsetsLe n (r + 1), u I * indMoment U I.val) ^ 2 := by
                congr 1
                refine Finset.sum_congr rfl fun U _ => ?_
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun I _ => by rw [Finset.mul_sum]
      rw [hquad]
      positivity
  · -- Localizing matrices for all g ∈ P.allIneqs
    intro g hg
    rw [posSemidef_iff_sum]
    refine ⟨?_, ?_⟩
    · ext I J; simp [localizingMatrix, Finset.union_comm]
    · intro u
      -- Express quadratic form as average over U of g(1_U) * f(U)^2
      have hquad :
          (∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
            u I * localizingMatrix r g unifMoment I J * u J) =
          ((2 : ℝ)⁻¹) ^ n * ∑ U : Finset (Fin n),
            g.eval (fun i => if i ∈ U then 1 else 0) *
              (∑ I : SubsetsLe n r, u I * indMoment U I.val) ^ 2 := by
        simp only [localizingMatrix, AffineIneq.eval]
        have hentry : ∀ I J : SubsetsLe n r,
            g.d * unifMoment (I.val ∪ J.val) -
              ∑ s : Fin n, g.a s * unifMoment (I.val ∪ J.val ∪ {s}) =
            ((2 : ℝ)⁻¹) ^ n * ∑ U : Finset (Fin n),
              (g.d - ∑ s : Fin n, g.a s * (if s ∈ U then 1 else 0)) *
                (indMoment U I.val * indMoment U J.val) := by
          intro I J
          simp_rw [unifMoment_eq_avg_indMoment, indMoment_union]
          calc g.d * (((2 : ℝ)⁻¹) ^ n * ∑ U : Finset (Fin n), indMoment U I.val * indMoment U J.val) -
                ∑ s : Fin n, g.a s *
                  (((2 : ℝ)⁻¹) ^ n * ∑ U : Finset (Fin n),
                    indMoment U I.val * indMoment U J.val * indMoment U {s})
              = ((2 : ℝ)⁻¹) ^ n * ∑ U : Finset (Fin n),
                  (g.d * (indMoment U I.val * indMoment U J.val) -
                    ∑ s : Fin n, g.a s * (indMoment U I.val * indMoment U J.val * (if s ∈ U then 1 else 0))) := by
                  rw [Finset.sum_sub_distrib, mul_sub]
                  congr 1
                  · rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun U _ => by ring
                  · conv_rhs => rw [Finset.mul_sum]; arg 2; ext U; rw [Finset.mul_sum]
                    conv_rhs => rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun s _ => ?_
                    rw [← mul_assoc, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun U _ => by
                      simp only [indMoment, Finset.singleton_subset_iff]; ring
            _ = ((2 : ℝ)⁻¹) ^ n * ∑ U : Finset (Fin n),
                  (g.d - ∑ s : Fin n, g.a s * (if s ∈ U then 1 else 0)) *
                    (indMoment U I.val * indMoment U J.val) := by
                  congr 1
                  refine Finset.sum_congr rfl fun U _ => ?_
                  rw [sub_mul, Finset.sum_mul]
                  congr 1
                  refine Finset.sum_congr rfl fun s _ => by ring
        simp_rw [hentry]
        conv_lhs =>
          arg 2; ext I; arg 2; ext J
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext J; rw [Finset.sum_comm]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.sum_comm]
        have hsq :
            (∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
              u I * (((2 : ℝ)⁻¹) ^ n *
                ((g.d - ∑ s : Fin n, g.a s * (if s ∈ U then 1 else 0)) *
                  (indMoment U I.val * indMoment U J.val))) * u J) =
            ((2 : ℝ)⁻¹) ^ n *
              ((g.d - ∑ s : Fin n, g.a s * (if s ∈ U then 1 else 0)) *
                (∑ I : SubsetsLe n r, u I * indMoment U I.val) ^ 2) := by
          rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ => by ring
        rw [hsq]
      rw [hquad]
      -- Case split: box inequality vs non-box inequality in P.ineqs
      rcases List.mem_append.mp hg with hbox | hineq
      · -- Box inequalities are pointwise ≥ 0 on every binary vertex 1_U
        apply mul_nonneg (by positivity)
        refine Finset.sum_nonneg fun U _ => mul_nonneg ?_ (sq_nonneg _)
        rcases (mem_boxIneqs_iff g).mp hbox with ⟨i, rfl | rfl⟩
        · rw [eval_boxLower]; split_ifs <;> norm_num
        · rw [eval_boxUpper]; split_ifs <;> norm_num
      · -- Non-box inequality g ∈ P.ineqs: Abel summation + Walsh expansion
        apply mul_nonneg (by positivity)
        rcases bitPoly_eq_walsh_expansion u with ⟨v, hv⟩
        simp_rw [hv]
        let a : Fin n → ℝ := fun i => g.a i / 2
        let cg : ℝ := g.d - ∑ i : Fin n, g.a i / 2
        have hg_spin : ∀ U : Finset (Fin n),
            g.eval (fun i => if i ∈ U then 1 else 0) =
            cg - ∑ i : Fin n, a i * (if i ∈ U then (1 : ℝ) else -1) := by
          intro U
          simp only [AffineIneq.eval, cg, a]
          have h1 : (∑ i : Fin n, g.a i * (if i ∈ U then (1 : ℝ) else 0)) =
              (∑ i : Fin n, g.a i / 2) +
                ∑ i : Fin n, g.a i / 2 * (if i ∈ U then (1 : ℝ) else -1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
          linarith
        simp_rw [hg_spin]
        have hpa := subsetWalsh_parseval_and_adj a v
        have hdiff :
            (∑ U : Finset (Fin n),
              (cg - ∑ i : Fin n, a i * (if i ∈ U then (1 : ℝ) else -1)) *
                (∑ A : SubsetsLe n r, v A * subsetWalsh A.val U) ^ 2) =
            (2 : ℝ) ^ n * (cg * (∑ A : SubsetsLe n r, v A ^ 2) -
              ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, v A * weightedCubeAdj n r a A B * v B) := by
          have hsub : ∀ U : Finset (Fin n),
              (cg - ∑ i : Fin n, a i * (if i ∈ U then (1 : ℝ) else -1)) *
                (∑ A : SubsetsLe n r, v A * subsetWalsh A.val U) ^ 2 =
              cg * (∑ A : SubsetsLe n r, v A * subsetWalsh A.val U) ^ 2 -
              (∑ i : Fin n, a i * (if i ∈ U then (1 : ℝ) else -1)) *
                (∑ A : SubsetsLe n r, v A * subsetWalsh A.val U) ^ 2 := fun _ => sub_mul _ _ _
          simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hpa.1, hpa.2]
          ring
        rw [hdiff]
        apply mul_nonneg (by positivity)
        -- Abel summation: sort |a i| in decreasing order
        let π : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => OrderDual.toDual |a i|)
        have hanti : ∀ i j : Fin n, i ≤ j → |a (π j)| ≤ |a (π i)| := fun i j hij =>
          Tuple.monotone_sort (fun k : Fin n => OrderDual.toDual |a k|) hij
        -- Evaluate g on w* ∈ W0 n c aligned with top c coordinates of |a|
        let wstar : Fin n → ℝ := fun i =>
          if (π.symm i).val < c then
            if 0 ≤ a i then 1 else 0
          else (1 : ℝ) / 2
        have hwstar_mem : wstar ∈ W0 n c := by
          refine ⟨?_, ?_⟩
          · intro i
            simp only [wstar]
            split_ifs <;> simp
          · have hsub : (Finset.univ.filter fun i : Fin n => wstar i = 0 ∨ wstar i = 1) ⊆
                Finset.univ.filter fun i : Fin n => (π.symm i).val < c := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_contra hnot
              simp only [wstar, if_neg hnot] at hi
              norm_num at hi
            calc (Finset.univ.filter fun i : Fin n => wstar i = 0 ∨ wstar i = 1).card
                ≤ (Finset.univ.filter fun i : Fin n => (π.symm i).val < c).card :=
                  Finset.card_le_card hsub
              _ = (Finset.univ.filter fun j : Fin n => j.val < c).card := by
                  refine Finset.card_bij (fun i _ => π.symm i) ?_ ?_ ?_
                  · intro i hi; simpa using hi
                  · intro i₁ _ i₂ _ hEq; exact π.symm.injective hEq
                  · intro j hj; refine ⟨π j, ?_, by simp⟩; simpa using hj
              _ ≤ c := by
                  have hinj : (Finset.univ.filter fun j : Fin n => j.val < c).card ≤
                      (Finset.range c).card := by
                    refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
                    · intro j hj
                      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_range] at hj ⊢
                      exact hj
                    · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
                  simpa using hinj
        have hgw : 0 ≤ g.eval wstar := (hW hwstar_mem).2.1 g hineq
        have hcg_ge : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < c), |a (π j)|) ≤ cg := by
          have heval : g.eval wstar =
              cg - ∑ i : Fin n, a i * (2 * wstar i - 1) := by
            simp only [AffineIneq.eval, cg, a]
            have h1 : (∑ i : Fin n, g.a i * wstar i) =
                (∑ i : Fin n, g.a i / 2) + ∑ i : Fin n, (g.a i / 2) * (2 * wstar i - 1) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            linarith
          have hsum_eq : (∑ i : Fin n, a i * (2 * wstar i - 1)) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < c), |a (π j)| := by
            rw [← Equiv.sum_comp π]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [wstar, Equiv.symm_apply_apply]
            by_cases hj : j.val < c
            · rw [if_pos hj, if_pos hj]
              by_cases ha : 0 ≤ a (π j)
              · rw [if_pos ha, abs_of_nonneg ha]; ring
              · rw [if_neg ha, abs_of_neg (lt_of_not_ge ha)]; ring
            · rw [if_neg hj, if_neg hj]; ring
          linarith
        -- Define α_k, β_k ≥ 0, and signed prefix vectors s_k
        let α : ℕ → ℝ := fun k => if h : k < n then |a (π ⟨k, h⟩)| else 0
        let β : Fin n → ℝ := fun k => α k.val - α (k.val + 1)
        have hβ_nonneg : ∀ k : Fin n, 0 ≤ β k := by
          intro k
          simp only [β, α, dif_pos k.isLt]
          split_ifs with h1
          · exact sub_nonneg.mpr (hanti ⟨k.val, k.isLt⟩ ⟨k.val + 1, h1⟩ (by simp [Fin.le_def]))
          · exact sub_nonneg.mpr (by linarith [abs_nonneg (a (π k))])
        let svec : Fin n → Fin n → ℝ := fun k i =>
          if (π.symm i).val ≤ k.val then (if 0 ≤ a i then 1 else -1) else 0
        have ha_decomp : ∀ i : Fin n, a i = ∑ k : Fin n, β k * svec k i := by
          intro i
          let j : Fin n := π.symm i
          have hπj : π j = i := π.apply_symm_apply i
          have htel : (∑ k ∈ Finset.univ.filter (fun k : Fin n => j.val ≤ k.val), β k) = |a i| := by
            -- Telescoping sum from j.val to n - 1
            have hrange :
                (∑ k ∈ Finset.univ.filter (fun k : Fin n => j.val ≤ k.val), β k) =
                ∑ t ∈ Finset.Ico j.val n, (α t - α (t + 1)) := by
              refine Finset.sum_nbij Fin.val ?_ ?_ ?_ ?_
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                exact Finset.mem_Ico.mpr ⟨hk, k.isLt⟩
              · intro k₁ _ k₂ _ hEq; exact Fin.ext hEq
              · intro t ht
                rcases Finset.mem_Ico.mp (Finset.mem_coe.mp ht) with ⟨hjt, htn⟩
                refine ⟨⟨t, htn⟩, ?_, rfl⟩
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                exact hjt
              · intro _ _; rfl
            rw [hrange]
            have hsum_sub : ∑ t ∈ Finset.Ico j.val n, (α t - α (t + 1)) = α j.val - α n := by
              have hind : ∀ d : ℕ, ∀ start : ℕ,
                  ∑ t ∈ Finset.Ico start (start + d), (α t - α (t + 1)) = α start - α (start + d) := by
                intro d
                induction d with
                | zero => intro start; simp
                | succ d ih =>
                  intro start
                  rw [show start + (d + 1) = (start + d) + 1 by omega,
                    Finset.sum_Ico_succ_top (by omega), ih start]
                  ring
              have hEq : j.val + (n - j.val) = n := Nat.add_sub_cancel' (le_of_lt j.isLt)
              have h0 := hind (n - j.val) j.val
              rwa [hEq] at h0
            rw [hsum_sub]
            simp only [α, dif_pos j.isLt, dif_neg (lt_irrefl n), sub_zero, Fin.eta, hπj]
          have hfact : (∑ k : Fin n, β k * svec k i) =
              (if 0 ≤ a i then (1 : ℝ) else -1) *
                ∑ k ∈ Finset.univ.filter (fun k : Fin n => j.val ≤ k.val), β k := by
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [svec, j]
            split_ifs <;> ring
          rw [hfact, htel]
          by_cases ha : 0 ≤ a i
          · rw [if_pos ha, abs_of_nonneg ha]; ring
          · rw [if_neg ha, abs_of_neg (lt_of_not_ge ha)]; ring
        have htop_decomp :
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < c), |a (π j)|) =
            ∑ k : Fin n, (min (k.val + 1) c : ℝ) * β k := by
          have hα_sum : ∀ j : Fin n, |a (π j)| =
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => j.val ≤ k.val), β k := by
            intro j
            have h := ha_decomp (π j)
            -- Same telescoping sum directly
            have hrange :
                (∑ k ∈ Finset.univ.filter (fun k : Fin n => j.val ≤ k.val), β k) =
                ∑ t ∈ Finset.Ico j.val n, (α t - α (t + 1)) := by
              refine Finset.sum_nbij Fin.val ?_ ?_ ?_ ?_
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                exact Finset.mem_Ico.mpr ⟨hk, k.isLt⟩
              · intro k₁ _ k₂ _ hEq; exact Fin.ext hEq
              · intro t ht
                rcases Finset.mem_Ico.mp (Finset.mem_coe.mp ht) with ⟨hjt, htn⟩
                refine ⟨⟨t, htn⟩, ?_, rfl⟩
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                exact hjt
              · intro _ _; rfl
            rw [hrange]
            have hind : ∀ d : ℕ, ∀ start : ℕ,
                ∑ t ∈ Finset.Ico start (start + d), (α t - α (t + 1)) = α start - α (start + d) := by
              intro d
              induction d with
              | zero => intro start; simp
              | succ d ih =>
                intro start
                rw [show start + (d + 1) = (start + d) + 1 by omega,
                  Finset.sum_Ico_succ_top (by omega), ih start]
                ring
            have hEq : j.val + (n - j.val) = n := Nat.add_sub_cancel' (le_of_lt j.isLt)
            have h0 := hind (n - j.val) j.val
            rw [hEq] at h0
            rw [h0]
            simp only [α, dif_pos j.isLt, dif_neg (lt_irrefl n), sub_zero, Fin.eta]
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < c), |a (π j)|
              = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < c),
                  ∑ k : Fin n, if j.val ≤ k.val then β k else 0 := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [hα_sum j, Finset.sum_filter]
            _ = ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < c),
                  if j.val ≤ k.val then β k else 0 := Finset.sum_comm
            _ = ∑ k : Fin n, (min (k.val + 1) c : ℝ) * β k := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                  congr 1
                  have hcard :
                      ((Finset.univ.filter fun j : Fin n => j.val < c).filter
                        fun j : Fin n => j.val ≤ k.val).card = min (k.val + 1) c := by
                    have hbij :
                        ((Finset.univ.filter fun j : Fin n => j.val < c).filter
                          fun j : Fin n => j.val ≤ k.val).card =
                        (Finset.range (min (k.val + 1) c)).card := by
                      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
                      · intro j hj
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                        exact Finset.mem_range.mpr (lt_min (Nat.lt_succ_of_le hj.2) hj.1)
                      · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
                      · intro t ht
                        have ht' := Finset.mem_range.mp ht
                        have ht_k : t ≤ k.val := Nat.lt_succ_iff.mp (lt_of_lt_of_le ht' (min_le_left _ _))
                        have ht_c : t < c := lt_of_lt_of_le ht' (min_le_right _ _)
                        have ht_n : t < n := lt_of_le_of_lt ht_k k.isLt
                        refine ⟨⟨t, ht_n⟩, ?_, rfl⟩
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        exact ⟨ht_c, ht_k⟩
                    simpa using hbij
                  rw [hcard]
                  push_cast
                  rfl
        -- Combine linearity of weightedCubeAdj in `a` with `weightedCubeAdj_sign_quad_le`
        have hlin :
            (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, v A * weightedCubeAdj n r a A B * v B) =
            ∑ k : Fin n, β k *
              (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, v A * weightedCubeAdj n r (svec k) A B * v B) := by
          have hA : ∀ A B : SubsetsLe n r,
              weightedCubeAdj n r a A B = ∑ k : Fin n, β k * weightedCubeAdj n r (svec k) A B := by
            intro A B
            simp only [weightedCubeAdj]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs
            · exact ha_decomp i
            · simp
          simp_rw [hA]
          conv_lhs =>
            arg 2; ext A; arg 2; ext B
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext B; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => by ring
        have hquad_le :
            (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, v A * weightedCubeAdj n r a A B * v B) ≤
            (∑ k : Fin n, (min (k.val + 1) c : ℝ) * β k) * ∑ A : SubsetsLe n r, v A ^ 2 := by
          rw [hlin, Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          have hsk_vals : ∀ i : Fin n, svec k i = 1 ∨ svec k i = -1 ∨ svec k i = 0 := by
            intro i; simp only [svec]; split_ifs <;> simp
          have hbd := weightedCubeAdj_sign_quad_le (svec k) hsk_vals (c : ℝ) hK v
          have hsupp_card :
              (Finset.univ.filter fun i : Fin n => svec k i ≠ 0).card = k.val + 1 := by
            have hbij : (Finset.univ.filter fun i : Fin n => svec k i ≠ 0).card =
                (Finset.range (k.val + 1)).card := by
              refine Finset.card_bij (fun i _ => (π.symm i).val) ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, svec] at hi
                have hle : (π.symm i).val ≤ k.val := by
                  by_contra hnot; simp [hnot] at hi
                exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
              · intro i₁ _ i₂ _ hEq
                exact π.symm.injective (Fin.ext hEq)
              · intro t ht
                have htk : t ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
                have htn : t < n := lt_of_le_of_lt htk k.isLt
                refine ⟨π ⟨t, htn⟩, ?_, by simp⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, svec,
                  Equiv.symm_apply_apply, if_pos htk]
                split_ifs <;> norm_num
            simpa using hbij
          dsimp only at hbd
          rw [hsupp_card] at hbd
          have hmin_cast : min ((k.val + 1 : ℕ) : ℝ) (c : ℝ) = ((min (k.val + 1) c : ℕ) : ℝ) := by
            exact_mod_cast (Nat.cast_min (k.val + 1) c).symm
          rw [hmin_cast] at hbd
          calc β k * (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
                v A * weightedCubeAdj n r (svec k) A B * v B)
              ≤ β k * (((min (k.val + 1) c : ℕ) : ℝ) * ∑ A : SubsetsLe n r, v A ^ 2) :=
                mul_le_mul_of_nonneg_left hbd (hβ_nonneg k)
            _ = (min (k.val + 1) c : ℝ) * β k * ∑ A : SubsetsLe n r, v A ^ 2 := by
                push_cast; ring
        have hsum_nonneg : 0 ≤ ∑ A : SubsetsLe n r, v A ^ 2 :=
          Finset.sum_nonneg fun A _ => sq_nonneg _
        have hcg_mul :
            (∑ k : Fin n, (min (k.val + 1) c : ℝ) * β k) * ∑ A : SubsetsLe n r, v A ^ 2 ≤
            cg * ∑ A : SubsetsLe n r, v A ^ 2 := by
          rw [← htop_decomp]
          exact mul_le_mul_of_nonneg_right hcg_ge hsum_nonneg
        linarith
  · -- Defining equations h ∈ P.eqs vanish identically on W₀(c) (since 1 ≤ c), so h = 0
    intro h hh
    have hhalf : h.eval (halfVec n) = 0 := (hW halfVec_mem_W0).2.2 h hh
    have ha0 : ∀ i : Fin n, h.a i = 0 := by
      intro i
      let w : Fin n → ℝ := Function.update (halfVec n) i 1
      have hw : w ∈ W0 n c := by
        have h0 : halfVec n ∈ W0 n 0 := halfVec_mem_W0
        have h1 := update_mem_W0 h0 i (by norm_num : (1 : ℝ) = 0 ∨ (1 : ℝ) = 1)
        exact W0_mono hc1 h1
      have hev : h.eval w = 0 := (hW hw).2.2 h hh
      have hdiff : h.eval (halfVec n) - h.eval w = h.a i / 2 := by
        simp only [AffineIneq.eval, w]
        have hsum : (∑ j : Fin n, h.a j * Function.update (halfVec n) i 1 j) -
            (∑ j : Fin n, h.a j * halfVec n j) = h.a i / 2 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · simp [halfVec]; ring
          · intro j _ hji; simp [Function.update_of_ne hji]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        rw [← hsum]
        ring
      linarith
    have hd0 : h.d = 0 := by
      simp only [AffineIneq.eval, ha0, zero_mul, Finset.sum_const_zero, sub_zero] at hhalf
      exact hhalf
    ext I J
    simp [localizingMatrix, hd0, ha0]

/-! ## Section 5: Unified `(2r + 1)`-wise Independent SOS Refutation for `P` and `Q(P)` -/

/-- Exact `(2r + 1)`-wise independent distribution refutes `Las_r(P)` whenever `c < lam`
and `γ` achieves Rayleigh quotient `lam` on `A_1(Q_n^{≤ r})`. -/
theorem lasSet_empty_of_indep_dist {n r : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Relaxation01 n) (a : ι → Fin n → ℝ) (c : ℝ)
    (ha_sign : ∀ ω i, a ω i = 1 ∨ a ω i = -1)
    (ha_indep : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ 2 * r + 1 →
      ∑ ω : ι, ∏ i ∈ S, a ω i = 0)
    (ha_mem : ∀ ω : ι, spinHalfspace (a ω) c ∈ P.ineqs)
    (w0 : SubsetsLe n r → ℝ) (lam : ℝ) (hclam : c < lam)
    (hw_norm : ∑ A : SubsetsLe n r, w0 A ^ 2 = 1)
    (hw_quad : ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
      w0 A * weightedCubeAdj n r (fun _ => 1) A B * w0 B = lam) :
    lasSet P r = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨y, hy0, _, _, hloc, _⟩
  -- For each ω, let v_ω A = w0 A * ∏_{i ∈ A} a ω i and u_ω I = ∑ A, spinCoeff A I * v_ω A
  have hnonneg : ∀ ω : ι,
      0 ≤ c * (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
            (w0 A * ∏ i ∈ A.val, a ω i) * (w0 B * ∏ i ∈ B.val, a ω i) *
              spinMoment y (symmDiff A.val B.val)) -
          ∑ k : Fin n, a ω k * (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
            (w0 A * ∏ i ∈ A.val, a ω i) * (w0 B * ∏ i ∈ B.val, a ω i) *
              spinMoment y (symmDiff (symmDiff A.val B.val) {k})) := by
    intro ω
    have hpsd := hloc (spinHalfspace (a ω) c) (List.mem_append_right _ (ha_mem ω))
    have hquad := (posSemidef_iff_sum _).mp hpsd |>.2
      (fun I => ∑ A : SubsetsLe n r, spinCoeff A.val I.val * (w0 A * ∏ i ∈ A.val, a ω i))
    have heq := localizingMatrix_spinHalfspace_spinBasis (a ω) c y
      (fun A => w0 A * ∏ i ∈ A.val, a ω i)
    dsimp only at heq
    linarith
  have hsum_nonneg :
      0 ≤ ∑ ω : ι,
        (c * (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
            (w0 A * ∏ i ∈ A.val, a ω i) * (w0 B * ∏ i ∈ B.val, a ω i) *
              spinMoment y (symmDiff A.val B.val)) -
          ∑ k : Fin n, a ω k * (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
            (w0 A * ∏ i ∈ A.val, a ω i) * (w0 B * ∏ i ∈ B.val, a ω i) *
              spinMoment y (symmDiff (symmDiff A.val B.val) {k}))) :=
    Finset.sum_nonneg fun ω _ => hnonneg ω
  -- Product of ±1 characters on A and B equals character on symmDiff A B
  have hprod_mul : ∀ (ω : ι) (A B : Finset (Fin n)),
      (∏ i ∈ A, a ω i) * (∏ i ∈ B, a ω i) = ∏ i ∈ symmDiff A B, a ω i := by
    intro ω A B
    have h1 : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
    have h2 : B = (B \ A) ∪ (A ∩ B) := by
      rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
    have hpA : ∏ i ∈ A, a ω i = (∏ i ∈ A \ B, a ω i) * (∏ i ∈ A ∩ B, a ω i) := by
      conv_lhs => rw [h1]; exact Finset.prod_union (Finset.disjoint_sdiff_inter A B)
    have hpB : ∏ i ∈ B, a ω i = (∏ i ∈ B \ A, a ω i) * (∏ i ∈ A ∩ B, a ω i) := by
      conv_lhs => rw [h2]
      exact Finset.prod_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A)
    have hsq : (∏ i ∈ A ∩ B, a ω i) * (∏ i ∈ A ∩ B, a ω i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      rcases ha_sign ω i with h | h <;> simp [h]
    rw [hpA, hpB, Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
    calc ((∏ i ∈ A \ B, a ω i) * (∏ i ∈ A ∩ B, a ω i)) *
          ((∏ i ∈ B \ A, a ω i) * (∏ i ∈ A ∩ B, a ω i))
        = ((∏ i ∈ A \ B, a ω i) * (∏ i ∈ B \ A, a ω i)) *
          ((∏ i ∈ A ∩ B, a ω i) * (∏ i ∈ A ∩ B, a ω i)) := by ring
      _ = (∏ i ∈ A \ B, a ω i) * (∏ i ∈ B \ A, a ω i) := by rw [hsq, mul_one]
  -- Evaluate Term 1
  have hterm1 :
      (∑ ω : ι, c * ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
        (w0 A * ∏ i ∈ A.val, a ω i) * (w0 B * ∏ i ∈ B.val, a ω i) *
          spinMoment y (symmDiff A.val B.val)) =
      (Fintype.card ι : ℝ) * c * (∑ A : SubsetsLe n r, w0 A ^ 2) * y ∅ := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext A; rw [Finset.sum_comm]
    have hinner : ∀ A B : SubsetsLe n r,
        (∑ ω : ι, (w0 A * ∏ i ∈ A.val, a ω i) * (w0 B * ∏ i ∈ B.val, a ω i) *
          spinMoment y (symmDiff A.val B.val)) =
        if A = B then (Fintype.card ι : ℝ) * w0 A ^ 2 * y ∅ else 0 := by
      intro A B
      have hrew : ∀ ω : ι,
          (w0 A * ∏ i ∈ A.val, a ω i) * (w0 B * ∏ i ∈ B.val, a ω i) *
            spinMoment y (symmDiff A.val B.val) =
          (w0 A * w0 B * spinMoment y (symmDiff A.val B.val)) *
            ∏ i ∈ symmDiff A.val B.val, a ω i := fun ω => by
        rw [← hprod_mul ω A.val B.val]; ring
      simp_rw [hrew, ← Finset.mul_sum]
      by_cases hAB : A = B
      · subst hAB
        rw [if_pos rfl, symmDiff_self]
        simp [spinMoment, spinCoeff]
        ring
      · rw [if_neg hAB]
        have hne : (symmDiff A.val B.val).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (fun h => hAB (Subtype.ext (symmDiff_eq_bot.mp h)))
        have hcard : (symmDiff A.val B.val).card ≤ 2 * r + 1 := by
          have h1 : (symmDiff A.val B.val).card ≤ (A.val ∪ B.val).card :=
            Finset.card_le_card (Finset.symmDiff_subset_union)
          have h2 : (A.val ∪ B.val).card ≤ A.val.card + B.val.card := Finset.card_union_le _ _
          have := A.property; have := B.property; omega
        rw [ha_indep _ hne hcard, mul_zero]
    simp_rw [hinner]
    have hdiag : (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
        if A = B then (Fintype.card ι : ℝ) * w0 A ^ 2 * y ∅ else 0) =
        ∑ A : SubsetsLe n r, (Fintype.card ι : ℝ) * w0 A ^ 2 * y ∅ := by
      refine Finset.sum_congr rfl fun A _ => by simp
    rw [hdiag, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  -- Evaluate Term 2
  have hterm2 :
      (∑ ω : ι, ∑ k : Fin n, a ω k * ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
        (w0 A * ∏ i ∈ A.val, a ω i) * (w0 B * ∏ i ∈ B.val, a ω i) *
          spinMoment y (symmDiff (symmDiff A.val B.val) {k})) =
      (Fintype.card ι : ℝ) *
        (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
          w0 A * weightedCubeAdj n r (fun _ => 1) A B * w0 B) * y ∅ := by
    conv_lhs =>
      arg 2; ext ω; arg 2; ext k
      rw [Finset.mul_sum]
      arg 2; ext A
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    -- Put A, B outside, then k, then ω
    calc ∑ k : Fin n, ∑ ω : ι, ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
          a ω k * ((w0 A * ∏ i ∈ A.val, a ω i) * (w0 B * ∏ i ∈ B.val, a ω i) *
            spinMoment y (symmDiff (symmDiff A.val B.val) {k}))
        = ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, ∑ k : Fin n, ∑ ω : ι,
            (w0 A * w0 B * spinMoment y (symmDiff (symmDiff A.val B.val) {k})) *
              ∏ i ∈ symmDiff (symmDiff A.val B.val) {k}, a ω i := by
            conv_lhs =>
              arg 2; ext k; rw [Finset.sum_comm]
              arg 2; ext A; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun B _ => ?_
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω _ => ?_
            have h1 : a ω k * ((∏ i ∈ A.val, a ω i) * (∏ i ∈ B.val, a ω i)) =
                ∏ i ∈ symmDiff (symmDiff A.val B.val) {k}, a ω i := by
              rw [hprod_mul ω A.val B.val, ← hprod_mul ω (symmDiff A.val B.val) {k}]
              simp [mul_comm]
            calc a ω k * ((w0 A * ∏ i ∈ A.val, a ω i) * (w0 B * ∏ i ∈ B.val, a ω i) *
                  spinMoment y (symmDiff (symmDiff A.val B.val) {k}))
                = (w0 A * w0 B * spinMoment y (symmDiff (symmDiff A.val B.val) {k})) *
                  (a ω k * ((∏ i ∈ A.val, a ω i) * (∏ i ∈ B.val, a ω i))) := by ring
              _ = _ := by rw [h1]
      _ = ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, ∑ k : Fin n,
            if symmDiff A.val B.val = {k} then (Fintype.card ι : ℝ) * w0 A * w0 B * y ∅ else 0 := by
            refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
              Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum]
            by_cases hk : symmDiff A.val B.val = {k}
            · rw [if_pos hk, hk, symmDiff_self]
              simp [spinMoment, spinCoeff]
              ring
            · rw [if_neg hk]
              have hne : (symmDiff (symmDiff A.val B.val) {k}).Nonempty :=
                Finset.nonempty_iff_ne_empty.mpr (fun h => hk (symmDiff_eq_bot.mp h))
              have hcard : (symmDiff (symmDiff A.val B.val) {k}).card ≤ 2 * r + 1 := by
                have h1 : (symmDiff (symmDiff A.val B.val) {k}).card ≤
                    (symmDiff A.val B.val ∪ {k}).card :=
                  Finset.card_le_card Finset.symmDiff_subset_union
                have h2 : (symmDiff A.val B.val ∪ {k}).card ≤ (symmDiff A.val B.val).card + 1 :=
                  by simpa using Finset.card_union_le (symmDiff A.val B.val) {k}
                have h3 : (symmDiff A.val B.val).card ≤ A.val.card + B.val.card :=
                  le_trans (Finset.card_le_card Finset.symmDiff_subset_union) (Finset.card_union_le _ _)
                have := A.property; have := B.property; omega
              rw [ha_indep _ hne hcard, mul_zero]
      _ = (Fintype.card ι : ℝ) *
            (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
              w0 A * weightedCubeAdj n r (fun _ => 1) A B * w0 B) * y ∅ := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun B _ => ?_
            simp only [weightedCubeAdj]
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  rw [Finset.sum_sub_distrib, hterm1, hterm2, hy0, hw_norm, hw_quad] at hsum_nonneg
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

/-- Same `(2r + 1)`-wise independent distribution forces `Las_r(Q(P)) ⊆ {0}` on the cone lift
`Q(P) = P.coneLift` (for `1 ≤ r`). -/
theorem lasSet_coneLift_subset_zero_of_indep_dist {n r : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (hr1 : 1 ≤ r) (P : Relaxation01 n) (a : ι → Fin n → ℝ) (c : ℝ)
    (ha_sign : ∀ ω i, a ω i = 1 ∨ a ω i = -1)
    (ha_indep : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ 2 * r + 1 →
      ∑ ω : ι, ∏ i ∈ S, a ω i = 0)
    (ha_mem : ∀ ω : ι, spinHalfspace (a ω) c ∈ P.ineqs)
    (w0 : SubsetsLe n r → ℝ) (lam : ℝ) (hclam : c < lam)
    (hw_norm : ∑ A : SubsetsLe n r, w0 A ^ 2 = 1)
    (hw_quad : ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
      w0 A * weightedCubeAdj n r (fun _ => 1) A B * w0 B = lam) :
    lasSet P.coneLift r ⊆ {(0 : Fin (n + 1) → ℝ)} := by
  intro x hx
  rcases hx with ⟨y, hy0, hy1, _, hloc, _⟩
  -- Define conditioned moment vector y₀ S := y (insert 0 (S.map (Fin.succEmb n)))
  let y0 : Finset (Fin n) → ℝ := fun S => y (insert 0 (S.map (Fin.succEmb n)))
  have hy0_empty : y0 ∅ = x 0 := by simp [y0, hy1 0]
  -- Embed I ∈ SubsetsLe n r into SubsetsLe (n + 1) r by inserting 0 when |I| < r
  let liftIdx : SubsetsLe n r → SubsetsLe (n + 1) r := fun I =>
    if h : I.val.card < r then
      ⟨insert 0 (I.val.map (Fin.succEmb n)), by
        have h0 : (0 : Fin (n + 1)) ∉ I.val.map (Fin.succEmb n) := by simp
        rw [Finset.card_insert_of_notMem h0, Finset.card_map]
        omega⟩
    else
      ⟨I.val.map (Fin.succEmb n), by rw [Finset.card_map]; exact I.property⟩
  -- For each ω, form u_ω on SubsetsLe n r and lift to SubsetsLe (n + 1) r
  let vω : ι → SubsetsLe n r → ℝ := fun ω A => w0 A * ∏ i ∈ A.val, a ω i
  let uω : ι → SubsetsLe n r → ℝ := fun ω I =>
    ∑ A : SubsetsLe n r, spinCoeff A.val I.val * vω ω A
  -- Pull back localizingMatrix r (coneHomog (spinHalfspace (a ω) c)) y along liftIdx
  have hnonneg : ∀ ω : ι,
      0 ≤ ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
        uω ω I * localizingMatrix r (AffineIneq.coneHomog (spinHalfspace (a ω) c)) y
          (liftIdx I) (liftIdx J) * uω ω J := by
    intro ω
    have hmem : AffineIneq.coneHomog (spinHalfspace (a ω) c) ∈ P.coneLift.allIneqs :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (ha_mem ω)))
    have hpsd := hloc _ hmem
    -- Build vector U on SubsetsLe (n + 1) r by summing uω over preimage of liftIdx
    let U : SubsetsLe (n + 1) r → ℝ := fun S =>
      ∑ I : SubsetsLe n r, if liftIdx I = S then uω ω I else 0
    have hq := (posSemidef_iff_sum _).mp hpsd |>.2 U
    have hpull :
        (∑ S : SubsetsLe (n + 1) r, ∑ T : SubsetsLe (n + 1) r,
          U S * localizingMatrix r (AffineIneq.coneHomog (spinHalfspace (a ω) c)) y S T * U T) =
        ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
          uω ω I * localizingMatrix r (AffineIneq.coneHomog (spinHalfspace (a ω) c)) y
            (liftIdx I) (liftIdx J) * uω ω J := by
      simp only [U]
      calc ∑ S : SubsetsLe (n + 1) r, ∑ T : SubsetsLe (n + 1) r,
            (∑ I : SubsetsLe n r, if liftIdx I = S then uω ω I else 0) *
              localizingMatrix r (AffineIneq.coneHomog (spinHalfspace (a ω) c)) y S T *
              (∑ J : SubsetsLe n r, if liftIdx J = T then uω ω J else 0)
          = ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
              ∑ S : SubsetsLe (n + 1) r, ∑ T : SubsetsLe (n + 1) r,
                (if liftIdx I = S then uω ω I else 0) *
                  localizingMatrix r (AffineIneq.coneHomog (spinHalfspace (a ω) c)) y S T *
                  (if liftIdx J = T then uω ω J else 0) := by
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
        _ = ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
              uω ω I * localizingMatrix r (AffineIneq.coneHomog (spinHalfspace (a ω) c)) y
                (liftIdx I) (liftIdx J) * uω ω J := by
              refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
              rw [Finset.sum_eq_single (liftIdx I)]
              · rw [Finset.sum_eq_single (liftIdx J)]
                · simp
                · intro T _ hT; simp [Ne.symm hT]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro S _ hS; refine Finset.sum_eq_zero fun T _ => by simp [Ne.symm hS]
              · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  have hsum_nonneg :
      0 ≤ ∑ ω : ι, ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
        uω ω I * localizingMatrix r (AffineIneq.coneHomog (spinHalfspace (a ω) c)) y
          (liftIdx I) (liftIdx J) * uω ω J :=
    Finset.sum_nonneg fun ω _ => hnonneg ω
  -- Expand localizingMatrix of coneHomog (spinHalfspace (a ω) c)
  have hcone_entry : ∀ (ω : ι) (I J : SubsetsLe n r),
      localizingMatrix r (AffineIneq.coneHomog (spinHalfspace (a ω) c)) y
        (liftIdx I) (liftIdx J) =
      (c + ∑ k : Fin n, a ω k) * y0 (I.val ∪ J.val) -
        ∑ k : Fin n, (2 * a ω k) * y ((liftIdx I).val ∪ (liftIdx J).val ∪ {k.succ}) := by
    intro ω I J
    simp only [localizingMatrix, AffineIneq.coneHomog, spinHalfspace, zero_mul, zero_sub]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h0_union : (liftIdx I).val ∪ (liftIdx J).val ∪ {0} =
        insert 0 ((I.val ∪ J.val).map (Fin.succEmb n)) := by
      rw [Finset.map_union]
      simp only [liftIdx]
      split_ifs <;>
        simp only [Finset.insert_union, Finset.union_insert, Finset.union_singleton,
          Finset.insert_idem]
    rw [h0_union]
    simp only [y0]
    ring
  -- Key vanishing: when |I| = r and |J| = r, ∑_ω a ω k * uω ω I * uω ω J = 0 identically!
  have htop_zero : ∀ (I J : SubsetsLe n r) (k : Fin n),
      I.val.card = r → J.val.card = r →
      ∑ ω : ι, a ω k * uω ω I * uω ω J = 0 := by
    intro I J k hIr hJr
    have huI : ∀ ω : ι, uω ω I = (2 : ℝ) ^ r * vω ω I := fun ω => by
      simp only [uω]
      rw [Finset.sum_eq_single I]
      · simp [spinCoeff, hIr]
      · intro A _ hAI
        have hnot : ¬ I.val ⊆ A.val := by
          intro hsub
          apply hAI
          apply Subtype.ext
          exact (Finset.eq_of_subset_of_card_le hsub (by have := A.property; omega)).symm
        simp [spinCoeff, hnot]
      · intro h; exact absurd (Finset.mem_univ I) h
    have huJ : ∀ ω : ι, uω ω J = (2 : ℝ) ^ r * vω ω J := fun ω => by
      simp only [uω]
      rw [Finset.sum_eq_single J]
      · simp [spinCoeff, hJr]
      · intro B _ hBJ
        have hnot : ¬ J.val ⊆ B.val := by
          intro hsub
          apply hBJ
          apply Subtype.ext
          exact (Finset.eq_of_subset_of_card_le hsub (by have := B.property; omega)).symm
        simp [spinCoeff, hnot]
      · intro h; exact absurd (Finset.mem_univ J) h
    have hprod_mul : ∀ (ω : ι) (A B : Finset (Fin n)),
        (∏ i ∈ A, a ω i) * (∏ i ∈ B, a ω i) = ∏ i ∈ symmDiff A B, a ω i := by
      intro ω A B
      have h1 : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
      have h2 : B = (B \ A) ∪ (A ∩ B) := by
        rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
      have hpA : ∏ i ∈ A, a ω i = (∏ i ∈ A \ B, a ω i) * (∏ i ∈ A ∩ B, a ω i) := by
        conv_lhs => rw [h1]; exact Finset.prod_union (Finset.disjoint_sdiff_inter A B)
      have hpB : ∏ i ∈ B, a ω i = (∏ i ∈ B \ A, a ω i) * (∏ i ∈ A ∩ B, a ω i) := by
        conv_lhs => rw [h2]
        exact Finset.prod_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A)
      have hsq : (∏ i ∈ A ∩ B, a ω i) * (∏ i ∈ A ∩ B, a ω i) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ => ?_
        rcases ha_sign ω i with h | h <;> simp [h]
      rw [hpA, hpB, Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
      calc ((∏ i ∈ A \ B, a ω i) * (∏ i ∈ A ∩ B, a ω i)) *
            ((∏ i ∈ B \ A, a ω i) * (∏ i ∈ A ∩ B, a ω i))
          = ((∏ i ∈ A \ B, a ω i) * (∏ i ∈ B \ A, a ω i)) *
            ((∏ i ∈ A ∩ B, a ω i) * (∏ i ∈ A ∩ B, a ω i)) := by ring
        _ = (∏ i ∈ A \ B, a ω i) * (∏ i ∈ B \ A, a ω i) := by rw [hsq, mul_one]
    have hrew : ∀ ω : ι, a ω k * uω ω I * uω ω J =
        ((2 : ℝ) ^ r * (2 : ℝ) ^ r * w0 I * w0 J) *
          ∏ i ∈ symmDiff (symmDiff I.val J.val) {k}, a ω i := fun ω => by
      rw [huI ω, huJ ω]
      simp only [vω]
      have h1 : a ω k * ((∏ i ∈ I.val, a ω i) * (∏ i ∈ J.val, a ω i)) =
          ∏ i ∈ symmDiff (symmDiff I.val J.val) {k}, a ω i := by
        rw [hprod_mul ω I.val J.val, ← hprod_mul ω (symmDiff I.val J.val) {k}]
        simp [mul_comm]
      calc a ω k * ((2 : ℝ) ^ r * (w0 I * ∏ i ∈ I.val, a ω i)) *
            ((2 : ℝ) ^ r * (w0 J * ∏ i ∈ J.val, a ω i))
          = ((2 : ℝ) ^ r * (2 : ℝ) ^ r * w0 I * w0 J) *
            (a ω k * ((∏ i ∈ I.val, a ω i) * (∏ i ∈ J.val, a ω i))) := by ring
        _ = _ := by rw [h1]
    simp_rw [hrew, ← Finset.mul_sum]
    have hne : (symmDiff (symmDiff I.val J.val) {k}).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hbot
      have hIJ : symmDiff I.val J.val = {k} := symmDiff_eq_bot.mp hbot
      have hcard_eq : (symmDiff I.val J.val).card = 1 := by rw [hIJ]; simp
      have hcard_even : (symmDiff I.val J.val).card =
          (I.val \ J.val).card + (J.val \ I.val).card := by
        rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      have h1 := Finset.card_sdiff_add_card_inter I.val J.val
      have h2 := Finset.card_sdiff_add_card_inter J.val I.val
      rw [Finset.inter_comm] at h2
      omega
    have hcard : (symmDiff (symmDiff I.val J.val) {k}).card ≤ 2 * r + 1 := by
      have h1 : (symmDiff (symmDiff I.val J.val) {k}).card ≤
          (symmDiff I.val J.val ∪ {k}).card := Finset.card_le_card Finset.symmDiff_subset_union
      have h2 : (symmDiff I.val J.val ∪ {k}).card ≤ (symmDiff I.val J.val).card + 1 := by
        simpa using Finset.card_union_le (symmDiff I.val J.val) {k}
      have h3 : (symmDiff I.val J.val).card ≤ I.val.card + J.val.card :=
        le_trans (Finset.card_le_card Finset.symmDiff_subset_union) (Finset.card_union_le _ _)
      omega
    rw [ha_indep _ hne hcard, mul_zero]
  -- Hence the ω-sum equals the ω-sum with `localizingMatrix r (spinHalfspace (a ω) c) y0`!
  have heq_y0 :
      (∑ ω : ι, ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
        uω ω I * localizingMatrix r (AffineIneq.coneHomog (spinHalfspace (a ω) c)) y
          (liftIdx I) (liftIdx J) * uω ω J) =
      ∑ ω : ι, ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
        uω ω I * localizingMatrix r (spinHalfspace (a ω) c) y0 I J * uω ω J := by
    simp_rw [hcone_entry]
    have hloc_y0 : ∀ (ω : ι) (I J : SubsetsLe n r),
        localizingMatrix r (spinHalfspace (a ω) c) y0 I J =
        (c + ∑ k : Fin n, a ω k) * y0 (I.val ∪ J.val) -
          ∑ k : Fin n, (2 * a ω k) * y0 (I.val ∪ J.val ∪ {k}) := by
      intro ω I J
      simp [localizingMatrix, spinHalfspace]
    simp_rw [hloc_y0]
    -- Show the difference is 0 after moving ω inside (I, J, k)
    suffices hdiff :
        (∑ ω : ι, ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
          ∑ k : Fin n, uω ω I * ((2 * a ω k) *
            (y ((liftIdx I).val ∪ (liftIdx J).val ∪ {k.succ}) - y0 (I.val ∪ J.val ∪ {k}))) * uω ω J) = 0 by
      have hsub_eq :
          (∑ ω : ι, ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
            uω ω I * ((c + ∑ k : Fin n, a ω k) * y0 (I.val ∪ J.val) -
              ∑ k : Fin n, (2 * a ω k) * y ((liftIdx I).val ∪ (liftIdx J).val ∪ {k.succ})) * uω ω J) -
          (∑ ω : ι, ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
            uω ω I * ((c + ∑ k : Fin n, a ω k) * y0 (I.val ∪ J.val) -
              ∑ k : Fin n, (2 * a ω k) * y0 (I.val ∪ J.val ∪ {k})) * uω ω J) =
          -(∑ ω : ι, ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
            ∑ k : Fin n, uω ω I * ((2 * a ω k) *
              (y ((liftIdx I).val ∪ (liftIdx J).val ∪ {k.succ}) - y0 (I.val ∪ J.val ∪ {k}))) * uω ω J) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [← Finset.sum_neg_distrib]
        generalize uω ω I = xI
        generalize uω ω J = xJ
        have h1 :
            xI * ((c + ∑ k : Fin n, a ω k) * y0 (I.val ∪ J.val) -
              ∑ k : Fin n, (2 * a ω k) * y ((liftIdx I).val ∪ (liftIdx J).val ∪ {k.succ})) * xJ -
            xI * ((c + ∑ k : Fin n, a ω k) * y0 (I.val ∪ J.val) -
              ∑ k : Fin n, (2 * a ω k) * y0 (I.val ∪ J.val ∪ {k})) * xJ =
            -(xI * (∑ k : Fin n, (2 * a ω k) *
              (y ((liftIdx I).val ∪ (liftIdx J).val ∪ {k.succ}) - y0 (I.val ∪ J.val ∪ {k}))) * xJ) := by
          have hs : (∑ k : Fin n, (2 * a ω k) * y ((liftIdx I).val ∪ (liftIdx J).val ∪ {k.succ})) -
              (∑ k : Fin n, (2 * a ω k) * y0 (I.val ∪ J.val ∪ {k})) =
              ∑ k : Fin n, (2 * a ω k) *
                (y ((liftIdx I).val ∪ (liftIdx J).val ∪ {k.succ}) - y0 (I.val ∪ J.val ∪ {k})) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [← hs]
          ring
        rw [h1, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      linarith
    -- Move ω innermost
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext I; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext I; arg 2; ext J; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hlt : I.val.card < r ∨ J.val.card < r
    · -- At least one of I, J has card < r, so 0 ∈ liftIdx I ∪ liftIdx J, hence sets are equal!
      have hset : (liftIdx I).val ∪ (liftIdx J).val ∪ {k.succ} =
          insert 0 ((I.val ∪ J.val ∪ {k}).map (Fin.succEmb n)) := by
        rw [Finset.map_union, Finset.map_union, Finset.map_singleton]
        change (liftIdx I).val ∪ (liftIdx J).val ∪ {k.succ} =
          insert 0 (I.val.map (Fin.succEmb n) ∪ J.val.map (Fin.succEmb n) ∪ {k.succ})
        rcases hlt with hI | hJ
        · simp only [liftIdx, dif_pos hI]
          split_ifs <;>
            simp only [Finset.insert_union, Finset.union_insert, Finset.insert_idem]
        · simp only [liftIdx, dif_pos hJ]
          split_ifs <;>
            simp only [Finset.insert_union, Finset.union_insert, Finset.insert_idem]
      simp [y0, hset]
    · -- Both |I| = r and |J| = r: the ω-sum of a ω k * uω ω I * uω ω J vanishes!
      push_neg at hlt
      have hIr : I.val.card = r := le_antisymm I.property hlt.1
      have hJr : J.val.card = r := le_antisymm J.property hlt.2
      have hfac :
          (∑ ω : ι, uω ω I * ((2 * a ω k) *
            (y ((liftIdx I).val ∪ (liftIdx J).val ∪ {k.succ}) - y0 (I.val ∪ J.val ∪ {k}))) * uω ω J) =
          (2 * (y ((liftIdx I).val ∪ (liftIdx J).val ∪ {k.succ}) - y0 (I.val ∪ J.val ∪ {k}))) *
            (∑ ω : ι, a ω k * uω ω I * uω ω J) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [hfac, htop_zero I J k hIr hJr, mul_zero]
  rw [heq_y0] at hsum_nonneg
  -- Now evaluate the y0 sum identically to the non-cone proof!
  have heval_y0 :
      (∑ ω : ι, ∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
        uω ω I * localizingMatrix r (spinHalfspace (a ω) c) y0 I J * uω ω J) =
      (Fintype.card ι : ℝ) * (c - lam) * x 0 := by
    have hstep : ∀ ω : ι,
        (∑ I : SubsetsLe n r, ∑ J : SubsetsLe n r,
          uω ω I * localizingMatrix r (spinHalfspace (a ω) c) y0 I J * uω ω J) =
        c * (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
          vω ω A * vω ω B * spinMoment y0 (symmDiff A.val B.val)) -
        ∑ k : Fin n, a ω k * (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
          vω ω A * vω ω B * spinMoment y0 (symmDiff (symmDiff A.val B.val) {k})) :=
      fun ω => localizingMatrix_spinHalfspace_spinBasis (a ω) c y0 (vω ω)
    simp_rw [hstep, Finset.sum_sub_distrib]
    have hprod_mul : ∀ (ω : ι) (A B : Finset (Fin n)),
        (∏ i ∈ A, a ω i) * (∏ i ∈ B, a ω i) = ∏ i ∈ symmDiff A B, a ω i := by
      intro ω A B
      have h1 : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
      have h2 : B = (B \ A) ∪ (A ∩ B) := by
        rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
      have hpA : ∏ i ∈ A, a ω i = (∏ i ∈ A \ B, a ω i) * (∏ i ∈ A ∩ B, a ω i) := by
        conv_lhs => rw [h1]; exact Finset.prod_union (Finset.disjoint_sdiff_inter A B)
      have hpB : ∏ i ∈ B, a ω i = (∏ i ∈ B \ A, a ω i) * (∏ i ∈ A ∩ B, a ω i) := by
        conv_lhs => rw [h2]
        exact Finset.prod_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A)
      have hsq : (∏ i ∈ A ∩ B, a ω i) * (∏ i ∈ A ∩ B, a ω i) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ => ?_
        rcases ha_sign ω i with h | h <;> simp [h]
      rw [hpA, hpB, Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
      calc ((∏ i ∈ A \ B, a ω i) * (∏ i ∈ A ∩ B, a ω i)) *
            ((∏ i ∈ B \ A, a ω i) * (∏ i ∈ A ∩ B, a ω i))
          = ((∏ i ∈ A \ B, a ω i) * (∏ i ∈ B \ A, a ω i)) *
            ((∏ i ∈ A ∩ B, a ω i) * (∏ i ∈ A ∩ B, a ω i)) := by ring
        _ = (∏ i ∈ A \ B, a ω i) * (∏ i ∈ B \ A, a ω i) := by rw [hsq, mul_one]
    have ht1 :
        (∑ ω : ι, c * ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
          vω ω A * vω ω B * spinMoment y0 (symmDiff A.val B.val)) =
        (Fintype.card ι : ℝ) * c * x 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      conv_lhs => arg 2; arg 2; ext A; rw [Finset.sum_comm]
      have hinner : ∀ A B : SubsetsLe n r,
          (∑ ω : ι, vω ω A * vω ω B * spinMoment y0 (symmDiff A.val B.val)) =
          if A = B then (Fintype.card ι : ℝ) * w0 A ^ 2 * x 0 else 0 := by
        intro A B
        have hrew : ∀ ω : ι,
            vω ω A * vω ω B * spinMoment y0 (symmDiff A.val B.val) =
            (w0 A * w0 B * spinMoment y0 (symmDiff A.val B.val)) *
              ∏ i ∈ symmDiff A.val B.val, a ω i := fun ω => by
          simp only [vω]; rw [← hprod_mul ω A.val B.val]; ring
        simp_rw [hrew, ← Finset.mul_sum]
        by_cases hAB : A = B
        · subst hAB
          rw [if_pos rfl, symmDiff_self]
          simp [spinMoment, spinCoeff, hy0_empty]
          ring
        · rw [if_neg hAB]
          have hne : (symmDiff A.val B.val).Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr (fun h => hAB (Subtype.ext (symmDiff_eq_bot.mp h)))
          have hcard : (symmDiff A.val B.val).card ≤ 2 * r + 1 := by
            have h1 := Finset.card_le_card (Finset.symmDiff_subset_union (s := A.val) (t := B.val))
            have h2 := Finset.card_union_le A.val B.val
            have := A.property; have := B.property; omega
          rw [ha_indep _ hne hcard, mul_zero]
      simp_rw [hinner]
      have hdiag : (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
          if A = B then (Fintype.card ι : ℝ) * w0 A ^ 2 * x 0 else 0) =
          (Fintype.card ι : ℝ) * (∑ A : SubsetsLe n r, w0 A ^ 2) * x 0 := by
        calc (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
              if A = B then (Fintype.card ι : ℝ) * w0 A ^ 2 * x 0 else 0)
            = ∑ A : SubsetsLe n r, (Fintype.card ι : ℝ) * w0 A ^ 2 * x 0 :=
                Finset.sum_congr rfl fun A _ => by simp
          _ = (Fintype.card ι : ℝ) * (∑ A : SubsetsLe n r, w0 A ^ 2) * x 0 := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hdiag, hw_norm]; ring
    have ht2 :
        (∑ ω : ι, ∑ k : Fin n, a ω k * ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
          vω ω A * vω ω B * spinMoment y0 (symmDiff (symmDiff A.val B.val) {k})) =
        (Fintype.card ι : ℝ) * lam * x 0 := by
      conv_lhs =>
        arg 2; ext ω; arg 2; ext k
        rw [Finset.mul_sum]
        arg 2; ext A; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ k : Fin n, ∑ ω : ι, ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
            a ω k * (vω ω A * vω ω B * spinMoment y0 (symmDiff (symmDiff A.val B.val) {k}))
          = ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, ∑ k : Fin n, ∑ ω : ι,
              (w0 A * w0 B * spinMoment y0 (symmDiff (symmDiff A.val B.val) {k})) *
                ∏ i ∈ symmDiff (symmDiff A.val B.val) {k}, a ω i := by
              conv_lhs =>
                arg 2; ext k; rw [Finset.sum_comm]
                arg 2; ext A; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun B _ => ?_
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω _ => ?_
              simp only [vω]
              have h1 : a ω k * ((∏ i ∈ A.val, a ω i) * (∏ i ∈ B.val, a ω i)) =
                  ∏ i ∈ symmDiff (symmDiff A.val B.val) {k}, a ω i := by
                rw [hprod_mul ω A.val B.val, ← hprod_mul ω (symmDiff A.val B.val) {k}]
                simp [mul_comm]
              calc a ω k * ((w0 A * ∏ i ∈ A.val, a ω i) * (w0 B * ∏ i ∈ B.val, a ω i) *
                    spinMoment y0 (symmDiff (symmDiff A.val B.val) {k}))
                  = (w0 A * w0 B * spinMoment y0 (symmDiff (symmDiff A.val B.val) {k})) *
                    (a ω k * ((∏ i ∈ A.val, a ω i) * (∏ i ∈ B.val, a ω i))) := by ring
                _ = _ := by rw [h1]
        _ = ∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r, ∑ k : Fin n,
              if symmDiff A.val B.val = {k} then (Fintype.card ι : ℝ) * w0 A * w0 B * x 0 else 0 := by
              refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
                Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.mul_sum]
              by_cases hk : symmDiff A.val B.val = {k}
              · rw [if_pos hk, hk, symmDiff_self]
                simp [spinMoment, spinCoeff, hy0_empty]
                ring
              · rw [if_neg hk]
                have hne : (symmDiff (symmDiff A.val B.val) {k}).Nonempty :=
                  Finset.nonempty_iff_ne_empty.mpr (fun h => hk (symmDiff_eq_bot.mp h))
                have hcard : (symmDiff (symmDiff A.val B.val) {k}).card ≤ 2 * r + 1 := by
                  have h1 := Finset.card_le_card
                    (Finset.symmDiff_subset_union (s := symmDiff A.val B.val) (t := {k}))
                  have h2 : (symmDiff A.val B.val ∪ {k}).card ≤ (symmDiff A.val B.val).card + 1 := by
                    simpa using Finset.card_union_le (symmDiff A.val B.val) {k}
                  have h3 := le_trans
                    (Finset.card_le_card (Finset.symmDiff_subset_union (s := A.val) (t := B.val)))
                    (Finset.card_union_le A.val B.val)
                  have := A.property; have := B.property; omega
                rw [ha_indep _ hne hcard, mul_zero]
        _ = (Fintype.card ι : ℝ) *
              (∑ A : SubsetsLe n r, ∑ B : SubsetsLe n r,
                w0 A * weightedCubeAdj n r (fun _ => 1) A B * w0 B) * x 0 := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun B _ => ?_
              simp only [weightedCubeAdj]
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        _ = (Fintype.card ι : ℝ) * lam * x 0 := by rw [hw_quad]
    rw [ht1, ht2]
    ring
  rw [heval_y0] at hsum_nonneg
  -- Extract x ∈ P.coneLift.polytope from lasSet_antitone + thm_las_zero_proved
  have hx_poly : x ∈ P.coneLift.polytope := by
    have h0 := lasSet_antitone P.coneLift (Nat.zero_le r) ⟨y, hy0, hy1, by assumption, hloc, by assumption⟩
    exact (thm_las_zero_proved P.coneLift).1 ▸ h0
  have hx0_nonneg : 0 ≤ x 0 := (hx_poly.1 0).1
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hneg : (Fintype.card ι : ℝ) * (c - lam) < 0 :=
    mul_neg_of_pos_of_neg hcard_pos (by linarith)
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

/-- Full sign space `Fin n → Bool` is `k`-wise independent for every `k`. -/
lemma fullSign_indep (n : ℕ) (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∑ s : Fin n → Bool, ∏ i ∈ S, (if s i then (1 : ℝ) else -1) = 0 := by
  rcases hS with ⟨i₀, hi₀⟩
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun s => Function.update s i₀ (!s i₀)
      invFun := fun s => Function.update s i₀ (!s i₀)
      left_inv := fun s => by ext j; by_cases hj : j = i₀ <;> simp [hj]
      right_inv := fun s => by ext j; by_cases hj : j = i₀ <;> simp [hj] }
  have hshift :
      (∑ s : Fin n → Bool, ∏ i ∈ S, if s i then (1 : ℝ) else -1) =
      ∑ s : Fin n → Bool, ∏ i ∈ S, if flip s i then (1 : ℝ) else -1 :=
    Fintype.sum_equiv flip.symm _ _ (fun s => by simp)
  have hneg : ∀ s : Fin n → Bool,
      (∏ i ∈ S, if flip s i then (1 : ℝ) else -1) =
      -(∏ i ∈ S, if s i then (1 : ℝ) else -1) := by
    intro s
    rw [← Finset.mul_prod_erase S _ hi₀, ← Finset.mul_prod_erase S _ hi₀]
    have hrest : (∏ i ∈ S.erase i₀, if flip s i then (1 : ℝ) else -1) =
        ∏ i ∈ S.erase i₀, if s i then (1 : ℝ) else -1 := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [flip, Function.update_of_ne hne]
    rw [hrest]
    simp only [flip, Equiv.coe_fn_mk, Function.update_self]
    cases s i₀ <;> simp
  simp_rw [hneg, Finset.sum_neg_distrib] at hshift
  linarith

/-- Any polytope defined by `spinHalfspace a c` with `a ∈ {-1, +1}^n` contains `W₀(c)`. -/
lemma W0_subset_of_spinHalfspaces {n c : ℕ} (P : Relaxation01 n)
    (heqs : P.eqs = [])
    (hineq : ∀ g ∈ P.ineqs, ∃ a : Fin n → ℝ,
      (∀ i, a i = 1 ∨ a i = -1) ∧ g = spinHalfspace a (c : ℝ)) :
    W0 n c ⊆ P.polytope := by
  intro w hw
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases hw.1 i with h | h | h <;> rw [h] <;> constructor <;> norm_num
  · intro g hg
    rcases hineq g hg with ⟨a, ha, rfl⟩
    rw [eval_spinHalfspace]
    have hsum_le : (∑ i : Fin n, a i * (2 * w i - 1)) ≤ (c : ℝ) := by
      let F := Finset.univ.filter fun i : Fin n => w i = 0 ∨ w i = 1
      have hsplit : (∑ i : Fin n, a i * (2 * w i - 1)) = ∑ i ∈ F, a i * (2 * w i - 1) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i _ hnot
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        rcases hw.1 i with h | h | h
        · exact absurd h hnot.1
        · rw [h]; ring
        · exact absurd h hnot.2
      rw [hsplit]
      calc ∑ i ∈ F, a i * (2 * w i - 1)
          ≤ ∑ _i ∈ F, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rcases ha i with ha' | ha' <;> rcases hw.1 i with hw' | hw' | hw' <;>
              rw [ha', hw'] <;> norm_num
        _ = (F.card : ℝ) := by simp
        _ ≤ (c : ℝ) := by exact_mod_cast hw.2
    linarith
  · simp [heqs]

end Hierarchies.Proofs

