-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.KohnNirenberg.K2Coords

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The weak `∂̄` equations against test vectors and test 2-forms; `∂̄*` on `(0,1)`-forms
(blueprint K2.1(iii),(iv))

* `k2_isDbar_zero_iff_testVec`: `∂̄w = F` iff `F` vanishes off `D` and
 `∑_k ∫ F_k Ψ_k = −∫ w ∑_k ∂Ψ_k/∂z̄_k` for every vector `Ψ` of test functions on `D`.
* `k2_isDbar_one_iff_testForm`: `∂̄u = ζ` iff `ζ` vanishes off `D` and
 `½ ∑_{j,k} ∫ ζ_{jk} Θ_{jk} = −∑_k ∫ u_k ∑_j ∂Θ_{jk}/∂z̄_j` for every antisymmetric family `Θ` of
 test functions on `D`; `k2_half_pairing_eq_sum_lt` rewrites the left side as `∑_{j<k}`.
* `k2_isDbarStar_one_iff`: `IsDbarStar` for a `(0,1)`-form, unfolded in components.
* `IsDbarStar.k2_integral_testFn`: if `∂̄*u = g` then `∫ g φ = ∑_k ∫ u_k ∂φ/∂z_k` for every test
 function `φ` on `D` (i.e. `g = −∑_k ∂u_k/∂z_k` in the sense of distributions on `D`).
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

variable {n : ℕ}

/-! ### Small facts on Wirtinger derivatives -/

lemma k2_dbarPartial_zero (j : Fin n) (x : Cn n) : dbarPartial j (0 : Cn n → ℂ) x = 0 := by
  simp [dbarPartial, fderiv_zero]

lemma k2_dbarPartial_neg (j : Fin n) (φ : Cn n → ℂ) (x : Cn n) :
    dbarPartial j (-φ) x = -dbarPartial j φ x := by
  simp only [dbarPartial, fderiv_neg, _root_.neg_apply]
  ring

lemma k2_integrable_l2Fn_mul_test {D : Set (Cn n)} (f : L2Fn n) {φ : Cn n → ℂ}
    (hφ : IsTestFn D φ) : Integrable (fun x => (f : Cn n → ℂ) x * φ x) volume :=
  integrable_l2Fn_mul_compactSupport f hφ.1.continuous hφ.2.1

/-! ### Degree 0 against test vectors -/

/-- **K2.1(iii), degree 0**: `IsDbar D w F` iff `F` vanishes off `D` and
`(F, Ψ) = −(w, div̄ Ψ)` for every vector `Ψ = (Ψ_k)` of test functions on `D`. -/
theorem k2_isDbar_zero_iff_testVec {D : Set (Cn n)} {w : L2Form n 0} {F : L2Form n 1} :
    IsDbar D w F ↔ SupportedIn D F ∧ ∀ Ψ : Fin n → Cn n → ℂ, (∀ k, IsTestFn D (Ψ k)) →
      (∑ k, (∫ x, ((F.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * Ψ k x)) =
        -∫ x, ((w.ofLp default : L2Fn n) : Cn n → ℂ) x * ∑ k, dbarPartial k (Ψ k) x := by
  rw [k2_isDbar_zero_iff]
  constructor
  · rintro ⟨hF, h⟩
    refine ⟨hF, fun Ψ hΨ => ?_⟩
    rw [Finset.sum_congr rfl fun k _ => h k (Ψ k) (hΨ k), Finset.sum_neg_distrib,
      ← integral_finsetSum _ fun k _ =>
        k2_integrable_l2Fn_mul_test (w.ofLp default) ((hΨ k).dbarPartial k)]
    simp_rw [Finset.mul_sum]
  · rintro ⟨hF, h⟩
    refine ⟨hF, fun k φ hφ => ?_⟩
    set Ψ : Fin n → Cn n → ℂ := fun k' => if k' = k then φ else 0 with hΨdef
    have hΨ : ∀ k', IsTestFn D (Ψ k') := by
      intro k'
      by_cases hk : k' = k
      · simp only [Ψ, hk, if_true]; exact hφ
      · simp only [Ψ, hk, if_false]; exact isTestFn_zero D
    have key := h Ψ hΨ
    have hL : (∑ k', (∫ x, ((F.ofLp (singleIdx k') : L2Fn n) : Cn n → ℂ) x * Ψ k' x)) =
        ∫ x, ((F.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * φ x := by
      rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ψ, hb]) (by simp)]
      simp [Ψ]
    have hR : ∀ x, (∑ k', dbarPartial k' (Ψ k') x) = dbarPartial k φ x := by
      intro x
      rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ψ, hb, k2_dbarPartial_zero])
        (by simp)]
      simp [Ψ]
    rw [hL] at key
    simp_rw [hR] at key
    exact key

/-- Degree 0, implication form: `IsDbar D w F → (F, Ψ) = −(w, div̄ Ψ)`. -/
theorem IsDbar.k2_testVec {D : Set (Cn n)} {w : L2Form n 0} {F : L2Form n 1}
    (h : IsDbar D w F) (Ψ : Fin n → Cn n → ℂ) (hΨ : ∀ k, IsTestFn D (Ψ k)) :
    (∑ k, (∫ x, ((F.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * Ψ k x)) =
      -∫ x, ((w.ofLp default : L2Fn n) : Cn n → ℂ) x * ∑ k, dbarPartial k (Ψ k) x :=
  (k2_isDbar_zero_iff_testVec.mp h).2 Ψ hΨ

/-! ### Degree 1 against antisymmetric test 2-forms -/

/-- For antisymmetric `Θ`, `½ ∑_{j,k} ∫ ζ_{jk} Θ_{jk} = ∑_{j<k} ∫ ζ_{jk} Θ_{jk}` (the bilinear
pairing `(ζ, Θ)` of the blueprint). -/
lemma k2_half_pairing_eq_sum_lt (ζ : L2Form n 2) (Θ : Fin n → Fin n → Cn n → ℂ)
    (hΘ : ∀ j k, Θ k j = -Θ j k) :
    (1 / 2 : ℂ) * ∑ j, ∑ k, (∫ x, ((k2Coeff2 ζ j k : L2Fn n) : Cn n → ℂ) x * Θ j k x) =
      ∑ j, ∑ k, if j < k then
        (∫ x, ((k2Coeff2 ζ j k : L2Fn n) : Cn n → ℂ) x * Θ j k x) else 0 := by
  rw [k2_sum_sum_symm_eq_two_mul (fun j k =>
      ∫ x, ((k2Coeff2 ζ j k : L2Fn n) : Cn n → ℂ) x * Θ j k x) (fun j k => ?_)
      (fun j => by simp only [k2Coeff2_self, integral_zero_l2Fn_mul])]
  · ring
  · show (∫ x, ((k2Coeff2 ζ k j : L2Fn n) : Cn n → ℂ) x * Θ k j x) =
      ∫ x, ((k2Coeff2 ζ j k : L2Fn n) : Cn n → ℂ) x * Θ j k x
    rw [k2Coeff2_swap, hΘ j k]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (k2Coeff2 ζ j k)] with x hx
    rw [hx]
    simp

/-- **K2.1(iii), degree 1**: `IsDbar D u ζ` iff `ζ` vanishes off `D` and
`½ ∑_{j,k} ∫ ζ_{jk} Θ_{jk} = −∑_k ∫ u_k ∑_j ∂Θ_{jk}/∂z̄_j` for every antisymmetric family
`Θ` of test functions on `D` (i.e. `(ζ, Θ) = −(u, ϑ̄Θ)` with `(ϑ̄Θ)_k = ∑_j ∂̄_j Θ_{jk}`). -/
theorem k2_isDbar_one_iff_testForm {D : Set (Cn n)} {u : L2Form n 1} {ζ : L2Form n 2} :
    IsDbar D u ζ ↔ SupportedIn D ζ ∧ ∀ Θ : Fin n → Fin n → Cn n → ℂ,
      (∀ j k, IsTestFn D (Θ j k)) → (∀ j k, Θ k j = -Θ j k) →
      ((1 / 2 : ℂ) * ∑ j, ∑ k, (∫ x, ((k2Coeff2 ζ j k : L2Fn n) : Cn n → ℂ) x * Θ j k x)) =
        -∑ k, (∫ x, ((u.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x *
          ∑ j, dbarPartial j (Θ j k) x) := by
  constructor
  · intro hd
    refine ⟨hd.1, fun Θ hΘt hΘ => ?_⟩
    have h := (k2_isDbar_one_iff.mp hd).2
    set A : Fin n → Fin n → ℂ := fun j k =>
      ∫ x, ((u.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * dbarPartial j (Θ j k) x with hA
    have hB : ∀ j k, (∫ x, ((u.ofLp (singleIdx j) : L2Fn n) : Cn n → ℂ) x *
        dbarPartial k (Θ j k) x) = -A k j := by
      intro j k
      simp only [A, hΘ j k]
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [k2_dbarPartial_neg]
      ring
    have hsum : ∑ j, ∑ k, (∫ x, ((k2Coeff2 ζ j k : L2Fn n) : Cn n → ℂ) x * Θ j k x) =
        ∑ j, ∑ k, (-A j k + -A k j) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [h j k (Θ j k) (hΘt j k), hB]
    have hswap : ∑ j, ∑ k, A k j = ∑ j, ∑ k, A j k := Finset.sum_comm
    rw [hsum]
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, hswap]
    have hA' : ∑ j, ∑ k, A j k = ∑ k, (∫ x, ((u.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x *
        ∑ j, dbarPartial j (Θ j k) x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [A]
      rw [← integral_finsetSum _ fun j _ =>
        k2_integrable_l2Fn_mul_test _ ((hΘt j k).dbarPartial j)]
      simp_rw [Finset.mul_sum]
    rw [hA']
    ring
  · rintro ⟨hζ, h⟩
    rw [k2_isDbar_one_iff_lt]
    refine ⟨hζ, fun j k hjk φ hφ => ?_⟩
    have hne : j ≠ k := hjk.ne
    have hne' : k ≠ j := hjk.ne'
    set Θ : Fin n → Fin n → Cn n → ℂ := fun a b =>
      if a = j ∧ b = k then φ else if a = k ∧ b = j then -φ else 0 with hΘdef
    have hΘt : ∀ a b, IsTestFn D (Θ a b) := by
      intro a b
      simp only [Θ]
      split_ifs
      · exact hφ
      · have := hφ.smul (-1 : ℂ)
        rwa [neg_one_smul] at this
      · exact isTestFn_zero D
    have hΘ : ∀ a b, Θ b a = -Θ a b := by
      intro a b
      simp only [Θ]
      by_cases h1 : a = j ∧ b = k
      · obtain ⟨rfl, rfl⟩ := h1
        simp [hne']
      · by_cases h2 : a = k ∧ b = j
        · obtain ⟨rfl, rfl⟩ := h2
          simp [hne']
        · rw [if_neg h1, if_neg h2, if_neg (fun h => h2 ⟨h.2, h.1⟩),
            if_neg (fun h => h1 ⟨h.2, h.1⟩), neg_zero]
    have key := h Θ hΘt hΘ
    rw [k2_half_pairing_eq_sum_lt ζ Θ hΘ] at key
    -- left side: only `(j, k)` survives
    have hzero : ∀ a b, a < b → ¬(a = j ∧ b = k) → Θ a b = 0 := by
      intro a b hab h1
      simp only [Θ, if_neg h1]
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact absurd (hab.trans hjk) (lt_irrefl _)
    have hL : (∑ a, ∑ b, if a < b then
        (∫ x, ((k2Coeff2 ζ a b : L2Fn n) : Cn n → ℂ) x * Θ a b x) else 0) =
        ∫ x, ((ζ.ofLp (k2PairIdx hne) : L2Fn n) : Cn n → ℂ) x * φ x := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · rw [if_pos hjk, k2Coeff2_of_lt ζ hjk]
          simp [Θ]
        · intro b _ hb
          split_ifs with hjb
          · rw [hzero j b hjb (fun h => hb h.2)]
            simp
          · rfl
        · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with hab
        · rw [hzero a b hab (fun h => ha h.1)]
          simp
        · rfl
      · simp
    -- right side: only `k` (from `Θ_{jk}`) and `j` (from `Θ_{kj}`) survive
    have hcolk : ∀ x, (∑ a, dbarPartial a (Θ a k) x) = dbarPartial j φ x := by
      intro x
      rw [Finset.sum_eq_single j]
      · simp [Θ]
      · intro a _ ha
        have : Θ a k = 0 := by simp [Θ, ha, hne']
        rw [this, k2_dbarPartial_zero]
      · simp
    have hcolj : ∀ x, (∑ a, dbarPartial a (Θ a j) x) = -dbarPartial k φ x := by
      intro x
      rw [Finset.sum_eq_single k]
      · have : Θ k j = -φ := by simp [Θ, hne']
        rw [this, k2_dbarPartial_neg]
      · intro a _ ha
        have : Θ a j = 0 := by simp [Θ, ha, hne]
        rw [this, k2_dbarPartial_zero]
      · simp
    have hcol0 : ∀ b x, b ≠ k → b ≠ j → (∑ a, dbarPartial a (Θ a b) x) = 0 := by
      intro b x hbk hbj
      refine Finset.sum_eq_zero fun a _ => ?_
      have : Θ a b = 0 := by simp [Θ, hbk, hbj]
      rw [this, k2_dbarPartial_zero]
    have hR : (∑ b, (∫ x, ((u.ofLp (singleIdx b) : L2Fn n) : Cn n → ℂ) x *
        ∑ a, dbarPartial a (Θ a b) x)) =
        (∫ x, ((u.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * dbarPartial j φ x) -
          (∫ x, ((u.ofLp (singleIdx j) : L2Fn n) : Cn n → ℂ) x * dbarPartial k φ x) := by
      rw [Fintype.sum_eq_add k j hne' fun b hb => ?_]
      · simp_rw [hcolk, hcolj, mul_neg, integral_neg]
        ring
      · simp_rw [hcol0 b _ hb.1 hb.2, mul_zero, integral_zero]
    rw [hL, hR] at key
    rw [key]
    ring

/-- Degree 1, implication form: `IsDbar D u ζ → (ζ, Θ) = −(u, ϑ̄Θ)` for antisymmetric test `Θ`. -/
theorem IsDbar.k2_testForm {D : Set (Cn n)} {u : L2Form n 1} {ζ : L2Form n 2}
    (h : IsDbar D u ζ) (Θ : Fin n → Fin n → Cn n → ℂ) (hΘt : ∀ j k, IsTestFn D (Θ j k))
    (hΘ : ∀ j k, Θ k j = -Θ j k) :
    ((1 / 2 : ℂ) * ∑ j, ∑ k, (∫ x, ((k2Coeff2 ζ j k : L2Fn n) : Cn n → ℂ) x * Θ j k x)) =
      -∑ k, (∫ x, ((u.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x *
        ∑ j, dbarPartial j (Θ j k) x) :=
  (k2_isDbar_one_iff_testForm.mp h).2 Θ hΘt hΘ

/-! ### `∂̄*` on `(0,1)`-forms -/

/-- **`IsDbarStar` in components** (degree 1 → 0): `∂̄*u = g` iff `g` vanishes off `D` and
`∑_k ⟪F_k, u_k⟫ = ⟪w, g⟫` for all `w` vanishing off `D` and all `F` with `∂̄w = F` on `D`. This
is the form used to *prove* membership in `Dom ∂̄*`. -/
theorem k2_isDbarStar_one_iff {D : Set (Cn n)} {u : L2Form n 1} {g : L2Form n 0} :
    IsDbarStar D u g ↔ SupportedIn D g ∧ ∀ (w : L2Form n 0) (F : L2Form n 1),
      SupportedIn D w → IsDbar D w F →
        (∑ k, ⟪F.ofLp (singleIdx k), u.ofLp (singleIdx k)⟫_ℂ) =
          ⟪w.ofLp default, g.ofLp default⟫_ℂ := by
  unfold IsDbarStar
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun w F hw hd => ?_⟩
    rw [← k2_inner_one, ← k2_inner_zero]
    exact h w F hw hd
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun w F hw hd => ?_⟩
    rw [k2_inner_one, k2_inner_zero]
    exact h w F hw hd

lemma k2_inner_testFnToL2_left {ψ : Cn n → ℂ} (hc : Continuous ψ) (hcs : HasCompactSupport ψ)
    (f : L2Fn n) :
    ⟪testFnToL2 hc hcs, f⟫_ℂ = ∫ x, starRingEnd ℂ (ψ x) * (f : Cn n → ℂ) x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testFnToL2 hc hcs] with x hx
  rw [hx, RCLike.inner_apply']

lemma k2_classicalDbarCoeff_single (v : MultiIdx n 0 → Cn n → ℂ) (k : Fin n) (x : Cn n) :
    classicalDbarCoeff v (singleIdx k) x = dbarPartial k (v default) x := by
  unfold classicalDbarCoeff
  rw [k2_sum_attach_erase (singleIdx k) (fun i K => wedgeSign (singleIdx k).1 i *
    dbarPartial i (v K) x)]
  change ∑ i ∈ ({k} : Finset (Fin n)), _ = _
  rw [Finset.sum_singleton, dif_pos (show k ∈ (singleIdx k).1 from Finset.mem_singleton_self k),
    k2_erase_single]
  have e : wedgeSign (singleIdx k).1 k = 1 := k2_wedgeSign_single k
  rw [e, one_mul]

/-- **K2.1(iv), distributional form**: if `∂̄*u = g` on `D` (`u` a `(0,1)`-form, `g` a function),
then `∫ g φ = ∑_k ∫ u_k ∂φ/∂z_k` for every test function `φ` on `D`; i.e.
`g = −∑_k ∂u_k/∂z_k` in `𝒟'(D)`. (Tested with `w = φ̄` and `∂̄w = (∂̄_k φ̄)_k`, using
`conj (∂̄_k φ̄) = ∂_k φ`.) -/
theorem IsDbarStar.k2_integral_testFn {D : Set (Cn n)} {u : L2Form n 1} {g : L2Form n 0}
    (h : IsDbarStar D u g) {φ : Cn n → ℂ} (hφ : IsTestFn D φ) :
    (∫ x, ((g.ofLp default : L2Fn n) : Cn n → ℂ) x * φ x) =
      ∑ k, (∫ x, ((u.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * dPartial k φ x) := by
  set v : MultiIdx n 0 → Cn n → ℂ := fun _ x => starRingEnd ℂ (φ x) with hvdef
  have hv : ∀ I, IsTestFn D (v I) := fun _ => k3_isTestFn_conj hφ
  have key := (k2_isDbarStar_one_iff.mp h).2 _ _ (supportedIn_testFormToL2 v hv)
    (isDbar_testForm v hv)
  simp only [testFormToL2_ofLp, k2_inner_testFnToL2_left] at key
  have hdiff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hL : ∀ k x, starRingEnd ℂ (classicalDbarCoeff v (singleIdx k) x) = dPartial k φ x := by
    intro k x
    rw [k2_classicalDbarCoeff_single]
    simp only [v]
    rw [k3_dbarPartial_conj k (hdiff x), Complex.conj_conj]
  simp only [hL, v, Complex.conj_conj] at key
  have e1 : (∫ x, ((g.ofLp default : L2Fn n) : Cn n → ℂ) x * φ x) =
      ∫ x, φ x * ((g.ofLp default : L2Fn n) : Cn n → ℂ) x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  rw [e1, ← key]
  refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
  exact Filter.Eventually.of_forall fun x => mul_comm _ _

end CConvexGromov.Standard.KohnNirenberg
