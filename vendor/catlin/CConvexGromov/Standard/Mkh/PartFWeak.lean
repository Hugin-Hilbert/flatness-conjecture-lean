-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.PartFL2
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Part F: weak derivatives in `L²` (plan of 13 November 2026, Lemma `lem:R-weak-deriv`)

API for `HasWeakDeriv w v g` (`v, g ∈ L²(E)`, `∫ v D_w θ = -∫ g θ` for all `θ ∈ C_c^∞(E)`):
uniqueness, linearity in `v` and in `w`, existence from a bound (Riesz), closedness under `L²`
limits, product rule, conjugation, translation, locality, and the classical derivative of a `C¹`
function with compact support. The node `lem_18_23_23` collects these.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem HasWeakDeriv.memLp_left {w : E} {v g : E → ℂ} (h : HasWeakDeriv w v g) :
    MemLp v 2 volume := h.1

theorem HasWeakDeriv.memLp_right {w : E} {v g : E → ℂ} (h : HasWeakDeriv w v g) :
    MemLp g 2 volume := h.2.1

/-! ### Test functions -/

/-- A continuous function with compact support is in `L²`. -/
theorem memLp_two_of_continuous_hasCompactSupport {θ : E → ℂ} (hθ : Continuous θ)
    (hc : HasCompactSupport θ) : MemLp θ 2 volume :=
  hθ.memLp_of_hasCompactSupport hc

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_fderiv_apply_of_contDiff {θ : E → ℂ} (hθ : ContDiff ℝ 1 θ) (w : E) :
    Continuous (fun y => fderiv ℝ θ y w) :=
  (hθ.continuous_fderiv one_ne_zero).clm_apply continuous_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_fderiv_apply {θ : E → ℂ} (hc : HasCompactSupport θ) (w : E) :
    HasCompactSupport (fun y => fderiv ℝ θ y w) :=
  hc.fderiv_apply ℝ w

/-- The directional derivative of a `C¹` function with compact support is in `L²`. -/
theorem memLp_fderiv_apply {θ : E → ℂ} (hθ : ContDiff ℝ 1 θ) (hc : HasCompactSupport θ)
    (w : E) : MemLp (fun y => fderiv ℝ θ y w) 2 volume :=
  memLp_two_of_continuous_hasCompactSupport (continuous_fderiv_apply_of_contDiff hθ w)
    (hasCompactSupport_fderiv_apply hc w)

private theorem one_le_top_infty : (1 : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast le_top

private theorem int_mul {f g : E → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun y => f y * g y) volume := hf.integrable_mul hg

/-! ### Uniqueness, congruence, linearity -/

/-- A weak derivative is unique up to a null set. -/
theorem HasWeakDeriv.ae_unique {w : E} {v g g' : E → ℂ} (h : HasWeakDeriv w v g)
    (h' : HasWeakDeriv w v g') : g =ᵐ[volume] g' := by
  have hloc : LocallyIntegrable (fun y => g y - g' y) volume :=
    (h.2.1.sub h'.2.1).locallyIntegrable (by norm_num)
  have key : ∀ᵐ y ∂(volume : Measure E), g y - g' y = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro ρ hρ hρc
    have hθ : ContDiff ℝ ∞ (fun y => (ρ y : ℂ)) := Complex.ofRealCLM.contDiff.comp hρ
    have hθc : HasCompactSupport (fun y => (ρ y : ℂ)) := hρc.comp_left Complex.ofReal_zero
    have hθ2 : MemLp (fun y => (ρ y : ℂ)) 2 volume :=
      memLp_two_of_continuous_hasCompactSupport hθ.continuous hθc
    have e1 := h.2.2 _ hθ hθc
    have e2 := h'.2.2 _ hθ hθc
    have e3 : ∫ y, g y * (ρ y : ℂ) = ∫ y, g' y * (ρ y : ℂ) := by
      rw [← neg_inj, ← e1, ← e2]
    have e4 : ∫ y, ρ y • (g y - g' y) = (∫ y, g y * (ρ y : ℂ)) - ∫ y, g' y * (ρ y : ℂ) := by
      rw [← integral_sub (int_mul h.2.1 hθ2) (int_mul h'.2.1 hθ2)]
      congr 1; funext y; rw [Complex.real_smul]; ring
    rw [e4, e3, sub_self]
  filter_upwards [key] with y hy using sub_eq_zero.1 hy

theorem HasWeakDeriv.congr_ae {w : E} {v v' g g' : E → ℂ} (h : HasWeakDeriv w v g)
    (hv : v =ᵐ[volume] v') (hg : g =ᵐ[volume] g') : HasWeakDeriv w v' g' := by
  refine ⟨h.1.ae_eq hv, h.2.1.ae_eq hg, fun θ hθ hθc => ?_⟩
  have e1 : ∫ y, v' y * fderiv ℝ θ y w = ∫ y, v y * fderiv ℝ θ y w :=
    integral_congr_ae (by filter_upwards [hv] with y hy; rw [hy])
  have e2 : ∫ y, g' y * θ y = ∫ y, g y * θ y :=
    integral_congr_ae (by filter_upwards [hg] with y hy; rw [hy])
  rw [e1, e2]; exact h.2.2 θ hθ hθc

theorem hasWeakDeriv_zero (w : E) : HasWeakDeriv w (fun _ : E => (0 : ℂ)) (fun _ => 0) := by
  refine ⟨MemLp.zero, MemLp.zero, fun θ _ _ => ?_⟩
  simp

theorem HasWeakDeriv.add {w : E} {v₁ v₂ g₁ g₂ : E → ℂ} (h₁ : HasWeakDeriv w v₁ g₁)
    (h₂ : HasWeakDeriv w v₂ g₂) :
    HasWeakDeriv w (fun y => v₁ y + v₂ y) (fun y => g₁ y + g₂ y) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun θ hθ hθc => ?_⟩
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le one_le_top_infty
  have hD := memLp_fderiv_apply hθ1 hθc w
  have hθ2 := memLp_two_of_continuous_hasCompactSupport hθ.continuous hθc
  simp_rw [add_mul]
  rw [integral_add (int_mul h₁.1 hD) (int_mul h₂.1 hD),
    integral_add (int_mul h₁.2.1 hθ2) (int_mul h₂.2.1 hθ2), h₁.2.2 θ hθ hθc, h₂.2.2 θ hθ hθc]
  ring

theorem HasWeakDeriv.const_mul {w : E} {v g : E → ℂ} (c : ℂ) (h : HasWeakDeriv w v g) :
    HasWeakDeriv w (fun y => c * v y) (fun y => c * g y) := by
  refine ⟨h.1.const_mul c, h.2.1.const_mul c, fun θ hθ hθc => ?_⟩
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_const_mul, h.2.2 θ hθ hθc]
  ring

theorem HasWeakDeriv.neg {w : E} {v g : E → ℂ} (h : HasWeakDeriv w v g) :
    HasWeakDeriv w (fun y => -v y) (fun y => -g y) := by
  have := h.const_mul (-1)
  simpa using this

theorem HasWeakDeriv.sub {w : E} {v₁ v₂ g₁ g₂ : E → ℂ} (h₁ : HasWeakDeriv w v₁ g₁)
    (h₂ : HasWeakDeriv w v₂ g₂) :
    HasWeakDeriv w (fun y => v₁ y - v₂ y) (fun y => g₁ y - g₂ y) := by
  have := h₁.add h₂.neg
  simpa [sub_eq_add_neg] using this

theorem HasWeakDeriv.sum {ι : Type*} (s : Finset ι) {w : E} {v g : ι → E → ℂ}
    (h : ∀ i ∈ s, HasWeakDeriv w (v i) (g i)) :
    HasWeakDeriv w (fun y => ∑ i ∈ s, v i y) (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeakDeriv_zero w
  | insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using h1

/-- Additivity in the direction. -/
theorem HasWeakDeriv.add_dir {w w' : E} {v g g' : E → ℂ} (h : HasWeakDeriv w v g)
    (h' : HasWeakDeriv w' v g') : HasWeakDeriv (w + w') v (fun y => g y + g' y) := by
  refine ⟨h.1, h.2.1.add h'.2.1, fun θ hθ hθc => ?_⟩
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le one_le_top_infty
  have hθ2 := memLp_two_of_continuous_hasCompactSupport hθ.continuous hθc
  simp_rw [map_add, mul_add, add_mul]
  rw [integral_add (int_mul h.1 (memLp_fderiv_apply hθ1 hθc w))
      (int_mul h.1 (memLp_fderiv_apply hθ1 hθc w')),
    integral_add (int_mul h.2.1 hθ2) (int_mul h'.2.1 hθ2), h.2.2 θ hθ hθc, h'.2.2 θ hθ hθc]
  ring

/-- Homogeneity in the direction. -/
theorem HasWeakDeriv.smul_dir {w : E} {v g : E → ℂ} (c : ℝ) (h : HasWeakDeriv w v g) :
    HasWeakDeriv (c • w) v (fun y => (c : ℂ) * g y) := by
  refine ⟨h.1, h.2.1.const_mul _, fun θ hθ hθc => ?_⟩
  have e1 : ∀ y, v y * fderiv ℝ θ y (c • w) = (c : ℂ) * (v y * fderiv ℝ θ y w) := by
    intro y; rw [map_smul, Complex.real_smul]; ring
  simp_rw [e1, mul_assoc]
  rw [integral_const_mul, integral_const_mul, h.2.2 θ hθ hθc]
  ring

/-! ### Existence from a bound, closedness -/

private theorem ofReal_max_zero (C : ℝ) : ENNReal.ofReal (max C 0) = ENNReal.ofReal C := by
  rcases le_total 0 C with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

/-- The space of test functions `C_c^∞(E)` as a complex subspace of `E → ℂ`. -/
private def testSub (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℂ (E → ℂ) where
  carrier := {θ | ContDiff ℝ ∞ θ ∧ HasCompactSupport θ}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' := fun c θ h =>
    ⟨(contDiff_const (c := c)).mul h.1, (h.2.mul_left : HasCompactSupport (fun y => c * θ y))⟩

/-- The inclusion of the test functions into `L²`. -/
private noncomputable def testToLp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    testSub E →ₗ[ℂ] Lp ℂ 2 (volume : Measure E) where
  toFun θ := (memLp_two_of_continuous_hasCompactSupport θ.2.1.continuous θ.2.2).toLp θ.1
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The functional `θ ↦ ∫ v D_w θ` on test functions. -/
private noncomputable def testFunctional {v : E → ℂ} (hv : MemLp v 2 volume) (w : E) :
    testSub E →ₗ[ℂ] ℂ where
  toFun θ := ∫ y, v y * fderiv ℝ θ.1 y w
  map_add' := by
    intro θ θ'
    have h1 : ContDiff ℝ 1 θ.1 := θ.2.1.of_le one_le_top_infty
    have h1' : ContDiff ℝ 1 θ'.1 := θ'.2.1.of_le one_le_top_infty
    have e : ∀ y, v y * fderiv ℝ (θ + θ').1 y w =
        v y * fderiv ℝ θ.1 y w + v y * fderiv ℝ θ'.1 y w := by
      intro y
      have : fderiv ℝ (θ + θ').1 y = fderiv ℝ θ.1 y + fderiv ℝ θ'.1 y :=
        fderiv_add ((h1.differentiable one_ne_zero) y) ((h1'.differentiable one_ne_zero) y)
      rw [this, _root_.add_apply, mul_add]
    simp_rw [e]
    exact integral_add (int_mul hv (memLp_fderiv_apply h1 θ.2.2 w))
      (int_mul hv (memLp_fderiv_apply h1' θ'.2.2 w))
  map_smul' := by
    intro c θ
    have h1 : ContDiff ℝ 1 θ.1 := θ.2.1.of_le one_le_top_infty
    have e : ∀ y, v y * fderiv ℝ (c • θ).1 y w = c * (v y * fderiv ℝ θ.1 y w) := by
      intro y
      have : fderiv ℝ (c • θ).1 y = c • fderiv ℝ θ.1 y :=
        fderiv_const_smul ((h1.differentiable one_ne_zero) y) c
      rw [this, _root_.smul_apply, smul_eq_mul]; ring
    simp_rw [e]
    rw [integral_const_mul]; rfl

/-- Existence of a weak derivative from a bound (Riesz representation in `L²`). -/
theorem hasWeakDeriv_of_bound {w : E} {v : E → ℂ} (hv : MemLp v 2 volume) (C : ℝ)
    (hC : ∀ θ : E → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ‖∫ y, v y * fderiv ℝ θ y w‖ ≤ C * (eLpNorm θ 2 volume).toReal) :
    ∃ g : E → ℂ, HasWeakDeriv w v g ∧ eLpNorm g 2 volume ≤ ENNReal.ofReal C := by
  have hbound : ∀ θ : testSub E, ‖testFunctional hv w θ‖ ≤ max C 0 * ‖testToLp E θ‖ := by
    intro θ
    have e : ‖testToLp E θ‖ = (eLpNorm θ.1 2 volume).toReal :=
      Lp.norm_toLp θ.1 (memLp_two_of_continuous_hasCompactSupport θ.2.1.continuous θ.2.2)
    rw [e]
    exact (hC θ.1 θ.2.1 θ.2.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
  have hdense : DenseRange (testToLp E) := by
    have hd := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure E))
      (F := ℂ) (p := 2) (by norm_num)
    refine hd.mono ?_
    rintro f ⟨g, hfg, hgc, hgd⟩
    refine ⟨⟨g, hgd, hgc⟩, ?_⟩
    apply Lp.ext
    exact (MemLp.coeFn_toLp
      (memLp_two_of_continuous_hasCompactSupport hgd.continuous hgc)).trans hfg.symm
  have hΛ : ∀ θ, (testFunctional hv w).extendOfNorm (testToLp E) (testToLp E θ) =
      testFunctional hv w θ :=
    LinearMap.extendOfNorm_eq hdense ⟨max C 0, hbound⟩
  have hΛn : ‖(testFunctional hv w).extendOfNorm (testToLp E)‖ ≤ max C 0 :=
    LinearMap.opNorm_extendOfNorm_le hdense (le_max_right _ _) hbound
  set u : Lp ℂ 2 (volume : Measure E) :=
    (InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume : Measure E))).symm
      ((testFunctional hv w).extendOfNorm (testToLp E)) with hu
  have hun : ‖u‖ ≤ max C 0 := by
    rw [hu, LinearIsometryEquiv.norm_map]; exact hΛn
  have hnorm : ∀ y, ‖-(starRingEnd ℂ) (u y)‖ = ‖u y‖ := by
    intro y; rw [norm_neg, RCLike.norm_conj]
  have hgm : MemLp (fun y => -(starRingEnd ℂ) (u y)) 2 volume :=
    (Lp.memLp u).congr_norm
      ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).neg)
      (ae_of_all _ fun y => (hnorm y).symm)
  refine ⟨fun y => -(starRingEnd ℂ) (u y), ⟨hv, hgm, fun θ hθ hθc => ?_⟩, ?_⟩
  · have h1 := hΛ ⟨θ, hθ, hθc⟩
    have h2 : inner ℂ u (testToLp E ⟨θ, hθ, hθc⟩) =
        (testFunctional hv w).extendOfNorm (testToLp E) (testToLp E ⟨θ, hθ, hθc⟩) := by
      rw [hu]; exact InnerProductSpace.toDual_symm_apply
    have h3 : inner ℂ u (testToLp E ⟨θ, hθ, hθc⟩) = ∫ y, (starRingEnd ℂ) (u y) * θ y := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      have hc : (testToLp E ⟨θ, hθ, hθc⟩ : E → ℂ) =ᵐ[volume] θ :=
        MemLp.coeFn_toLp (memLp_two_of_continuous_hasCompactSupport hθ.continuous hθc)
      filter_upwards [hc] with y hy
      rw [hy, RCLike.inner_apply]; ring
    have h4 : ∫ y, v y * fderiv ℝ θ y w = ∫ y, (starRingEnd ℂ) (u y) * θ y := by
      rw [← h3, h2, h1]; rfl
    rw [h4, ← integral_neg]
    congr 1; funext y; ring
  · have e1 : eLpNorm (fun y => -(starRingEnd ℂ) (u y)) 2 volume = eLpNorm u 2 volume :=
      eLpNorm_congr_norm_ae (ae_of_all _ hnorm)
    have e2 : eLpNorm u 2 volume = ENNReal.ofReal ‖u‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
    rw [e1, e2, ← ofReal_max_zero C]
    exact ENNReal.ofReal_le_ofReal hun

/-- Closedness: an `L²` limit of functions with uniformly bounded weak derivatives has a weak
derivative with the same bound. -/
theorem hasWeakDeriv_of_tendsto {w : E} {v : E → ℂ} {vm gm : ℕ → E → ℂ} (C : ℝ)
    (hv : MemLp v 2 volume) (h : ∀ m, HasWeakDeriv w (vm m) (gm m))
    (hb : ∀ m, eLpNorm (gm m) 2 volume ≤ ENNReal.ofReal C)
    (ht : Tendsto (fun m => eLpNorm (vm m - v) 2 volume) atTop (𝓝 0)) :
    ∃ g : E → ℂ, HasWeakDeriv w v g ∧ eLpNorm g 2 volume ≤ ENNReal.ofReal C := by
  have key : ∀ θ : E → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ‖∫ y, v y * fderiv ℝ θ y w‖ ≤ max C 0 * (eLpNorm θ 2 volume).toReal := by
    intro θ hθ hθc
    have hθ1 : ContDiff ℝ 1 θ := hθ.of_le one_le_top_infty
    have hθ2 := memLp_two_of_continuous_hasCompactSupport hθ.continuous hθc
    have hDθ := memLp_fderiv_apply hθ1 hθc w
    have hlim : Tendsto (fun m => ∫ y, vm m y * fderiv ℝ θ y w) atTop
        (𝓝 (∫ y, v y * fderiv ℝ θ y w)) :=
      tendsto_integral_mul_of_tendsto_eLpNorm (g := fun _ y => fderiv ℝ θ y w)
        (fun m => (h m).1) hv (fun _ => hDθ) hDθ ht (by simp)
    refine le_of_tendsto hlim.norm (Eventually.of_forall fun m => ?_)
    rw [(h m).2.2 θ hθ hθc, norm_neg]
    refine (norm_integral_mul_le_eLpNorm (h m).2.1 hθ2).trans
      (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb m)
    rwa [ENNReal.toReal_ofReal'] at this
  obtain ⟨g, hg, hgb⟩ := hasWeakDeriv_of_bound hv (max C 0) key
  exact ⟨g, hg, by rwa [ofReal_max_zero] at hgb⟩

/-! ### Product rule, conjugation, translation, locality -/

/-- Product rule with a smooth bounded function with bounded derivative. -/
theorem HasWeakDeriv.mul_left {w : E} {a v g : E → ℂ} {Ma Λ : ℝ} (ha : ContDiff ℝ ∞ a)
    (ha0 : ∀ y, ‖a y‖ ≤ Ma) (ha1 : ∀ y, ‖fderiv ℝ a y‖ ≤ Λ) (h : HasWeakDeriv w v g) :
    HasWeakDeriv w (fun y => a y * v y) (fun y => a y * g y + fderiv ℝ a y w * v y) := by
  have ha1' : ContDiff ℝ 1 a := ha.of_le one_le_top_infty
  have hda : Continuous (fun y => fderiv ℝ a y w) := continuous_fderiv_apply_of_contDiff ha1' w
  have m1 : MemLp (fun y => a y * v y) 2 volume :=
    MemLp.of_le_mul (c := Ma) h.1 (ha.continuous.aestronglyMeasurable.mul h.1.aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha0 y) (norm_nonneg _))
  have m2 : MemLp (fun y => a y * g y) 2 volume :=
    MemLp.of_le_mul (c := Ma) h.2.1
      (ha.continuous.aestronglyMeasurable.mul h.2.1.aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha0 y) (norm_nonneg _))
  have m3 : MemLp (fun y => fderiv ℝ a y w * v y) 2 volume :=
    MemLp.of_le_mul (c := Λ * ‖w‖) h.1 (hda.aestronglyMeasurable.mul h.1.aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (((fderiv ℝ a y).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right (ha1 y) (norm_nonneg _))) (norm_nonneg _))
  refine ⟨m1, m2.add m3, fun θ hθ hθc => ?_⟩
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le one_le_top_infty
  have hθ2 := memLp_two_of_continuous_hasCompactSupport hθ.continuous hθc
  have hDθ := memLp_fderiv_apply hθ1 hθc w
  -- the test function `a θ`
  have hT : ContDiff ℝ ∞ (fun y => a y * θ y) := ha.mul hθ
  have hTc : HasCompactSupport (fun y => a y * θ y) := hθc.mul_left
  have key := h.2.2 _ hT hTc
  have dT : ∀ y, fderiv ℝ (fun y => a y * θ y) y w =
      a y * fderiv ℝ θ y w + fderiv ℝ a y w * θ y := by
    intro y
    have d1 : DifferentiableAt ℝ a y := (ha1'.differentiable one_ne_zero) y
    have d2 : DifferentiableAt ℝ θ y := (hθ1.differentiable one_ne_zero) y
    rw [fderiv_fun_mul d1 d2]
    simp [smul_eq_mul, mul_comm]
  simp_rw [dT] at key
  have i1 : Integrable (fun y => (a y * v y) * fderiv ℝ θ y w) volume := int_mul m1 hDθ
  have i2 : Integrable (fun y => (fderiv ℝ a y w * v y) * θ y) volume := int_mul m3 hθ2
  have i3 : Integrable (fun y => (a y * g y) * θ y) volume := int_mul m2 hθ2
  have e1 : ∫ y, v y * (a y * fderiv ℝ θ y w + fderiv ℝ a y w * θ y) =
      (∫ y, (a y * v y) * fderiv ℝ θ y w) + ∫ y, (fderiv ℝ a y w * v y) * θ y := by
    rw [← integral_add i1 i2]; congr 1; funext y; ring
  have e2 : ∫ y, g y * (a y * θ y) = ∫ y, (a y * g y) * θ y := by
    congr 1; funext y; ring
  have e3 : ∫ y, (a y * g y + fderiv ℝ a y w * v y) * θ y =
      (∫ y, (a y * g y) * θ y) + ∫ y, (fderiv ℝ a y w * v y) * θ y := by
    rw [← integral_add i3 i2]; congr 1; funext y; ring
  rw [e1, e2] at key
  rw [e3]
  linear_combination key

theorem HasWeakDeriv.star {w : E} {v g : E → ℂ} (h : HasWeakDeriv w v g) :
    HasWeakDeriv w (fun y => star (v y)) (fun y => star (g y)) := by
  refine ⟨h.1.star, h.2.1.star, fun θ hθ hθc => ?_⟩
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le one_le_top_infty
  have hT : ContDiff ℝ ∞ (fun y => (starRingEnd ℂ) (θ y)) :=
    Complex.conjCLE.contDiff.comp hθ
  have hTc : HasCompactSupport (fun y => (starRingEnd ℂ) (θ y)) :=
    hθc.comp_left (map_zero _)
  have key := h.2.2 _ hT hTc
  have dT : ∀ y, fderiv ℝ (fun y => (starRingEnd ℂ) (θ y)) y w =
      (starRingEnd ℂ) (fderiv ℝ θ y w) := by
    intro y
    have d2 : HasFDerivAt θ (fderiv ℝ θ y) y :=
      ((hθ1.differentiable one_ne_zero) y).hasFDerivAt
    have := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y d2).fderiv
    have e : (fun y => (starRingEnd ℂ) (θ y)) = (⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ)) ∘ θ := rfl
    rw [e, this]; rfl
  simp_rw [dT] at key
  have c1 : ∫ y, Star.star (v y) * fderiv ℝ θ y w =
      (starRingEnd ℂ) (∫ y, v y * (starRingEnd ℂ) (fderiv ℝ θ y w)) := by
    rw [← integral_conj]; congr 1; funext y; simp
  have c2 : ∫ y, Star.star (g y) * θ y = (starRingEnd ℂ) (∫ y, g y * (starRingEnd ℂ) (θ y)) := by
    rw [← integral_conj]; congr 1; funext y; simp
  rw [c1, c2, key, map_neg]

/-- Weak derivatives commute with translations. -/
theorem HasWeakDeriv.comp_add_right {w : E} {v g : E → ℂ} (h : HasWeakDeriv w v g) (a : E) :
    HasWeakDeriv w (fun y => v (y + a)) (fun y => g (y + a)) := by
  have mp := measurePreserving_add_right (volume : Measure E) a
  refine ⟨h.1.comp_measurePreserving mp, h.2.1.comp_measurePreserving mp, fun θ hθ hθc => ?_⟩
  have hT : ContDiff ℝ ∞ (fun y => θ (y + -a)) := hθ.comp (contDiff_id.add contDiff_const)
  have hTc : HasCompactSupport (fun y => θ (y + -a)) :=
    hθc.comp_homeomorph (Homeomorph.addRight (-a))
  have key := h.2.2 _ hT hTc
  simp_rw [fderiv_comp_add_right] at key
  have e1 : ∫ y, v (y + a) * fderiv ℝ θ y w = ∫ y, v y * fderiv ℝ θ (y + -a) w := by
    rw [← integral_add_right_eq_self (fun y => v y * fderiv ℝ θ (y + -a) w) a]
    congr 1; funext y; simp
  have e2 : ∫ y, g (y + a) * θ y = ∫ y, g y * θ (y + -a) := by
    rw [← integral_add_right_eq_self (fun y => g y * θ (y + -a)) a]
    congr 1; funext y; simp
  rw [e1, e2, key]

/-- Locality: if `v = 0` a.e. on an open set, then its weak derivative vanishes a.e. there. -/
theorem HasWeakDeriv.ae_eq_zero_of_isOpen {w : E} {v g : E → ℂ} (h : HasWeakDeriv w v g)
    {U : Set E} (hU : IsOpen U) (hv : ∀ᵐ y, y ∈ U → v y = 0) : ∀ᵐ y, y ∈ U → g y = 0 := by
  have hloc : LocallyIntegrable g volume := h.2.1.locallyIntegrable (by norm_num)
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc.locallyIntegrableOn U) ?_
  intro ρ hρ hρc hρU
  have hθ : ContDiff ℝ ∞ (fun y => (ρ y : ℂ)) := Complex.ofRealCLM.contDiff.comp hρ
  have hθc : HasCompactSupport (fun y => (ρ y : ℂ)) := hρc.comp_left Complex.ofReal_zero
  have e1 := h.2.2 _ hθ hθc
  have e0 : ∫ y, v y * fderiv ℝ (fun y => (ρ y : ℂ)) y w = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hv] with y hy
    by_cases hyU : y ∈ U
    · simp [hy hyU]
    · have hy' : y ∉ tsupport (fun y => (ρ y : ℂ)) := by
        intro hmem
        apply hyU
        apply hρU
        have hsub : tsupport (fun y => (ρ y : ℂ)) ⊆ tsupport ρ :=
          closure_mono (fun z hz => by
            simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hz ⊢; exact hz)
        exact hsub hmem
      have : fderiv ℝ (fun y => (ρ y : ℂ)) y = 0 := by
        by_contra hne
        exact hy' (tsupport_fderiv_subset ℝ (Function.mem_support.2 hne |> subset_tsupport _))
      simp [this]
  have e2 : ∫ y, ρ y • g y = ∫ y, g y * (ρ y : ℂ) := by
    congr 1; funext y; rw [Complex.real_smul]; ring
  rw [e2, ← neg_eq_zero, ← e1, e0]

/-- The classical derivative of a `C¹` function with compact support is its weak derivative. -/
theorem hasWeakDeriv_of_contDiff {ψ : E → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (w : E) : HasWeakDeriv w ψ (fun y => fderiv ℝ ψ y w) := by
  have hψ2 := memLp_two_of_continuous_hasCompactSupport hψ.continuous hc
  have hDψ := memLp_fderiv_apply hψ hc w
  refine ⟨hψ2, hDψ, fun θ hθ hθc => ?_⟩
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le one_le_top_infty
  have hθ2 := memLp_two_of_continuous_hasCompactSupport hθ.continuous hθc
  have hDθ := memLp_fderiv_apply hθ1 hθc w
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (int_mul hDψ hθ2) (int_mul hψ2 hDθ)
    (int_mul hψ2 hθ2) (fun y _ => (hψ.differentiable one_ne_zero) y)
    (fun y _ => (hθ1.differentiable one_ne_zero) y)

end CConvexGromov.Standard.Mkh
