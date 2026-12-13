import Flatness.PolarOne

/-! Polar integration on the complex torus in Section 7. Haar measure on
the angles has total mass one, so each coordinate contributes a factor 2π. -/
noncomputable section
open MeasureTheory Real Set
open scoped Topology
namespace Flatness.Local
variable {n : ℕ}

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def polarPoint (y : V n) (t : UnitAddTorus (Fin n)) : Point n :=
  fun i => Complex.exp (y i : ℂ) * (AddCircle.toCircle (t i) : ℂ)

lemma polarPoint_onTorus (y : V n) (t : UnitAddTorus (Fin n)) :
    OnTorus (polarPoint y t) :=
  fun _ => mul_ne_zero (Complex.exp_ne_zero _) (Circle.coe_ne_zero _)

@[simp] lemma norm_polarPoint (y : V n) (t : UnitAddTorus (Fin n)) (i : Fin n) :
    ‖polarPoint y t i‖ = exp (y i) := by
  simp [polarPoint, Complex.norm_exp]

namespace LogPolar

def cuts (n : ℕ) : Set (V n) := univ.pi fun _ => Ioo (-(1:ℝ)/2) (1/2)

lemma torus_lift (f : UnitAddTorus (Fin n) → ENNReal) :
    (∫⁻ t, f t) = ∫⁻ t in cuts n, f (fun i => t i) := by
  rw [UnitAddTorus.lintegral_preimage f (fun _ => -1 / 2)]
  apply setLIntegral_congr
  have h : cuts n =ᵐ[volume] (univ.pi fun _ : Fin n => Ioc (-(1:ℝ)/2) (1/2)) :=
    Measure.ae_eq_set_pi (μ := fun _ => volume) (fun _ _ => Ioo_ae_eq_Ioc)
  rw [show (-(1:ℝ)/2 + 1) = 1/2 by norm_num]
  have he : {x : V n | ∀ i, x i ∈ Ioc (-(1:ℝ)/2) (1/2)} =
      univ.pi (fun _ : Fin n => Ioc (-(1:ℝ)/2) (1/2)) := Set.ext fun _ => Set.mem_univ_pi.symm
  rw [he]
  exact h.symm

def density (g : Point n → ENNReal) (p : Pairs n) : ENNReal :=
  g (fun i => Complex.polarCoord.symm (change p i)) *
    ENNReal.ofReal (exp (2 * ∑ i, (p i).1))

lemma split (g : Point n → ENNReal) (hg : Measurable g) :
    (∫⁻ y : V n, ∫⁻ t : UnitAddTorus (Fin n),
      g (polarPoint y t) * ENNReal.ofReal (exp (2 * ∑ i, y i))) =
    ∫⁻ p in univ.pi (fun _ : Fin n => sector), density g p := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hmap : e.symm '' (univ ×ˢ cuts n) = univ.pi (fun _ : Fin n => sector) := by
    ext p
    constructor
    · rintro ⟨⟨y,t⟩,⟨_,ht⟩,rfl⟩
      exact Set.mem_univ_pi.mpr fun i => ⟨mem_univ _,Set.mem_univ_pi.mp ht i⟩
    · intro hp
      exact ⟨e p,⟨mem_univ _,Set.mem_univ_pi.mpr fun i => (Set.mem_univ_pi.mp hp i).2⟩,
        e.symm_apply_apply p⟩
  have hm : Measurable (fun z : V n × V n => density g (e.symm z)) := by
    unfold density
    apply Measurable.mul
    · apply hg.comp
      apply Continuous.measurable
      simp only [change, Complex.polarCoord_symm_apply,changePair]
      dsimp [e,MeasurableEquiv.arrowProdEquivProdArrow,Equiv.arrowProdEquivProdArrow]
      fun_prop
    · dsimp [e,MeasurableEquiv.arrowProdEquivProdArrow,Equiv.arrowProdEquivProdArrow]
      fun_prop
  have he : MeasurePreserving e.symm :=
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm
  rw [← hmap, ← he.setLIntegral_comp_emb e.symm.measurableEmbedding]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hm.aemeasurable, Measure.restrict_univ]
  refine lintegral_congr fun y => ?_
  rw [torus_lift]
  refine lintegral_congr fun t => ?_
  change _ = g (fun i => Complex.polarCoord.symm (changePair (y i,t i))) *
    ENNReal.ofReal (exp (2 * ∑ i, y i))
  simp only [point_formula]
  rfl

lemma change_lintegral (g : Point n → ENNReal) :
    ENNReal.ofReal ((2 * π)^n) * (∫⁻ p in univ.pi (fun _ : Fin n => sector), density g p) =
      ∫⁻ z, g z := by
  have hm : MeasurableSet (univ.pi fun _ : Fin n => sector) :=
    MeasurableSet.univ_pi (fun _ => MeasurableSet.univ.prod measurableSet_Ioo)
  rw [← Complex.lintegral_comp_pi_polarCoord_symm, ← change_image]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (fun p _ => (change_deriv p).hasFDerivWithinAt) change_injective.injOn]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [← mul_assoc, jacobian]
  unfold density
  ac_rfl

end LogPolar

theorem polar_lintegral {g : Point n → ENNReal} (hg : Measurable g) :
    ENNReal.ofReal ((2 * π)^n) * (∫⁻ y : V n, ∫⁻ t : UnitAddTorus (Fin n),
      g (polarPoint y t) * ENNReal.ofReal (exp (2 * ∑ i, y i))) = ∫⁻ z, g z := by
  rw [LogPolar.split g hg,LogPolar.change_lintegral]

theorem polar_finite {g : Point n → ENNReal} (hg : Measurable g)
    (hf : (∫⁻ z, g z) < ⊤) :
    (∫⁻ y : V n, ∫⁻ t : UnitAddTorus (Fin n), g (polarPoint y t) *
      ENNReal.ofReal (exp (2 * ∑ i, y i))) < ⊤ := by
  rw [← polar_lintegral hg] at hf
  apply lt_top_iff_ne_top.mpr
  intro ht
  rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hf
  exact hf.false

lemma measurable_polarPoint :
    Measurable (fun p : V n × UnitAddTorus (Fin n) => polarPoint p.1 p.2) := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  unfold polarPoint
  exact (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst))).mul
    (continuous_subtype_val.comp
      (AddCircle.continuous_toCircle.comp ((continuous_apply i).comp continuous_snd)))

theorem polar_ae {P : Point n → Prop} (h : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ y : V n ∂volume, ∀ᵐ t : UnitAddTorus (Fin n) ∂volume, P (polarPoint y t) := by
  let A := toMeasurable volume {z | ¬P z}
  have hm : MeasurableSet A := measurableSet_toMeasurable _ _
  let g := A.indicator (fun _ => (1:ENNReal))
  have hg : Measurable g := measurable_const.indicator hm
  have hz : (∫⁻ z, g z) = 0 := by
    exact (lintegral_indicator_one hm).trans ((measure_toMeasurable _).trans (ae_iff.mp h))
  rw [← polar_lintegral hg, mul_eq_zero] at hz
  have hzero := hz.resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let F := fun p : V n × UnitAddTorus (Fin n) =>
    g (polarPoint p.1 p.2) * ENNReal.ofReal (exp (2 * ∑ i, p.1 i))
  have hF : Measurable F := (hg.comp measurable_polarPoint).mul (by fun_prop)
  have hzF : (∫⁻ p, F p ∂volume.prod volume) = 0 := by
    rw [lintegral_prod F hF.aemeasurable]
    exact hzero
  have he := Measure.ae_ae_of_ae_prod ((lintegral_eq_zero_iff hF).mp hzF)
  filter_upwards [he] with y hy
  filter_upwards [hy] with t ht
  by_contra hc
  have hp : polarPoint y t ∈ A := subset_toMeasurable _ _ hc
  change A.indicator (fun _ => (1:ENNReal)) (polarPoint y t) *
    ENNReal.ofReal (exp (2 * ∑ i, y i)) = 0 at ht
  rw [indicator_of_mem hp, one_mul] at ht
  exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ht

theorem polar_majorant (S : TorusFamily n) (w : V n → ℝ)
    {g : Point n → ENNReal} (hg : Measurable g) (hf : (∫⁻ z, g z) < ⊤)
    (h : ∀ᵐ y : V n ∂volume, ∀ᵐ t : UnitAddTorus (Fin n) ∂volume,
      ENNReal.ofReal (exp (-2 * w y) * ‖S.F (complexVec y) t‖^2) ≤
        g (polarPoint y t) * ENNReal.ofReal (exp (2 * ∑ i, y i))) :
    (∫⁻ y, ENNReal.ofReal (exp (-2 * w y) * energy (S.F (complexVec y)))) < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (polar_finite hg hf)
  filter_upwards [h] with y hy
  have hc : Continuous (fun t => ‖S.F (complexVec y) t‖^2) :=
    (S.F (complexVec y)).continuous.norm.pow 2
  have hi : Integrable (fun t => exp (-2*w y) * ‖S.F (complexVec y) t‖^2) volume :=
    (continuous_const.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [energy, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun t => mul_nonneg (exp_pos _).le (sq_nonneg _))]
  exact lintegral_mono_ae hy

end Flatness.Local
