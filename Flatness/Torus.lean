import Flatness.Failure
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Complex translations of the angular function determine its Fourier
coefficients on every real slice. We use the one-variable identity theorem
in the translation parameter, so no differentiation under the integral is
needed. The torus measure below is Haar probability, as in mathlib. -/
noncomputable section
open Real MeasureTheory UnitAddTorus Filter
open scoped Topology
namespace Flatness.Local
variable {n : ℕ}

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Angular (n : ℕ) := C(UnitAddTorus (Fin n), ℂ)

def coeffL (v : Z n) : Angular n →L[ℂ] ℂ :=
  (innerSL ℂ (mFourierBasis v)).comp (ContinuousMap.toLp 2 volume ℂ)

lemma coeffL_eq (v : Z n) (f : Angular n) : coeffL v f = mFourierCoeff f v := by
  rw [← mFourierCoeff_toLp,← mFourierBasis_repr,HilbertBasis.repr_apply_apply]
  rfl

lemma nonzero_coeff {f : Angular n} (hf : f ≠ 0) : ∃ v : Z n, coeffL v f ≠ 0 := by
  by_contra! h
  have hz : mFourierCoeff f = 0 := funext fun v => (coeffL_eq v f).symm.trans (h v)
  have hh := hasSum_mFourier_series_of_summable (f := f) (hz.symm ▸ summable_zero)
  have h' : HasSum (fun _ : Z n => (0 : Angular n)) f := by
    refine hh.congr_fun fun j => ?_
    rw [show mFourierCoeff f j = 0 from congrFun hz j]
    exact (zero_smul ℂ (mFourier j)).symm
  exact hf (h'.unique hasSum_zero)

def energy (f : Angular n) : ℝ := ∫ t, ‖f t‖ ^ 2

lemma coeff_le_energy (v : Z n) (f : Angular n) : ‖coeffL v f‖^2 ≤ energy f := by
  have hp := hasSum_sq_mFourierCoeff (f.toLp 2 volume ℂ)
  have he : (∫ t, ‖(f.toLp 2 volume ℂ) t‖ ^ 2) = energy f := by
    apply integral_congr_ae
    filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℂ) volume] with t ht
    rw [ht]
  simp_rw [mFourierCoeff_toLp,he] at hp
  rw [coeffL_eq,← hp.tsum_eq]
  exact hp.summable.le_tsum v (fun _ _ => sq_nonneg _)

lemma character_sub (v : Z n) (x y : UnitAddTorus (Fin n)) :
    mFourier (-v) (x-y) = mFourier v y * mFourier (-v) x := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,Pi.neg_apply,fourier_apply,
    sub_eq_add_neg,smul_add,smul_neg,neg_smul,neg_add,neg_neg,AddCircle.toCircle_add,
    Circle.coe_mul,Finset.prod_mul_distrib]
  ring

lemma coeff_translate {f g : Angular n} (v : Z n) (y : UnitAddTorus (Fin n))
    (h : ∀ x, g x = f (x+y)) :
    coeffL v g = mFourier v y * coeffL v f := by
  rw [coeffL_eq,coeffL_eq,mFourierCoeff,mFourierCoeff,
    ← integral_sub_right_eq_self _ y,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [character_sub,h,sub_add_cancel,smul_eq_mul,smul_eq_mul,mul_assoc]

def complexVec (y : V n) : Point n := fun i => y i

def angle (r : ℝ) (y : V n) : UnitAddTorus (Fin n) :=
  fun i => ((r*y i/(2*π) : ℝ) : UnitAddCircle)

lemma character_angle (v : Z n) (r : ℝ) (y : V n) :
    mFourier v (angle r y) = Complex.exp ((r:ℂ)*Complex.I*(dot v y:ℂ)) := by
  simp only [mFourier,ContinuousMap.coe_mk,angle,fourier_coe_apply,dot,
    Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  field_simp [Real.pi_ne_zero]


/-- F z is the angular slice at complex log-radius z, obtained by evaluating
a single holomorphic function on exponentials. Only the directions used
in the continuation argument are included. -/
structure TorusFamily (n : ℕ) where
  F : Point n → Angular n
  entire : ∀ y : V n, Differentiable ℂ (fun w : ℂ => F (w • complexVec y))
  translate : ∀ (r : ℝ) (y : V n) t,
    F (((r:ℂ)*Complex.I) • complexVec y) t = F 0 (t + angle r y)
  nonzero : ∃ y : V n, F (complexVec y) ≠ 0

theorem TorusFamily.propagate (H : TorusFamily n) (v : Z n) (y : V n) :
    coeffL v (H.F (complexVec y)) = Complex.exp (dot v y) * coeffL v (H.F 0) := by
  let f (z : ℂ) := coeffL v (H.F (z • complexVec y))
  let g (z : ℂ) := Complex.exp (z * dot v y) * coeffL v (H.F 0)
  have hf : Differentiable ℂ f := (coeffL v).differentiable.comp (H.entire y)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have hi : Tendsto (fun r : ℝ => (r:ℂ)*Complex.I) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have he : Continuous (fun r : ℝ => (r:ℂ)*Complex.I) := by fun_prop
      simpa using (he.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) Complex.I_ne_zero
  have he : f = g := by
    apply (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
      (hg.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 0)
    apply hi.frequently
    apply Eventually.frequently
    filter_upwards with r
    unfold f g
    rw [coeff_translate (f := H.F 0) v (angle r y) (H.translate r y),character_angle]
  simpa [f,g] using congrFun he 1

end Flatness.Local
