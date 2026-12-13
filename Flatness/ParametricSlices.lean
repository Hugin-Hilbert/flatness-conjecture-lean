import Flatness.EntireSlices
import Flatness.Slice
import Flatness.PolarCoordinates

/-! Angular slicing of a holomorphic family in an extra complex variable.
The family is only needed over a neighborhood of the center. Its weighted
area integral gives the locally integrable majorant for the radial energies. -/
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {x : Point n} {U : Set (Point n)} {H : Point n → ℂ → ℂ}

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Extend the parameter assignment outside U by a fixed slice. Joint
continuity on U gives continuity of the unit-radius slice at x in sup norm. -/
theorem parametric_slices (hU : U ∈ 𝓝 x)
    (hc : ContinuousOn (Function.uncurry H) (U ×ˢ univ))
    (hh : ∀ z ∈ U, Differentiable ℂ (H z) ∧ H z 1 = 1) :
    ∃ S : Point n → TorusFamily 1, ContinuousAt (fun z => (S z).F 0) x ∧ (S x).F 0 ≠ 0 ∧
      ∀ z ∈ U, ∀ y : ℝ, ∀ t : UnitAddTorus (Fin 1),
        (S z).F (complexVec (fun _ => y)) t =
          H z (Complex.exp (y : ℂ) * (AddCircle.toCircle (t 0) : ℂ)) := by
  classical
  let b (z : Point n) := if z ∈ U then z else x
  have hmem (z : Point n) : b z ∈ U := by
    unfold b
    split
    · assumption
    · exact mem_of_mem_nhds hU
  have hfn (z : Point n) : ∃ S : TorusFamily 1, ∀ p : Point 1, ∀ t : UnitAddTorus (Fin 1),
      S.F p t = H (b z) (slicePoint p t 0) := by
    apply complex_slices (H := fun w : Point 1 => H (b z) (w 0)) (x := 1)
    · intro w _
      exact ((hh _ (hmem z)).1.comp (differentiable_apply 0)) w
    · exact fun _ => one_ne_zero
    · simpa using ((hh _ (hmem z)).2.trans_ne one_ne_zero)
  choose S hS using hfn
  have hat (z : Point n) (hz : z ∈ U) (t : UnitAddTorus (Fin 1)) :
      (S z).F 0 t = H z (AddCircle.toCircle (t 0) : ℂ) := by
    rw [hS]
    simp [b,hz,slicePoint]
  refine ⟨S,?_,?_,?_⟩
  · apply ContinuousOn.continuousAt _ hU
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    let g (p : Point n × UnitAddTorus (Fin 1)) :=
      (p.1,(AddCircle.toCircle (p.2 0) : ℂ))
    have h0 : Continuous (fun p : Point n × UnitAddTorus (Fin 1) => p.2 0) :=
      (continuous_apply (0 : Fin 1)).comp continuous_snd
    have hg : Continuous g := continuous_fst.prodMk
      (AddCircle.continuous_toCircle.comp h0).subtype_val
    exact (hc.comp hg.continuousOn (fun _ hp => ⟨hp.1,mem_univ _⟩)).congr fun p hp =>
      hat p.1 hp.1 p.2
  · intro hzero
    have he := hat x (mem_of_mem_nhds hU) 0
    simp [hzero,(hh _ (mem_of_mem_nhds hU)).2] at he
  · intro z hz y t
    rw [hS]
    simp [b,hz,slicePoint,complexVec]

def sliceDensity (N : ℕ) (a p u v : ℝ) (h : ℂ → ℂ) (w : ℂ) :=
  ENNReal.ofReal (‖h w‖^2 * exp (-2*(a*p + max (a*u + N*log ‖w‖) (a*v)) - 2*log (1+‖w‖^2)))

def sliceIntegrand (N : ℕ) (a : ℝ) (ψ u v : Weight n)
    (H : Point n → ℂ → ℂ) (p : Point n × ℂ) :=
  sliceDensity N a (ψ p.1) (u p.1) (v p.1) (H p.1) p.2

lemma measurable_sliceDensity (N : ℕ) (a p u v : ℝ) {h : ℂ → ℂ} (hc : Continuous h) :
    Measurable (sliceDensity N a p u v h) := by
  unfold sliceDensity
  fun_prop

variable {ψ u v : Weight n}

/-- Extend by zero on the complement before applying Tonelli. -/
lemma measurable_sliceIntegrand (hm : MeasurableSet U) (N : ℕ) (a : ℝ)
    (hψ : Measurable ψ) (hu : Measurable u) (hv : Measurable v)
    (hc : ContinuousOn (Function.uncurry H) (U ×ˢ univ)) :
    Measurable ((U ×ˢ univ).indicator (sliceIntegrand N a ψ u v H)) := by
  classical
  let D := U ×ˢ (univ : Set ℂ)
  let F := D.piecewise (Function.uncurry H) (fun _ => 0)
  have hF : Measurable F := hc.measurable_piecewise continuousOn_const (hm.prod MeasurableSet.univ)
  have he : D.indicator (sliceIntegrand N a ψ u v H) =
      (fun p : Point n × ℂ => ENNReal.ofReal (‖F p‖^2 *
        exp (-2*(a*ψ p.1 + max (a*u p.1 + N*log ‖p.2‖) (a*v p.1)) - 2*log (1+‖p.2‖^2)))) := by
    ext p
    by_cases hp : p ∈ D
    · simp [hp,F,sliceIntegrand,sliceDensity,Function.uncurry]
    · simp [hp,F]
  rw [he]
  apply Measurable.ennreal_ofReal
  refine (hF.norm.pow_const 2).mul ((Measurable.exp ?_))
  refine Measurable.sub (measurable_const.mul (Measurable.add ?_ (Measurable.sup ?_ ?_))) ?_
  · exact measurable_const.mul (hψ.comp measurable_fst)
  · exact (measurable_const.mul (hu.comp measurable_fst)).add
      (measurable_const.mul measurable_snd.norm.log)
  · exact measurable_const.mul (hv.comp measurable_fst)
  · exact measurable_const.mul (measurable_const.add (measurable_snd.norm.pow_const 2)).log

lemma energy_integral (f : Angular 1) :
    ENNReal.ofReal (energy f) = ∫⁻ t, ENNReal.ofReal (‖f t‖^2) := by
  apply ofReal_integral_eq_lintegral_ofReal
  · exact (f.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact Eventually.of_forall fun _ => sq_nonneg _

/-- The planar area of one slice equals 2π times its logarithmic energy.
Angles in TorusFamily are measured in turns and have probability mass one. -/
theorem circleRadial_area (N : ℕ) (a p u v : ℝ) {h : ℂ → ℂ} (hc : Continuous h)
    {S : TorusFamily 1}
    (hs : ∀ y : ℝ, ∀ t : UnitAddTorus (Fin 1),
      S.F (complexVec (fun _ => y)) t =
        h (Complex.exp (y : ℂ) * (AddCircle.toCircle (t 0) : ℂ))) :
    ENNReal.ofReal (2*π) * circleRadial S N a p u v =
      ∫⁻ w, sliceDensity N a p u v h w := by
  let g := sliceDensity N a p u v h
  let B (y : ℝ) := ENNReal.ofReal (energy (S.F (complexVec (fun _ => y))) *
    exp (logEnergy N 0 a p u v y))
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℂ)
  let b := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have harea := polar_lintegral (g := fun z : Point 1 => g (e z))
    ((measurable_sliceDensity N a p u v hc).comp e.measurable)
  have hπ := (volume_preserving_piUnique (fun _ : Fin 1 => ℂ)).lintegral_comp_emb
    e.measurableEmbedding g
  change ENNReal.ofReal (2*π) * (∫⁻ y, B y) = ∫⁻ w, g w
  rw [← hπ, ← harea,pow_one]
  congr 1
  rw [← (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).lintegral_comp_emb
    b.measurableEmbedding B]
  apply lintegral_congr
  intro y
  change B (y 0) = ∫⁻ t, g (polarPoint y t 0) * ENNReal.ofReal (exp (2 * ∑ i, y i))
  have hnonneg (f : Angular 1) : 0 ≤ energy f := integral_nonneg fun _ => sq_nonneg _
  unfold B
  rw [ENNReal.ofReal_mul (hnonneg _),energy_integral,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  rw [hs]
  simp only [g,polarPoint,sliceDensity,Fin.sum_univ_one,norm_mul,Complex.norm_exp_ofReal,
    Circle.norm_coe,mul_one,Real.log_exp]
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      mul_assoc, ← Real.exp_add, show exp (y 0)^2 = exp (2*y 0) by rw [sq,← exp_add,two_mul]]
  congr 3
  unfold logEnergy
  push_cast
  ring

/-- Only the product-domain extension and its weighted integral are
required here. The angular family and the majorant are constructed below. -/
def HolomorphicSliceEstimate (n : ℕ) : Prop :=
  ∀ (x : Point n) {ψ u v : Weight n}, LogForm ψ → LogForm u → LogForm v →
    ∀ (N : ℕ), 2 ≤ N → ∀ a : ℝ, 0 < a → a < 1 →
    passes x (fun z => a*(ψ z + max (u z) (v z))) →
    ∃ (U : Set (Point n)) (H : Point n → ℂ → ℂ), IsOpen U ∧ x ∈ U ∧
      ContinuousOn (Function.uncurry H) (U ×ˢ univ) ∧
      (∀ z ∈ U, Differentiable ℂ (H z) ∧ H z 1 = 1) ∧
      (∫⁻ p in U ×ˢ univ, sliceIntegrand N a ψ u v H p) < ⊤

/-- Tonelli's theorem gives a single integrable majorant almost everywhere.
The parameters with infinite planar integral form a null set. -/
theorem slice_of_area (N : ℕ) (a : ℝ) (hψ : Measurable ψ)
    (hu : Measurable u) (hv : Measurable v) (ho : IsOpen U) (hx : x ∈ U)
    (hc : ContinuousOn (Function.uncurry H) (U ×ˢ univ))
    (hh : ∀ z ∈ U, Differentiable ℂ (H z) ∧ H z 1 = 1)
    (hi : (∫⁻ p in U ×ˢ univ, sliceIntegrand N a ψ u v H p) < ⊤) :
    ∃ (S : Point n → TorusFamily 1) (G : Weight n),
      ContinuousAt (fun z => (S z).F 0) x ∧ (S x).F 0 ≠ 0 ∧
      IntegrableAtFilter G (𝓝 x) volume ∧
      ∀ᶠ z in near x, circleRadial (S z) N a (ψ z) (u z) (v z) ≤ ENNReal.ofReal (G z) := by
  have hU := ho.mem_nhds hx
  obtain ⟨S,hS,h0,heq⟩ := parametric_slices hU hc hh
  let F := (U ×ˢ (univ : Set ℂ)).indicator (sliceIntegrand N a ψ u v H)
  have hF : Measurable F := measurable_sliceIntegrand ho.measurableSet N a hψ hu hv hc
  let g (z : Point n) := ∫⁻ w, F (z, w) ∂volume
  have hg : Measurable g := hF.lintegral_prod_right'
  have hfin : (∫⁻ z, g z) < ⊤ := by
    unfold g
    rw [← lintegral_prod F hF.aemeasurable,← Measure.volume_eq_prod]
    unfold F
    rw [lintegral_indicator (ho.measurableSet.prod MeasurableSet.univ)]
    exact hi
  let d := ENNReal.ofReal (2*π)
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hdt : d ≠ ⊤ := ENNReal.ofReal_ne_top
  let G (z : Point n) := g z * d⁻¹
  have hG : Measurable G := hg.mul_const _
  have hgi : (∫⁻ z, G z) < ⊤ := by
    unfold G
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hd)]
    exact ENNReal.mul_lt_top hfin (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hd))
  have hreal := integrable_toReal_of_lintegral_ne_top hG.aemeasurable hgi.ne
  refine ⟨S,fun z => (G z).toReal,hS,h0,hreal.integrableAtFilter _,?_⟩
  have hne : ∀ᵐ z ∂volume, G z < ⊤ := ae_lt_top hG hgi.ne
  filter_upwards [(show ∀ᶠ z in 𝓝 x, z ∈ U from hU).filter_mono inf_le_left,
    hne.filter_mono inf_le_right] with z hz htz
  rw [ENNReal.ofReal_toReal htz.ne]
  apply le_of_eq
  change _ = g z / d
  rw [ENNReal.eq_div_iff hd hdt]
  have harea := circleRadial_area N a (ψ z) (u z) (v z) (hh z hz).1.continuous (heq z hz)
  refine harea.trans ?_
  unfold g
  apply lintegral_congr
  intro w
  symm
  exact indicator_of_mem (show (z,w) ∈ U ×ˢ (univ : Set ℂ) from ⟨hz,mem_univ _⟩) _

theorem HolomorphicSliceEstimate.slice (h : HolomorphicSliceEstimate n) : SliceEstimate n := by
  intro x ψ u v hψ hu hv N hN a ha ha' hp
  obtain ⟨U,H,ho,hx,hc,hh,hi⟩ := h x hψ hu hv N hN a ha ha' hp
  exact slice_of_area N a hψ.measurable hu.measurable hv.measurable ho hx hc hh hi

end Flatness.Local
