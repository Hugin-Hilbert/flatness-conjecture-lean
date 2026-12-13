import CConvexGromov.Standard.Mkh.PartACut
import CConvexGromov.Paper.S18.Lem_18_23_8
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Mollification of forms with weak `∂̄` and `ϑ` on `ℂⁿ` (Part A of the plan `mkh`)

If `∂̄U = F` and `ϑU = G` weakly on all of `ℂⁿ`, then the mollified form `U * η` is smooth with
`∂̄(U * η) = F * η` and `ϑ(U * η) = G * η` pointwise.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff Convolution

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The reflected and translated bump `y ↦ η(x - y)`. -/
noncomputable def bumpAt (φb : ContDiffBump (0 : E)) (x : E) : E → ℂ :=
  fun y => ((φb.normed volume (x - y) : ℝ) : ℂ)

lemma contDiff_bumpAt (φb : ContDiffBump (0 : E)) (x : E) : ContDiff ℝ ∞ (bumpAt φb x) :=
  Complex.ofRealCLM.contDiff.comp
    ((φb.contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id))

lemma hasCompactSupport_bumpAt (φb : ContDiffBump (0 : E)) (x : E) :
    HasCompactSupport (bumpAt φb x) := by
  refine HasCompactSupport.intro (isCompact_closedBall x φb.rOut) fun y hy => ?_
  have h0 : φb.normed volume (x - y) = 0 := by
    by_contra hne
    have hmem : x - y ∈ Function.support (φb.normed volume) := hne
    rw [φb.support_normed_eq, mem_ball_zero_iff] at hmem
    exact hy (by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hmem.le)
  simp [bumpAt, h0]

lemma mollify_eq_integral (φb : ContDiffBump (0 : E)) (h : E → ℂ) (x : E) :
    mollify φb h x = ∫ y, h y * bumpAt φb x y := by
  unfold mollify
  rw [convolution_lsmul_swap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [bumpAt, Complex.real_smul, mul_comm]

lemma fderiv_mollify (φb : ContDiffBump (0 : E)) {h : E → ℂ}
    (hh : LocallyIntegrable h volume) (x w : E) :
    fderiv ℝ (mollify φb h) x w =
      ∫ y, (fderiv ℝ (φb.normed volume) (x - y) w) • h y := by
  have hη : ContDiff ℝ 1 (φb.normed (volume : Measure E)) :=
    (φb.contDiff_normed (n := ⊤)).of_le (by simp)
  have hcη : HasCompactSupport (φb.normed (volume : Measure E)) := φb.hasCompactSupport_normed
  have e : mollify φb h =
      h ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip, volume]
        (φb.normed (volume : Measure E)) :=
    (convolution_flip (L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ))
      (f := φb.normed (volume : Measure E)) (g := h) (μ := volume)).symm
  have hd := hcη.hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip hh hη x
  rw [e, hd.fderiv, convolution_precompR_apply _ hh (hcη.fderiv ℝ)
    (hη.continuous_fderiv one_ne_zero) x w]
  rfl

lemma fderiv_bumpAt (φb : ContDiffBump (0 : E)) (x y w : E) :
    fderiv ℝ (bumpAt φb x) y w = -((fderiv ℝ (φb.normed volume) (x - y) w : ℝ) : ℂ) := by
  have hη : Differentiable ℝ (φb.normed (volume : Measure E)) :=
    (φb.contDiff_normed (n := ⊤)).differentiable (by simp)
  have h1 : HasFDerivAt (fun y : E => x - y) (-ContinuousLinearMap.id ℝ E) y := by
    simpa using (hasFDerivAt_id y).const_sub x
  have h2 := (hη (x - y)).hasFDerivAt.comp y h1
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp y h2
  have h4 : fderiv ℝ (bumpAt φb x) y = Complex.ofRealCLM.comp
      ((fderiv ℝ (φb.normed volume) (x - y)).comp (-ContinuousLinearMap.id ℝ E)) := h3.fderiv
  rw [h4]
  simp

lemma fderiv_mollify_eq (φb : ContDiffBump (0 : E)) {h : E → ℂ}
    (hh : LocallyIntegrable h volume) (x w : E) :
    fderiv ℝ (mollify φb h) x w = -∫ y, h y * fderiv ℝ (bumpAt φb x) y w := by
  rw [fderiv_mollify φb hh x w, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [fderiv_bumpAt, Complex.real_smul]
  ring

end general

variable {n q : ℕ}

lemma isTestFn_bumpAt (φb : ContDiffBump (0 : Cn n)) (x : Cn n) :
    IsTestFn Set.univ (bumpAt φb x) :=
  ⟨contDiff_bumpAt φb x, hasCompactSupport_bumpAt φb x, Set.subset_univ _⟩

lemma integrable_mul_fderiv_bumpAt (φb : ContDiffBump (0 : Cn n)) {h : Cn n → ℂ}
    (hh : MemLp h 2 volume) (x w : Cn n) :
    Integrable (fun y => h y * fderiv ℝ (bumpAt φb x) y w) volume :=
  integrable_l2_mul_cs hh
    (cont_fderiv_apply_of_c1 ((isTestFn_bumpAt φb x).1.of_le (by simp)) w)
    (hasCompactSupport_fderiv_apply (isTestFn_bumpAt φb x).2.1 w)

lemma dbarPartial_mollify (φb : ContDiffBump (0 : Cn n)) {h : Cn n → ℂ}
    (hh : MemLp h 2 volume) (j : Fin n) (x : Cn n) :
    dbarPartial j (mollify φb h) x = -∫ y, h y * dbarPartial j (bumpAt φb x) y := by
  have hloc : LocallyIntegrable h volume := hh.locallyIntegrable (by norm_num)
  have hi := integrable_mul_fderiv_bumpAt φb hh x
  have e : (∫ y, h y * dbarPartial j (bumpAt φb x) y) =
      (1 / 2 : ℂ) * ((∫ y, h y * fderiv ℝ (bumpAt φb x) y (EuclideanSpace.single j 1)) +
        Complex.I * ∫ y, h y * fderiv ℝ (bumpAt φb x) y (EuclideanSpace.single j Complex.I)) := by
    calc (∫ y, h y * dbarPartial j (bumpAt φb x) y)
        = ∫ y, (1 / 2 : ℂ) * (h y * fderiv ℝ (bumpAt φb x) y (EuclideanSpace.single j 1) +
            Complex.I * (h y * fderiv ℝ (bumpAt φb x) y (EuclideanSpace.single j Complex.I))) :=
          integral_congr_ae (Eventually.of_forall fun y => by
            show h y * dbarPartial j (bumpAt φb x) y = _
            unfold dbarPartial
            ring)
      _ = (1 / 2 : ℂ) * ∫ y, (h y * fderiv ℝ (bumpAt φb x) y (EuclideanSpace.single j 1) +
            Complex.I * (h y * fderiv ℝ (bumpAt φb x) y (EuclideanSpace.single j Complex.I))) :=
          integral_const_mul _ _
      _ = _ := by rw [integral_add (hi _) ((hi _).const_mul _), integral_const_mul]
  rw [e]
  show (1 / 2 : ℂ) * (fderiv ℝ (mollify φb h) x (EuclideanSpace.single j 1) +
    Complex.I * fderiv ℝ (mollify φb h) x (EuclideanSpace.single j Complex.I)) = _
  rw [fderiv_mollify_eq φb hloc, fderiv_mollify_eq φb hloc]
  ring

lemma dPartial_mollify (φb : ContDiffBump (0 : Cn n)) {h : Cn n → ℂ}
    (hh : MemLp h 2 volume) (j : Fin n) (x : Cn n) :
    dPartial j (mollify φb h) x = -∫ y, h y * dPartial j (bumpAt φb x) y := by
  have hloc : LocallyIntegrable h volume := hh.locallyIntegrable (by norm_num)
  have hi := integrable_mul_fderiv_bumpAt φb hh x
  have e : (∫ y, h y * dPartial j (bumpAt φb x) y) =
      (1 / 2 : ℂ) * ((∫ y, h y * fderiv ℝ (bumpAt φb x) y (EuclideanSpace.single j 1)) -
        Complex.I * ∫ y, h y * fderiv ℝ (bumpAt φb x) y (EuclideanSpace.single j Complex.I)) := by
    calc (∫ y, h y * dPartial j (bumpAt φb x) y)
        = ∫ y, (1 / 2 : ℂ) * (h y * fderiv ℝ (bumpAt φb x) y (EuclideanSpace.single j 1) -
            Complex.I * (h y * fderiv ℝ (bumpAt φb x) y (EuclideanSpace.single j Complex.I))) :=
          integral_congr_ae (Eventually.of_forall fun y => by
            show h y * dPartial j (bumpAt φb x) y = _
            unfold dPartial
            ring)
      _ = (1 / 2 : ℂ) * ∫ y, (h y * fderiv ℝ (bumpAt φb x) y (EuclideanSpace.single j 1) -
            Complex.I * (h y * fderiv ℝ (bumpAt φb x) y (EuclideanSpace.single j Complex.I))) :=
          integral_const_mul _ _
      _ = _ := by rw [integral_sub (hi _) ((hi _).const_mul _), integral_const_mul]
  rw [e]
  show (1 / 2 : ℂ) * (fderiv ℝ (mollify φb h) x (EuclideanSpace.single j 1) -
    Complex.I * fderiv ℝ (mollify φb h) x (EuclideanSpace.single j Complex.I)) = _
  rw [fderiv_mollify_eq φb hloc, fderiv_mollify_eq φb hloc]
  ring

lemma contDiff_mollify (φb : ContDiffBump (0 : Cn n)) {h : Cn n → ℂ} (hh : MemLp h 2 volume) :
    ContDiff ℝ ∞ (mollify φb h) :=
  ((CConvexGromov.Paper.lem_18_23_8 h hh).1 φb).1

/-- `h * η_m → h` in `L²` when the radii of the bumps tend to `0`. -/
lemma tendsto_mollify {h : Cn n → ℂ} (hh : MemLp h 2 volume)
    (φs : ℕ → ContDiffBump (0 : Cn n)) (hr : Tendsto (fun m => (φs m).rOut) atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm (fun x => mollify (φs m) h x - h x) 2 volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε' : ε = ⊤
  · exact Eventually.of_forall fun m => by rw [hε']; exact le_top
  · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
    obtain ⟨δ, hδ, H⟩ := (CConvexGromov.Paper.lem_18_23_8 h hh).2 ε.toReal hpos
    filter_upwards [(tendsto_order.1 hr).2 δ hδ] with m hm
    have h1 := H (φs m) hm
    rw [ENNReal.ofReal_toReal hε'] at h1
    exact h1

/-- `∂̄(U * η) = F * η` if `∂̄U = F` weakly on `ℂⁿ`. -/
theorem mollify_form_dbar (φb : ContDiffBump (0 : Cn n)) (U : CForm n q) (F : CForm n (q + 1))
    (hU : L2C U) (hw : WeakDbar Set.univ U F) (J : MultiIdx n (q + 1)) (x : Cn n) :
    classicalDbarCoeff (fun I => mollify φb (U I)) J x = mollify φb (F J) x := by
  unfold classicalDbarCoeff
  simp only [dbarPartial_mollify φb (hU _)]
  rw [mollify_eq_integral, hw J _ (isTestFn_bumpAt φb x), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `ϑ(U * η) = G * η` if `ϑU = G` weakly on `ℂⁿ`. -/
theorem mollify_form_theta (φb : ContDiffBump (0 : Cn n)) (U : CForm n (q + 1)) (G : CForm n q)
    (hU : L2C U) (hw : WeakTheta U G) (K : MultiIdx n q) (x : Cn n) :
    thetaC (fun I => mollify φb (U I)) K x = mollify φb (G K) x := by
  have hsm : ∀ I y, DifferentiableAt ℝ (mollify φb (U I)) y := fun I y =>
    ((contDiff_mollify φb (hU I)).differentiable (by simp)) y
  have h1 : ∀ j : Fin n, dPartial j (cext (fun I => mollify φb (U I)) j K) x =
      -∫ y, cext U j K y * dPartial j (bumpAt φb x) y := by
    intro j
    rw [dPartial_cext _ x (fun I => hsm I x) j j K]
    simp only [dPartial_mollify φb (hU _)]
    rcases isCoord_formCoeffExt (q := q) j K with h0 | ⟨c, I, hc⟩
    · simp only [cext, h0]
      simp
    · simp only [cext, hc]
      rw [mul_neg, neg_inj, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  unfold thetaC
  simp only [h1]
  rw [mollify_eq_integral, hw K _ (isTestFn_bumpAt φb x), Finset.sum_neg_distrib, neg_neg]

end CConvexGromov.Standard.Mkh
