-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.PartFCoef
import CConvexGromov.Paper.S18.Lem_18_23_26

/-!
# Part F: Step 1 of the uniform energy bound (plan of 13 November 2026, `prop:R-flat-energy`)

`energy_step1`: under `(α)` and `(β)`, the mollified function `J N = tmoll e φ N` satisfies the
estimate `(β)` with a constant `M₁` that does not depend on the bump `φ` (as long as `φ.rOut ≤ 1`
and `friedrichsConst φ ≤ CF`), for test functions `ψ` supported in `{⟨y,e⟩ < 0}` whose
`φ.rOut`-neighbourhood stays in `W`.

Auxiliary objects: `flux B ψ i = ∑_j coefB B i j * D_{b_j} ψ` (so that
`divB B ψ = ∑_i D_{b_i} (flux B ψ i)`) and the commutator `fcomm e φ a v = a·J v - J (a v)`.
The key identity is `tmoll_divB`:
`J (divB B ψ) = divB B (J ψ) - ∑_i ∑_j D_{b_i} (fcomm e φ (coefB B i j) (D_{b_j} ψ))`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology Function
open scoped ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Basics

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_fderiv_apply_top {ψ : E → ℂ} (hψ : ContDiff ℝ ∞ ψ) (u : E) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ ψ z u) :=
  (contDiff_infty_iff_fderiv.mp hψ).2.clm_apply contDiff_const

theorem friedrichsConst_nonneg (φ : ContDiffBump (0 : E)) : 0 ≤ friedrichsConst φ :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- `J` is additive over finite sums of continuous functions. -/
theorem tmoll_finset_sum (e : E) (φ : ContDiffBump (0 : E)) {ι : Type*} (s : Finset ι)
    {f : ι → E → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) (y : E) :
    tmoll e φ (fun z => ∑ i ∈ s, f i z) y = ∑ i ∈ s, tmoll e φ (f i) y := by
  unfold tmoll tavg
  simp only [Finset.smul_sum]
  exact integral_finsetSum s fun i hi => integrable_normed_smul_comp (tproj e) φ (hf i hi) y

/-- `flux B ψ i = ∑_j coefB B i j * D_{b_j} ψ = dψ(B b_i)`. -/
noncomputable def flux (B : E → E →L[ℝ] E) (ψ : E → ℂ) (i : Fin (Module.finrank ℝ E)) :
    E → ℂ :=
  fun z => ∑ j, coefB B i j z * fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j)

theorem flux_eq (B : E → E →L[ℝ] E) (ψ : E → ℂ) (i : Fin (Module.finrank ℝ E)) (z : E) :
    flux B ψ i z = fderiv ℝ ψ z (B z (stdOrthonormalBasis ℝ E i)) :=
  (fderiv_apply_B ψ B z i).symm

theorem contDiff_flux {B : E → E →L[ℝ] E} (hB : ContDiff ℝ ∞ B) {ψ : E → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (i : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (flux B ψ i) :=
  ContDiff.sum fun j _ => (contDiff_coefB hB i j).mul (contDiff_fderiv_apply_top hψ _)

theorem hasCompactSupport_flux (B : E → E →L[ℝ] E) {ψ : E → ℂ} (hψc : HasCompactSupport ψ)
    (i : Fin (Module.finrank ℝ E)) : HasCompactSupport (flux B ψ i) := by
  refine HasCompactSupport.intro hψc.isCompact fun z hz => ?_
  rw [flux_eq, fderiv_of_notMem_tsupport ℝ hz]
  rfl

theorem divB_eq_flux (B : E → E →L[ℝ] E) (ψ : E → ℂ) :
    divB B ψ = fun y => ∑ i, fderiv ℝ (flux B ψ i) y (stdOrthonormalBasis ℝ E i) :=
  funext (divB_eq B ψ)

theorem memLp_divB {B : E → E →L[ℝ] E} (hB : ContDiff ℝ ∞ B) {ψ : E → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) : MemLp (divB B ψ) 2 volume := by
  rw [divB_eq_flux]
  exact memLp_finsetSum _ fun i _ =>
    memLp_fderiv_apply ((contDiff_flux hB hψ i).of_le (by simp)) (hasCompactSupport_flux B hψc i) _

/-- The commutator `[a, J] v = a·J v - J (a v)`. -/
noncomputable def fcomm (e : E) (φ : ContDiffBump (0 : E)) (a v : E → ℂ) : E → ℂ :=
  fun y => a y * tmoll e φ v y - tmoll e φ (fun z => a z * v z) y

theorem contDiff_fcomm (e : E) (φ : ContDiffBump (0 : E)) {a v : E → ℂ} (ha : ContDiff ℝ ∞ a)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) : ContDiff ℝ ∞ (fcomm e φ a v) :=
  (ha.mul (contDiff_tmoll e φ hv hvc)).sub (contDiff_tmoll e φ (ha.mul hv) hvc.mul_left)

theorem hasCompactSupport_fcomm (e : E) (φ : ContDiffBump (0 : E)) (a : E → ℂ) {v : E → ℂ}
    (hvc : HasCompactSupport v) : HasCompactSupport (fcomm e φ a v) := by
  have h1 : HasCompactSupport (fun y => a y * tmoll e φ v y) :=
    (hasCompactSupport_tmoll e φ hvc).mul_left
  have h2 : HasCompactSupport (tmoll e φ (fun z => a z * v z)) :=
    hasCompactSupport_tmoll e φ hvc.mul_left
  refine HasCompactSupport.intro (h1.isCompact.union h2.isCompact) fun y hy => ?_
  have hy1 : a y * tmoll e φ v y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => a y * tmoll e φ v y)
      fun h => hy (Or.inl h)
  have hy2 : tmoll e φ (fun z => a z * v z) y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := tmoll e φ (fun z => a z * v z))
      fun h => hy (Or.inr h)
  simp only [fcomm]
  rw [hy2, sub_zero]
  exact hy1

end Basics

/-- The Friedrichs bounds of `lem_18_23_26` for a smooth compactly supported `v`, with the
classical derivative of the commutator and real norms. -/
theorem fcomm_bounds (e : E) (he : ‖e‖ = 1) (φ : ContDiffBump (0 : E)) {a v : E → ℂ}
    {Ma Λ : ℝ} (ha : ContDiff ℝ ∞ a) (ha0 : ∀ y, ‖a y‖ ≤ Ma) (ha1 : ∀ y, ‖fderiv ℝ a y‖ ≤ Λ)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    (eLpNorm (fcomm e φ a v) 2 volume).toReal ≤ Λ * φ.rOut * (eLpNorm v 2 volume).toReal ∧
    ∀ w' : E, inner ℝ w' e = 0 →
      (eLpNorm (fun y => fderiv ℝ (fcomm e φ a v) y w') 2 volume).toReal ≤
        (1 + friedrichsConst φ) * Λ * ‖w'‖ * (eLpNorm v 2 volume).toReal := by
  have hvL : MemLp v 2 volume := memLp_two_of_continuous_hasCompactSupport hv.continuous hvc
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (ha1 0)
  have hF := friedrichsConst_nonneg φ
  obtain ⟨h1, h2⟩ := (CConvexGromov.Paper.lem_18_23_26 e he).1 φ a Ma Λ v ha ha0 ha1 hvL
  have hvtop : eLpNorm v 2 volume ≠ ⊤ := hvL.eLpNorm_ne_top
  refine ⟨?_, fun w' hw' => ?_⟩
  · have h1' : eLpNorm (fcomm e φ a v) 2 volume ≤
        ENNReal.ofReal (Λ * φ.rOut) * eLpNorm v 2 volume := h1
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvtop) h1'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hΛ φ.rOut_pos.le)] at this
  · obtain ⟨g, hg, hgb⟩ := h2 w' hw'
    have hg' : HasWeakDeriv w' (fcomm e φ a v) g := hg
    have hc : HasWeakDeriv w' (fcomm e φ a v) (fun y => fderiv ℝ (fcomm e φ a v) y w') :=
      hasWeakDeriv_of_contDiff ((contDiff_fcomm e φ ha hv hvc).of_le (by simp))
        (hasCompactSupport_fcomm e φ a hvc) w'
    rw [eLpNorm_congr_ae (hc.ae_unique hg')]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvtop) hgb
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (mul_nonneg (mul_nonneg (by linarith) hΛ) (norm_nonneg _))] at this

/-- The key identity:
`J (divB B ψ) = divB B (J ψ) - ∑_i ∑_j D_{b_i} [coefB B i j, J] (D_{b_j} ψ)`. -/
theorem tmoll_divB (e : E) (φ : ContDiffBump (0 : E)) {B : E → E →L[ℝ] E}
    (hB : ContDiff ℝ ∞ B) {ψ : E → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (y : E) :
    tmoll e φ (divB B ψ) y = divB B (tmoll e φ ψ) y -
      ∑ i, ∑ j, fderiv ℝ (fcomm e φ (coefB B i j)
        (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j))) y (stdOrthonormalBasis ℝ E i) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hD : ∀ j, ContDiff ℝ ∞ (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j)) :=
    fun j => contDiff_fderiv_apply_top hψ _
  have hDc : ∀ j, HasCompactSupport (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j)) :=
    fun j => hasCompactSupport_fderiv_apply hψc _
  have hJψ : ContDiff ℝ ∞ (tmoll e φ ψ) := contDiff_tmoll e φ hψ hψc
  have hfl1 : ∀ i, ContDiff ℝ 1 (flux B ψ i) := fun i => (contDiff_flux hB hψ i).of_le (by simp)
  have h1 : tmoll e φ (divB B ψ) y =
      ∑ i, fderiv ℝ (tmoll e φ (flux B ψ i)) y (stdOrthonormalBasis ℝ E i) := by
    rw [divB_eq_flux, tmoll_finset_sum e φ Finset.univ
      (fun i _ => continuous_fderiv_apply_of_contDiff (hfl1 i) (stdOrthonormalBasis ℝ E i)) y]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (fderiv_tmoll_apply e φ (hfl1 i) (hasCompactSupport_flux B hψc i) y _).symm
  have h2 : ∀ i, tmoll e φ (flux B ψ i) = fun x => flux B (tmoll e φ ψ) i x -
      ∑ j, fcomm e φ (coefB B i j) (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j)) x := by
    intro i
    funext x
    have hs : tmoll e φ (flux B ψ i) x = ∑ j, tmoll e φ
        (fun z => coefB B i j z * fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j)) x :=
      tmoll_finset_sum e φ Finset.univ
        (fun j _ => ((contDiff_coefB hB i j).mul (hD j)).continuous) x
    rw [hs]
    show ∑ j, tmoll e φ (fun z => coefB B i j z * fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j)) x =
      (∑ j, coefB B i j x * fderiv ℝ (tmoll e φ ψ) x (stdOrthonormalBasis ℝ E j)) -
      ∑ j, (coefB B i j x * tmoll e φ (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j)) x -
        tmoll e φ (fun z => coefB B i j z * fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j)) x)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_tmoll_apply e φ hψ1 hψc x (stdOrthonormalBasis ℝ E j)]
    ring
  have h3 : ∀ i, fderiv ℝ (tmoll e φ (flux B ψ i)) y (stdOrthonormalBasis ℝ E i) =
      fderiv ℝ (flux B (tmoll e φ ψ) i) y (stdOrthonormalBasis ℝ E i) -
      ∑ j, fderiv ℝ (fcomm e φ (coefB B i j)
        (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j))) y (stdOrthonormalBasis ℝ E i) := by
    intro i
    rw [h2 i]
    have hd1 : DifferentiableAt ℝ (flux B (tmoll e φ ψ) i) y :=
      ((contDiff_flux hB hJψ i).differentiable (by simp)) y
    have hd2 : ∀ j ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
        DifferentiableAt ℝ (fcomm e φ (coefB B i j)
          (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j))) y := fun j _ =>
      ((contDiff_fcomm e φ (contDiff_coefB hB i j) (hD j) (hDc j)).differentiable (by simp)) y
    rw [fderiv_fun_sub hd1 (DifferentiableAt.fun_sum hd2), fderiv_fun_sum hd2]
    simp only [_root_.sub_apply, _root_.sum_apply]
  rw [h1, divB_eq_flux]
  simp only [h3]
  rw [Finset.sum_sub_distrib]

/-- `J` preserves the support in the open half-space `{⟨y,e⟩ < 0}`. -/
theorem tsupport_tmoll_subset_halfspace {e : E} (he : ‖e‖ = 1) (φ : ContDiffBump (0 : E))
    {ψ : E → ℂ} (hψc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ {y | inner ℝ y e < 0}) :
    tsupport (tmoll e φ ψ) ⊆ {y | inner ℝ y e < 0} := by
  have hcont : Continuous (fun z : E => inner ℝ z e) := continuous_id.inner continuous_const
  obtain ⟨c, hc, hcS⟩ : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ tsupport ψ, inner ℝ z e ≤ -c := by
    rcases (tsupport ψ).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun z hz => by rw [h0] at hz; exact absurd hz (Set.notMem_empty z)⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hψc.isCompact.exists_isMaxOn hne hcont.continuousOn
      have h0 : inner ℝ z₀ e < 0 := hs hz₀
      refine ⟨-inner ℝ z₀ e, by linarith, fun z hz => ?_⟩
      have := isMaxOn_iff.mp hmax z hz
      simpa using this
  have hsub : tsupport (tmoll e φ ψ) ⊆ {y | inner ℝ y e ≤ -c} := by
    refine closure_minimal (fun y hy => ?_) (isClosed_le hcont continuous_const)
    by_contra hyn
    apply hy
    refine tmoll_eq_zero_of_forall φ he ψ y fun z hz _ => ?_
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    apply hyn
    show inner ℝ y e ≤ -c
    rw [← hz]
    exact hcS z hmem
  intro y hy
  have h' : inner ℝ y e ≤ -c := hsub hy
  show inner ℝ y e < 0
  linarith

theorem gradL2_tmoll_le (e : E) (φ : ContDiffBump (0 : E)) {ψ : E → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) : gradL2 (tmoll e φ ψ) ≤ gradL2 ψ := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  unfold gradL2
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have hm := memLp_fderiv_apply hψ1 hψc (stdOrthonormalBasis ℝ E i)
  simp only [fderiv_tmoll_apply e φ hψ1 hψc]
  rw [integral_norm_sq_eq_eLpNorm (tmoll_memLp e φ hm), integral_norm_sq_eq_eLpNorm hm]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_tmoll_le e φ hm)) 2

theorem sqrt_integral_norm_sq_tmoll_le (e : E) (φ : ContDiffBump (0 : E)) {ψ : E → ℂ}
    (hψL : MemLp ψ 2 volume) :
    Real.sqrt (∫ y, ‖tmoll e φ ψ y‖ ^ 2) ≤ Real.sqrt (∫ y, ‖ψ y‖ ^ 2) := by
  refine Real.sqrt_le_sqrt ?_
  rw [integral_norm_sq_eq_eLpNorm (tmoll_memLp e φ hψL), integral_norm_sq_eq_eLpNorm hψL]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hψL.eLpNorm_ne_top (eLpNorm_tmoll_le e φ hψL)) 2

theorem eLpNorm_fderiv_std_le_gradL2 {ψ : E → ℂ} (hψ1 : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (j : Fin (Module.finrank ℝ E)) :
    (eLpNorm (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j)) 2 volume).toReal ≤
      gradL2 ψ := by
  unfold gradL2
  refine Real.le_sqrt_of_sq_le ?_
  rw [← integral_norm_sq_eq_eLpNorm (memLp_fderiv_apply hψ1 hψc _)]
  exact Finset.single_le_sum
    (f := fun i => ∫ y, ‖fderiv ℝ ψ y (stdOrthonormalBasis ℝ E i)‖ ^ 2)
    (fun i _ => integral_nonneg fun y => by positivity) (Finset.mem_univ j)

/-- The bound for one commutator term `∫ N · D_u [a, J] v`, `‖u‖ ≤ 1`, from `(α)` and the
Friedrichs bounds. -/
theorem norm_integral_mul_fderiv_fcomm_le (e : E) (he : ‖e‖ = 1)
    (N : E → ℂ) (hN : MemLp N 2 volume)
    (m : ℕ) (G₀ : E → ℂ) (G : Fin m → E → ℂ) (w : Fin m → E)
    (hG₀ : MemLp G₀ 2 volume) (hG : ∀ i, MemLp (G i) 2 volume)
    (hw : ∀ i, inner ℝ (w i) e = 0)
    (hα : ∀ θ : E → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ∫ y, N y * fderiv ℝ θ y e =
        (∫ y, G₀ y * θ y) + ∑ i, ∫ y, G i y * fderiv ℝ θ y (w i))
    (φ : ContDiffBump (0 : E)) (hφ1 : φ.rOut ≤ 1) (CF : ℝ) (hCF : friedrichsConst φ ≤ CF)
    {a v : E → ℂ} {MB : ℝ} (ha : ContDiff ℝ ∞ a) (ha0 : ∀ y, ‖a y‖ ≤ MB)
    (ha1 : ∀ y, ‖fderiv ℝ a y‖ ≤ MB) (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (u : E) (hu : ‖u‖ ≤ 1) :
    ‖∫ y, N y * fderiv ℝ (fcomm e φ a v) y u‖ ≤
      ((eLpNorm N 2 volume).toReal + (eLpNorm G₀ 2 volume).toReal +
        ∑ l, (eLpNorm (G l) 2 volume).toReal * ‖w l‖) * ((1 + |CF|) * MB) *
        (eLpNorm v 2 volume).toReal := by
  have hR : ContDiff ℝ ∞ (fcomm e φ a v) := contDiff_fcomm e φ ha hv hvc
  have hRc : HasCompactSupport (fcomm e φ a v) := hasCompactSupport_fcomm e φ a hvc
  have hR1 : ContDiff ℝ 1 (fcomm e φ a v) := hR.of_le (by simp)
  have hRL : MemLp (fcomm e φ a v) 2 volume :=
    memLp_two_of_continuous_hasCompactSupport hR.continuous hRc
  have hdL : ∀ u' : E, MemLp (fun y => fderiv ℝ (fcomm e φ a v) y u') 2 volume :=
    fun u' => memLp_fderiv_apply hR1 hRc u'
  have hMB : 0 ≤ MB := (norm_nonneg _).trans (ha0 0)
  have hF := friedrichsConst_nonneg φ
  have hFC : friedrichsConst φ ≤ |CF| := hCF.trans (le_abs_self CF)
  set nv : ℝ := (eLpNorm v 2 volume).toReal with hnv
  have hnv0 : 0 ≤ nv := ENNReal.toReal_nonneg
  set K : ℝ := (1 + |CF|) * MB with hK
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) hMB
  obtain ⟨hb0, hb1⟩ := fcomm_bounds e he φ ha ha0 ha1 hv hvc
  -- the three basic bounds
  have hR0 : (eLpNorm (fcomm e φ a v) 2 volume).toReal ≤ K * nv := by
    refine hb0.trans ?_
    have h1 : MB * φ.rOut ≤ MB * 1 := mul_le_mul_of_nonneg_left hφ1 hMB
    have h2 : MB * 1 ≤ K := by
      rw [hK]
      nlinarith [abs_nonneg CF]
    exact mul_le_mul_of_nonneg_right (by linarith) hnv0
  have hRd : ∀ w' : E, inner ℝ w' e = 0 →
      (eLpNorm (fun y => fderiv ℝ (fcomm e φ a v) y w') 2 volume).toReal ≤ K * ‖w'‖ * nv := by
    intro w' hw'
    refine (hb1 w' hw').trans ?_
    have h1 : (1 + friedrichsConst φ) * MB ≤ K := by
      rw [hK]
      exact mul_le_mul_of_nonneg_right (by linarith) hMB
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hnv0
  -- splitting of the direction
  have hdec : ∀ y, fderiv ℝ (fcomm e φ a v) y u =
      fderiv ℝ (fcomm e φ a v) y (tproj e u) +
        ((inner ℝ e u : ℝ) : ℂ) * fderiv ℝ (fcomm e φ a v) y e := by
    intro y
    conv_lhs => rw [← tproj_add_smul (e := e) u]
    rw [map_add, map_smul, Complex.real_smul]
  have hi1 : Integrable (fun y => N y * fderiv ℝ (fcomm e φ a v) y (tproj e u)) volume :=
    hN.integrable_mul (hdL _)
  have hi2 : Integrable (fun y => N y * fderiv ℝ (fcomm e φ a v) y e) volume :=
    hN.integrable_mul (hdL _)
  have hsplit : ∫ y, N y * fderiv ℝ (fcomm e φ a v) y u =
      (∫ y, N y * fderiv ℝ (fcomm e φ a v) y (tproj e u)) +
        ((inner ℝ e u : ℝ) : ℂ) * ∫ y, N y * fderiv ℝ (fcomm e φ a v) y e := by
    rw [← integral_const_mul, ← integral_add hi1 (hi2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hdec y]
    ring
  -- first term
  have hT1 : ‖∫ y, N y * fderiv ℝ (fcomm e φ a v) y (tproj e u)‖ ≤
      (eLpNorm N 2 volume).toReal * (K * nv) := by
    refine (norm_integral_mul_le_eLpNorm hN (hdL _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine (hRd _ (inner_tproj he u)).trans ?_
    have h1 : ‖tproj e u‖ ≤ 1 := (norm_tproj_le he u).trans hu
    have : K * ‖tproj e u‖ ≤ K * 1 := mul_le_mul_of_nonneg_left h1 hK0
    nlinarith
  -- second term, by (α)
  have hT2 : ‖∫ y, N y * fderiv ℝ (fcomm e φ a v) y e‖ ≤
      ((eLpNorm G₀ 2 volume).toReal + ∑ l, (eLpNorm (G l) 2 volume).toReal * ‖w l‖) *
        (K * nv) := by
    rw [hα _ hR hRc, add_mul, Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ => ?_)))
    · exact (norm_integral_mul_le_eLpNorm hG₀ hRL).trans
        (mul_le_mul_of_nonneg_left hR0 ENNReal.toReal_nonneg)
    · refine (norm_integral_mul_le_eLpNorm (hG l) (hdL _)).trans ?_
      have h1 := hRd _ (hw l)
      have h2 : (eLpNorm (G l) 2 volume).toReal *
          (eLpNorm (fun y => fderiv ℝ (fcomm e φ a v) y (w l)) 2 volume).toReal ≤
          (eLpNorm (G l) 2 volume).toReal * (K * ‖w l‖ * nv) :=
        mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
      refine h2.trans (le_of_eq ?_)
      ring
  have hin : ‖((inner ℝ e u : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |inner ℝ e u| ≤ ‖e‖ * ‖u‖ := abs_real_inner_le_norm e u
      _ ≤ 1 * 1 := by rw [he]; exact mul_le_mul_of_nonneg_left hu zero_le_one
      _ = 1 := one_mul 1
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hT2' : ‖((inner ℝ e u : ℝ) : ℂ)‖ * ‖∫ y, N y * fderiv ℝ (fcomm e φ a v) y e‖ ≤
      1 * (((eLpNorm G₀ 2 volume).toReal + ∑ l, (eLpNorm (G l) 2 volume).toReal * ‖w l‖) *
        (K * nv)) :=
    mul_le_mul hin hT2 (norm_nonneg _) zero_le_one
  refine (add_le_add hT1 hT2').trans (le_of_eq ?_)
  ring

/-- Step 1 of `prop:R-flat-energy`: `|∫ (J N) div(B∇ψ)| ≤ M₁ (‖∇ψ‖ + ‖ψ‖₂)` with `M₁` independent
of the bump. -/
theorem energy_step1 (e : E) (he : ‖e‖ = 1) (W : Set E)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ ∞ B) (MB : ℝ) (hB1 : ∀ y, ‖B y‖ ≤ MB)
    (hB2 : ∀ y, ‖fderiv ℝ B y‖ ≤ MB)
    (N : E → ℂ) (hN : MemLp N 2 volume)
    (m : ℕ) (G₀ : E → ℂ) (G : Fin m → E → ℂ) (w : Fin m → E)
    (hG₀ : MemLp G₀ 2 volume) (hG : ∀ i, MemLp (G i) 2 volume)
    (hw : ∀ i, inner ℝ (w i) e = 0)
    (hα : ∀ θ : E → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ∫ y, N y * fderiv ℝ θ y e =
        (∫ y, G₀ y * θ y) + ∑ i, ∫ y, G i y * fderiv ℝ θ y (w i))
    (M : ℝ)
    (hβ : ∀ ψ : E → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ {y | inner ℝ y e < 0} ∩ W →
      ‖∫ y, N y * divB B ψ y‖ ≤ M * (gradL2 ψ + Real.sqrt (∫ y, ‖ψ y‖ ^ 2)))
    (CF : ℝ) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ φ : ContDiffBump (0 : E), φ.rOut ≤ 1 → friedrichsConst φ ≤ CF →
      ∀ ψ : E → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ {y | inner ℝ y e < 0} →
        Metric.cthickening φ.rOut (tsupport ψ) ⊆ W →
        ‖∫ y, tmoll e φ N y * divB B ψ y‖ ≤
          M₁ * (gradL2 ψ + Real.sqrt (∫ y, ‖ψ y‖ ^ 2)) := by
  have hMB : 0 ≤ MB := (norm_nonneg _).trans (hB1 0)
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set S : ℝ := (eLpNorm N 2 volume).toReal + (eLpNorm G₀ 2 volume).toReal +
    ∑ l, (eLpNorm (G l) 2 volume).toReal * ‖w l‖ with hS
  have hS0 : 0 ≤ S :=
    add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun l _ => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
  set c₀ : ℝ := S * ((1 + |CF|) * MB) with hc₀
  have hc₀0 : 0 ≤ c₀ := mul_nonneg hS0 (mul_nonneg (by positivity) hMB)
  set k : ℝ := d * d * c₀ with hk
  have hk0 : 0 ≤ k := mul_nonneg (mul_nonneg hd0 hd0) hc₀0
  refine ⟨|M| + k, add_nonneg (abs_nonneg M) hk0, fun φ hφ1 hCF ψ hψ hψc hsH hsW => ?_⟩
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hψL : MemLp ψ 2 volume := memLp_two_of_continuous_hasCompactSupport hψ.continuous hψc
  have hJ : ContDiff ℝ ∞ (tmoll e φ ψ) := contDiff_tmoll e φ hψ hψc
  have hJc : HasCompactSupport (tmoll e φ ψ) := hasCompactSupport_tmoll e φ hψc
  have hD : ∀ j, ContDiff ℝ ∞ (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j)) :=
    fun j => contDiff_fderiv_apply_top hψ _
  have hDc : ∀ j, HasCompactSupport (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j)) :=
    fun j => hasCompactSupport_fderiv_apply hψc _
  have hgs : 0 ≤ Real.sqrt (∫ y, ‖ψ y‖ ^ 2) := Real.sqrt_nonneg _
  have hgg : 0 ≤ gradL2 ψ := Real.sqrt_nonneg _
  -- symmetry
  have h1 : ∫ y, tmoll e φ N y * divB B ψ y = ∫ y, N y * tmoll e φ (divB B ψ) y :=
    integral_tmoll_mul e φ hN (memLp_divB hB hψ hψc)
  -- integrability of the terms
  have hiA : Integrable (fun y => N y * divB B (tmoll e φ ψ) y) volume :=
    hN.integrable_mul (memLp_divB hB hJ hJc)
  have hiT : ∀ i j, Integrable (fun y => N y * fderiv ℝ (fcomm e φ (coefB B i j)
      (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j))) y (stdOrthonormalBasis ℝ E i))
      volume := fun i j =>
    hN.integrable_mul (memLp_fderiv_apply
      ((contDiff_fcomm e φ (contDiff_coefB hB i j) (hD j) (hDc j)).of_le (by simp))
      (hasCompactSupport_fcomm e φ _ (hDc j)) _)
  have h2 : ∫ y, N y * tmoll e φ (divB B ψ) y = (∫ y, N y * divB B (tmoll e φ ψ) y) -
      ∑ i, ∑ j, ∫ y, N y * fderiv ℝ (fcomm e φ (coefB B i j)
        (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j))) y (stdOrthonormalBasis ℝ E i) := by
    simp only [tmoll_divB e φ hB hψ hψc, mul_sub, Finset.mul_sum]
    rw [integral_sub hiA
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hiT i j),
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hiT i j]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hiT i j
  -- the main term, by (β)
  have hA : ‖∫ y, N y * divB B (tmoll e φ ψ) y‖ ≤
      |M| * (gradL2 ψ + Real.sqrt (∫ y, ‖ψ y‖ ^ 2)) := by
    have hβ' := hβ (tmoll e φ ψ) hJ hJc fun y hy =>
      ⟨tsupport_tmoll_subset_halfspace he φ hψc hsH hy, hsW (tsupport_tmoll_subset φ he ψ hy)⟩
    refine hβ'.trans ?_
    have hg1 : 0 ≤ gradL2 (tmoll e φ ψ) := Real.sqrt_nonneg _
    have hs1 : 0 ≤ Real.sqrt (∫ y, ‖tmoll e φ ψ y‖ ^ 2) := Real.sqrt_nonneg _
    calc M * (gradL2 (tmoll e φ ψ) + Real.sqrt (∫ y, ‖tmoll e φ ψ y‖ ^ 2))
        ≤ |M| * (gradL2 (tmoll e φ ψ) + Real.sqrt (∫ y, ‖tmoll e φ ψ y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self M) (add_nonneg hg1 hs1)
      _ ≤ |M| * (gradL2 ψ + Real.sqrt (∫ y, ‖ψ y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add (gradL2_tmoll_le e φ hψ hψc)
            (sqrt_integral_norm_sq_tmoll_le e φ hψL)) (abs_nonneg M)
  -- the commutator terms
  have hT : ∀ i j, ‖∫ y, N y * fderiv ℝ (fcomm e φ (coefB B i j)
      (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j))) y (stdOrthonormalBasis ℝ E i)‖ ≤
      c₀ * gradL2 ψ := fun i j =>
    (norm_integral_mul_fderiv_fcomm_le e he N hN m G₀ G w hG₀ hG hw hα φ hφ1 CF hCF
      (contDiff_coefB hB i j) (norm_coefB_le hB1 i j) (norm_fderiv_coefB_le hB hB2 i j)
      (hD j) (hDc j) (stdOrthonormalBasis ℝ E i)
      (le_of_eq ((stdOrthonormalBasis ℝ E).norm_eq_one i))).trans
      (mul_le_mul_of_nonneg_left (eLpNorm_fderiv_std_le_gradL2 hψ1 hψc j) hc₀0)
  rw [h1, h2]
  refine (norm_sub_le _ _).trans ?_
  have hsum : ‖∑ i, ∑ j, ∫ y, N y * fderiv ℝ (fcomm e φ (coefB B i j)
      (fun z => fderiv ℝ ψ z (stdOrthonormalBasis ℝ E j))) y (stdOrthonormalBasis ℝ E i)‖ ≤
      k * gradL2 ψ := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => hT i j))).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hk, hd]
    ring
  refine (add_le_add hA hsum).trans ?_
  rw [add_mul, mul_add k]
  linarith [mul_nonneg hk0 hgs]

end CConvexGromov.Standard.Mkh
