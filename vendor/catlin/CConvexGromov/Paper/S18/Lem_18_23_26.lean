-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.PartFTang
import CConvexGromov.Standard.Mkh.PartFHardy
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov.Standard.Mkh MeasureTheory Filter Topology Function
open scoped ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The commutator of multiplication by a bounded Lipschitz function `a` with the average of
translates along `tproj e` with a continuous compactly supported kernel `k`:
`‖a·A_k v - A_k (a v)‖₂ ≤ (∫ Λ |τ| |k(τ)| dτ) ‖v‖₂`. -/
theorem commutator_kernel_bound {e : E} (he : ‖e‖ = 1) {k : E → ℝ} (hkc : Continuous k)
    (hks : HasCompactSupport k) {a : E → ℂ} (hac : Continuous a) {Ma Λ : ℝ}
    (ha0 : ∀ y, ‖a y‖ ≤ Ma) (haL : ∀ y z, ‖a y - a z‖ ≤ Λ * ‖y - z‖) {v : E → ℂ}
    (hv : MemLp v 2 volume) :
    eLpNorm (fun y => a y * tavg (tproj e) k v y - tavg (tproj e) k (fun z => a z * v z) y)
        2 volume ≤
      ENNReal.ofReal (∫ τ, Λ * ‖τ‖ * |k τ|) * eLpNorm v 2 volume := by
  have hΛ : 0 ≤ Λ := by
    have h := haL e 0
    rw [sub_zero, he, mul_one] at h
    exact (norm_nonneg _).trans h
  have hk : Integrable k volume := hkc.integrable_of_hasCompactSupport hks
  have hkm : Measurable k := hkc.measurable
  have hav : MemLp (fun z => a z * v z) 2 volume :=
    MemLp.of_le_mul (c := Ma) hv (hac.aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha0 y) (norm_nonneg _))
  set K : E → E → ℂ := fun y τ => (k τ : ℂ) * (a y - a (y - tproj e τ)) with hK
  have hKc : Continuous (fun p : E × E => (k p.2 : ℂ) * (a p.1 - a (p.1 - tproj e p.2))) :=
    (Complex.continuous_ofReal.comp (hkc.comp continuous_snd)).mul
      ((hac.comp continuous_fst).sub
        (hac.comp (continuous_fst.sub ((tproj e).continuous.comp continuous_snd))))
  have hKm : Measurable (uncurry K) := hKc.measurable
  have hκc : Continuous (fun τ : E => Λ * ‖τ‖ * |k τ|) :=
    (continuous_const.mul continuous_norm).mul hkc.abs
  have hκs : HasCompactSupport (fun τ : E => Λ * ‖τ‖ * |k τ|) := by
    refine hks.mono' fun τ hτ => subset_tsupport _ ?_
    intro h0
    apply hτ
    have : k τ = 0 := h0
    simp [this]
  have hκ : Integrable (fun τ : E => Λ * ‖τ‖ * |k τ|) volume :=
    hκc.integrable_of_hasCompactSupport hκs
  have hbound : ∀ y τ, ‖K y τ‖ ≤ Λ * ‖τ‖ * |k τ| := by
    intro y τ
    have h1 : ‖a y - a (y - tproj e τ)‖ ≤ Λ * ‖τ‖ := by
      refine (haL y (y - tproj e τ)).trans ?_
      rw [sub_sub_cancel]
      exact mul_le_mul_of_nonneg_left (norm_tproj_le he τ) hΛ
    rw [hK, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hschur := schur_bound (tproj e) hKm hκ hbound hv
  have hae : (fun y => a y * tavg (tproj e) k v y - tavg (tproj e) k (fun z => a z * v z) y)
      =ᵐ[volume] fun y => ∫ τ, K y τ * v (y - tproj e τ) := by
    filter_upwards [tavg_ae_integrable (tproj e) hkm hk hv,
      tavg_ae_integrable (tproj e) hkm hk hav] with y h1 h2
    simp only [tavg]
    rw [← integral_const_mul, ← integral_sub (h1.const_mul (a y)) h2]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [hK, Complex.real_smul]
    ring
  rw [eLpNorm_congr_ae hae]
  exact hschur.2

/-- `[lem:R-friedrichs]` Friedrichs commutator bound. Let `a` be smooth, bounded, with
`‖∇a‖ ≤ Λ`, and `[a,J]v = a·Jv - J(a v)` for `v ∈ L²`, `J = tmoll e φ`, `ε = φ.rOut`. Then
`‖[a,J]v‖₂ ≤ Λ ε ‖v‖₂`, and for `w ⟂ e` the commutator has a weak derivative along `w` with
`‖D_w [a,J]v‖₂ ≤ (1 + C_F) Λ ‖w‖ ‖v‖₂`, `C_F = friedrichsConst φ = ∫ |τ| |∇η(τ)| dτ`.
The constant `C_F` is scale invariant: there are bumps of every radius with the same bound. -/
theorem lem_18_23_26 (e : E) (he : ‖e‖ = 1) :
    (∀ (φ : ContDiffBump (0 : E)) (a : E → ℂ) (Ma Λ : ℝ) (v : E → ℂ), ContDiff ℝ ∞ a →
      (∀ y, ‖a y‖ ≤ Ma) → (∀ y, ‖fderiv ℝ a y‖ ≤ Λ) → MemLp v 2 volume →
      eLpNorm (fun y => a y * tmoll e φ v y - tmoll e φ (fun z => a z * v z) y) 2 volume ≤
        ENNReal.ofReal (Λ * φ.rOut) * eLpNorm v 2 volume ∧
      ∀ w : E, inner ℝ w e = 0 → ∃ g : E → ℂ,
        HasWeakDeriv w (fun y => a y * tmoll e φ v y - tmoll e φ (fun z => a z * v z) y) g ∧
        eLpNorm g 2 volume ≤
          ENNReal.ofReal ((1 + friedrichsConst φ) * Λ * ‖w‖) * eLpNorm v 2 volume) ∧
    (∃ C : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ φ : ContDiffBump (0 : E), φ.rOut = ε ∧ friedrichsConst φ ≤ C) := by
  refine ⟨fun φ a Ma Λ v ha ha0 ha1 hv => ?_, exists_bump_friedrichsConst_le⟩
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (ha1 0)
  have ha1' : ContDiff ℝ 1 a := ha.of_le (by simp)
  have hac : Continuous a := ha.continuous
  have hadiff : Differentiable ℝ a := ha1'.differentiable one_ne_zero
  have haL : ∀ y z, ‖a y - a z‖ ≤ Λ * ‖y - z‖ := fun y z =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (fun x _ => hadiff x)
      (fun x _ => ha1 x) convex_univ (Set.mem_univ z) (Set.mem_univ y)
  have hav : MemLp (fun z => a z * v z) 2 volume :=
    MemLp.of_le_mul (c := Ma) hv (hac.aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha0 y) (norm_nonneg _))
  constructor
  · -- the `L²` bound of the commutator
    have h := commutator_kernel_bound he (φ.continuous_normed (μ := (volume : Measure E)))
      (φ.hasCompactSupport_normed (μ := (volume : Measure E))) hac ha0 haL hv
    refine h.trans ?_
    gcongr
    have hI : Integrable (fun τ : E => Λ * φ.rOut * φ.normed (volume : Measure E) τ) volume :=
      φ.integrable_normed.const_mul _
    have hκc : Continuous (fun τ : E => Λ * ‖τ‖ * |φ.normed (volume : Measure E) τ|) :=
      (continuous_const.mul continuous_norm).mul φ.continuous_normed.abs
    have hκs : HasCompactSupport (fun τ : E => Λ * ‖τ‖ * |φ.normed (volume : Measure E) τ|) := by
      refine (φ.hasCompactSupport_normed (μ := (volume : Measure E))).mono'
        fun τ hτ => subset_tsupport _ ?_
      intro h0
      apply hτ
      have : φ.normed (volume : Measure E) τ = 0 := h0
      simp [this]
    have hle : ∫ τ, Λ * ‖τ‖ * |φ.normed (volume : Measure E) τ| ≤
        ∫ τ, Λ * φ.rOut * φ.normed (volume : Measure E) τ := by
      refine integral_mono (hκc.integrable_of_hasCompactSupport hκs) hI fun τ => ?_
      show Λ * ‖τ‖ * |φ.normed (volume : Measure E) τ| ≤ Λ * φ.rOut * φ.normed volume τ
      rw [abs_of_nonneg (φ.nonneg_normed τ)]
      by_cases hτ : ‖τ‖ < φ.rOut
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ.le hΛ)
          (φ.nonneg_normed τ)
      · simp [normed_eq_zero_of_le φ (not_lt.mp hτ)]
    refine hle.trans_eq ?_
    rw [integral_const_mul, φ.integral_normed, mul_one]
  · -- the weak derivative along `w ⟂ e`
    intro w hw
    have hJ := hasWeakDeriv_tmoll_tangential φ he hw hv
    have hJa := hasWeakDeriv_tmoll_tangential φ he hw hav
    have hprod := HasWeakDeriv.mul_left ha ha0 ha1 hJ
    have hsub := hprod.sub hJa
    refine ⟨_, hsub, ?_⟩
    have hda : Continuous (fun y => fderiv ℝ a y w) :=
      (ha1'.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hJv : MemLp (tmoll e φ v) 2 volume := tmoll_memLp e φ hv
    -- split into the commutator with the kernel `D_w η` and the term `(D_w a) J v`
    have hsplit : (fun y => a y * tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ w) v y +
          fderiv ℝ a y w * tmoll e φ v y -
          tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ w) (fun z => a z * v z) y) =
        (fun y => a y * tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ w) v y -
          tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ w) (fun z => a z * v z) y) +
        (fun y => fderiv ℝ a y w * tmoll e φ v y) := by
      funext y
      simp only [Pi.add_apply]
      ring
    rw [hsplit]
    have hCF0 : 0 ≤ friedrichsConst φ :=
      integral_nonneg fun τ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hw0 : 0 ≤ Λ * ‖w‖ := mul_nonneg hΛ (norm_nonneg _)
    -- first term
    have h1 := commutator_kernel_bound he (continuous_dnormed φ w) (hasCompactSupport_dnormed φ w)
      hac ha0 haL hv
    have hdηc : Continuous (fun τ : E => fderiv ℝ (φ.normed (volume : Measure E)) τ) :=
      (φ.contDiff_normed (n := 1)).continuous_fderiv one_ne_zero
    have hFc : Continuous (fun τ : E => ‖τ‖ * ‖fderiv ℝ (φ.normed (volume : Measure E)) τ‖) :=
      continuous_norm.mul hdηc.norm
    have hFs : HasCompactSupport
        (fun τ : E => ‖τ‖ * ‖fderiv ℝ (φ.normed (volume : Measure E)) τ‖) := by
      refine ((φ.hasCompactSupport_normed (μ := (volume : Measure E))).fderiv ℝ).mono'
        fun τ hτ => subset_tsupport _ ?_
      intro h0
      apply hτ
      have : fderiv ℝ (φ.normed (volume : Measure E)) τ = 0 := h0
      simp [this]
    have hFi : Integrable
        (fun τ : E => ‖τ‖ * ‖fderiv ℝ (φ.normed (volume : Measure E)) τ‖) volume :=
      hFc.integrable_of_hasCompactSupport hFs
    have hκc : Continuous
        (fun τ : E => Λ * ‖τ‖ * |fderiv ℝ (φ.normed (volume : Measure E)) τ w|) :=
      (continuous_const.mul continuous_norm).mul (continuous_dnormed φ w).abs
    have hκs : HasCompactSupport
        (fun τ : E => Λ * ‖τ‖ * |fderiv ℝ (φ.normed (volume : Measure E)) τ w|) := by
      refine (hasCompactSupport_dnormed φ w).mono' fun τ hτ => subset_tsupport _ ?_
      intro h0
      apply hτ
      have : fderiv ℝ (φ.normed (volume : Measure E)) τ w = 0 := h0
      simp [this]
    have hint : ∫ τ, Λ * ‖τ‖ * |fderiv ℝ (φ.normed (volume : Measure E)) τ w| ≤
        Λ * ‖w‖ * friedrichsConst φ := by
      have hle : ∫ τ, Λ * ‖τ‖ * |fderiv ℝ (φ.normed (volume : Measure E)) τ w| ≤
          ∫ τ, Λ * ‖w‖ * (‖τ‖ * ‖fderiv ℝ (φ.normed (volume : Measure E)) τ‖) := by
        refine integral_mono (hκc.integrable_of_hasCompactSupport hκs) (hFi.const_mul _)
          fun τ => ?_
        show Λ * ‖τ‖ * |fderiv ℝ (φ.normed (volume : Measure E)) τ w| ≤
          Λ * ‖w‖ * (‖τ‖ * ‖fderiv ℝ (φ.normed (volume : Measure E)) τ‖)
        have h2 : |fderiv ℝ (φ.normed (volume : Measure E)) τ w| ≤
            ‖fderiv ℝ (φ.normed (volume : Measure E)) τ‖ * ‖w‖ :=
          (fderiv ℝ (φ.normed (volume : Measure E)) τ).le_opNorm w
        calc Λ * ‖τ‖ * |fderiv ℝ (φ.normed (volume : Measure E)) τ w|
            ≤ Λ * ‖τ‖ * (‖fderiv ℝ (φ.normed (volume : Measure E)) τ‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg hΛ (norm_nonneg _))
          _ = Λ * ‖w‖ * (‖τ‖ * ‖fderiv ℝ (φ.normed (volume : Measure E)) τ‖) := by ring
      refine hle.trans_eq ?_
      rw [integral_const_mul]
      rfl
    have h1' : eLpNorm (fun y => a y * tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ w) v y -
          tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ w) (fun z => a z * v z) y)
        2 volume ≤ ENNReal.ofReal (Λ * ‖w‖ * friedrichsConst φ) * eLpNorm v 2 volume :=
      h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hint) _)
    -- second term
    have h2 : eLpNorm (fun y => fderiv ℝ a y w * tmoll e φ v y) 2 volume ≤
        ENNReal.ofReal (Λ * ‖w‖) * eLpNorm v 2 volume := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := Λ * ‖w‖) (g := tmoll e φ v)
        (ae_of_all _ fun y => ?_) 2).trans
        (mul_le_mul_right (eLpNorm_tmoll_le e φ hv) _)
      show ‖fderiv ℝ a y w * tmoll e φ v y‖ ≤ Λ * ‖w‖ * ‖tmoll e φ v y‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (((fderiv ℝ a y).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (ha1 y) (norm_nonneg _))) (norm_nonneg _)
    have hm := (hac.aestronglyMeasurable.mul hJ.2.1.aestronglyMeasurable).sub
      hJa.2.1.aestronglyMeasurable
    refine (eLpNorm_add_le hm (hda.aestronglyMeasurable.mul hJv.aestronglyMeasurable)
      (by norm_num)).trans ((add_le_add h1' h2).trans_eq ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hw0 hCF0) hw0]
    congr 2
    ring

end CConvexGromov.Paper
