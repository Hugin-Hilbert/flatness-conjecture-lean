import CConvexGromov.Standard.Mkh.PartFEnergy1
import CConvexGromov.Standard.Mkh.PartFEnergy2
import CConvexGromov.Paper.S18.Lem_18_23_27

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[prop:R-flat-energy]` Uniform `H¹` bound for the mollified function. Under the hypotheses of
`thm_18_23_30`, for every bound `CF` on the Friedrichs constant there are `ε₀ > 0` and `C` such
that for every bump `φ` with `φ.rOut < ε₀` and `friedrichsConst φ ≤ CF`, the function
`J N = tmoll e φ N` has weak derivatives in all directions `u` with `‖D_u (J N)‖₂ ≤ C ‖u‖`. -/
theorem prop_18_23_29 (e : E) (he : ‖e‖ = 1) (W : Set E) (hW : IsOpen W)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ ∞ B) (MB : ℝ) (hB1 : ∀ y, ‖B y‖ ≤ MB)
    (hB2 : ∀ y, ‖fderiv ℝ B y‖ ≤ MB)
    (hBs : ∀ y ξ ζ, inner ℝ (B y ξ) ζ = inner ℝ ξ (B y ζ))
    (lam : ℝ) (hlam : 0 < lam) (hBe : ∀ y ∈ W, ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (B y ξ) ξ)
    (N : E → ℂ) (hN : MemLp N 2 volume) (K₀ : Set E) (hK₀ : IsCompact K₀) (hK₀W : K₀ ⊆ W)
    (hN0 : ∀ᵐ y, y ∉ K₀ → N y = 0) (hN1 : ∀ᵐ y, 0 < inner ℝ y e → N y = 0)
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
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, ∀ φ : ContDiffBump (0 : E), φ.rOut < ε₀ →
      friedrichsConst φ ≤ CF →
      ∀ u : E, ∃ g : E → ℂ, HasWeakDeriv u (tmoll e φ N) g ∧
        eLpNorm g 2 volume ≤ ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨δ, hδ, hδW⟩ := hK₀.exists_cthickening_subset_open hW hK₀W
  set ε₀ : ℝ := min 1 δ / 3 with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  have hε₀1 : ε₀ ≤ 1 := by
    rw [hε₀]
    linarith [min_le_left 1 δ]
  have h3 : 3 * ε₀ ≤ δ := by
    rw [hε₀]
    linarith [min_le_right 1 δ]
  obtain ⟨M₁, hM₁, hstep1⟩ :=
    energy_step1 e he W B hB MB hB1 hB2 N hN m G₀ G w hG₀ hG hw hα M hβ CF
  obtain ⟨C, hC⟩ := energy_step2 e he W hW B hB MB hB1 hBs lam hlam hBe M₁
    (eLpNorm N 2 volume).toReal hM₁ ENNReal.toReal_nonneg
  refine ⟨ε₀, hε₀pos, C, fun φ hφ hCF => ?_⟩
  have hr0 : 0 < φ.rOut := φ.rOut_pos
  have hr1 : φ.rOut ≤ 1 := hφ.le.trans hε₀1
  have hK : IsCompact (Metric.cthickening φ.rOut K₀) := hK₀.cthickening
  have hKW : Metric.cthickening φ.rOut K₀ ⊆ W :=
    (Metric.cthickening_mono (by linarith) K₀).trans hδW
  have hKU : Metric.cthickening φ.rOut K₀ ⊆ Metric.thickening (2 * ε₀) K₀ :=
    Metric.cthickening_subset_thickening' (by positivity) (by linarith) K₀
  refine hC (tmoll e φ N) (Metric.cthickening φ.rOut K₀) (Metric.thickening (2 * ε₀) K₀)
    (tmoll_memLp e φ hN) ?_ hK hKW Metric.isOpen_thickening hKU ?_ ?_ ?_ ?_
  · exact ENNReal.toReal_mono hN.eLpNorm_lt_top.ne (eLpNorm_tmoll_le e φ hN)
  · filter_upwards [tmoll_ae_eq_zero φ he hN0] with y hy hyK
    refine hy fun z hz _ => ?_
    by_contra hlt
    exact hyK (Metric.mem_cthickening_of_dist_le y z _ _ hz
      (by rw [dist_comm]; exact (not_le.mp hlt).le))
  · have hA : ∀ᵐ y, y ∉ {z : E | inner ℝ z e ≤ 0} → N y = 0 := by
      filter_upwards [hN1] with y hy hyA
      exact hy (not_le.mp hyA)
    filter_upwards [tmoll_ae_eq_zero φ he hA] with y hy hpos
    refine hy fun z hz hzy => ?_
    have hz' : inner ℝ z e ≤ 0 := hz
    rw [hzy] at hz'
    exact absurd hpos (not_lt.mpr hz')
  · exact (lem_18_23_27 e he N hN m G₀ G w hG₀ hG hw hα φ).2
  · intro ψ hψ hψc hsupp
    refine hstep1 φ hr1 hCF ψ hψ hψc (hsupp.trans Set.inter_subset_left) ?_
    calc Metric.cthickening φ.rOut (tsupport ψ)
        ⊆ Metric.cthickening φ.rOut (Metric.thickening (2 * ε₀) K₀) :=
          Metric.cthickening_subset_of_subset _ (hsupp.trans Set.inter_subset_right)
      _ ⊆ Metric.cthickening (φ.rOut + 2 * ε₀) K₀ :=
          Metric.cthickening_thickening_subset hr0.le _ _
      _ ⊆ Metric.cthickening δ K₀ := Metric.cthickening_mono (by linarith) K₀
      _ ⊆ W := hδW

end CConvexGromov.Paper
