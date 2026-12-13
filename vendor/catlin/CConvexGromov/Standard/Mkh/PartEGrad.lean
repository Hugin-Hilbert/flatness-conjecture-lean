-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.PartEChart
import CConvexGromov.Standard.Mkh.PartETransfer

/-!
# Gradients and traces along a normal chart (Part E)

* `sum_bilin_eq_of_resolution`: the trace of a bilinear map does not depend on the frame;
* `fderiv_fderiv_apply`: `D_w (D_v f) = D²f (w, v)`;
* `norm_clm_apply_sq_le`: `|L v|² ≤ |v|² ∑_m |L b_m|²`;
* `IsNormalChart.sqrt_integral_comp_le`, `IsNormalChart.gradL2_comp_le`: the `L²` norm and the
 gradient norm of `ψ ∘ Φ` are bounded by those of `ψ`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace of a bilinear map in an orthonormal basis equals its trace in any family `c`
which resolves the identity (`∑_k ⟨c_k, v⟩ c_k = v`). -/
theorem sum_bilin_eq_of_resolution {F ι κ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype ι] [Fintype κ] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) (c : κ → E)
    (hc : ∀ v : E, ∑ k, inner ℝ (c k) v • c k = v) (β : E →L[ℝ] E →L[ℝ] F) :
    ∑ k, β (c k) (c k) = ∑ i, β (b i) (b i) := by
  have h1 : ∀ k, β (c k) (c k) =
      ∑ i, ∑ m, (inner ℝ (b i) (c k) * inner ℝ (b m) (c k)) • β (b i) (b m) := by
    intro k
    have hk : ∑ i, inner ℝ (b i) (c k) • b i = c k := b.sum_repr' (c k)
    calc β (c k) (c k) = β (∑ i, inner ℝ (b i) (c k) • b i)
          (∑ m, inner ℝ (b m) (c k) • b m) := by rw [hk]
      _ = _ := by
          simp only [map_sum, map_smul, _root_.sum_apply,
            _root_.smul_apply, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by
            rw [mul_comm]
  have h2 : ∀ i m, ∑ k, inner ℝ (b i) (c k) * inner ℝ (b m) (c k) =
      if i = m then (1 : ℝ) else 0 := by
    intro i m
    have h := congrArg (fun v => inner ℝ (b i) v) (hc (b m))
    simp only [inner_sum, inner_smul_right] at h
    have h3 : inner ℝ (b i) (b m) = if i = m then (1 : ℝ) else 0 := by
      have := b.orthonormal
      rw [orthonormal_iff_ite] at this
      exact this i m
    rw [← h3, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_comm (b m) (c k)]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h2]
  simp

/-- `D_w (D_v f) = D²f (w, v)`. -/
theorem fderiv_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (v w : E) :
    fderiv ℝ (fun z => fderiv ℝ f z v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have h := hf.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [h.fderiv]
  simp

/-- `|L v|² ≤ |v|² ∑_m |L b_m|²` for a continuous linear map `L` and an orthonormal basis. -/
theorem norm_clm_apply_sq_le {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] F) (v : E) :
    ‖L v‖ ^ 2 ≤ ‖v‖ ^ 2 * ∑ m, ‖L (b m)‖ ^ 2 := by
  have hv : ∑ m, inner ℝ (b m) v • b m = v := b.sum_repr' v
  have h1 : ‖L v‖ ≤ ∑ m, |inner ℝ (b m) v| * ‖L (b m)‖ := by
    calc ‖L v‖ = ‖∑ m, inner ℝ (b m) v • L (b m)‖ := by
          conv_lhs => rw [← hv]
          simp only [map_sum, map_smul]
      _ ≤ ∑ m, ‖inner ℝ (b m) v • L (b m)‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun m _ => by rw [norm_smul, Real.norm_eq_abs]
  have h2 : ∑ m, |inner ℝ (b m) v| ^ 2 = ‖v‖ ^ 2 := by
    have := b.sum_sq_norm_inner_right v
    simpa [Real.norm_eq_abs] using this
  calc ‖L v‖ ^ 2 ≤ (∑ m, |inner ℝ (b m) v| * ‖L (b m)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ m, |inner ℝ (b m) v| ^ 2) * ∑ m, ‖L (b m)‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [h2]

variable [MeasurableSpace E] [BorelSpace E]
variable {ρ : E → ℝ} {p e : E} {c₀ r : ℝ} {Φ : E ≃ₜ E}

/-- `‖ψ ∘ Φ‖₂ ≤ 2 ‖ψ‖₂`. -/
theorem IsNormalChart.sqrt_integral_comp_le (hΦ : IsNormalChart ρ p e c₀ r Φ) (ψ : E → ℂ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Real.sqrt (∫ x, ‖ψ (Φ x)‖ ^ 2) ≤ 2 * Real.sqrt (∫ y, ‖ψ y‖ ^ 2) := by
  have hI : Integrable (fun y => ‖ψ y‖ ^ 2) volume :=
    (hψ.norm.pow 2).integrable_of_hasCompactSupport
      (hψc.mono' fun y hy => by_contra fun h => hy (by
        have : ψ y = 0 := image_eq_zero_of_notMem_tsupport h
        simp [this]))
  have h0 : 0 ≤ ∫ y, ‖ψ y‖ ^ 2 := integral_nonneg fun y => by positivity
  have h1 : ∫ x, ‖ψ (Φ x)‖ ^ 2 ≤ 2 * ∫ y, ‖ψ y‖ ^ 2 := by
    rw [hΦ.integral_comp_chartJ fun y => ‖ψ y‖ ^ 2, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
      smul_nonneg (hΦ.chartJ_pos y).le (by positivity)) (hI.const_mul 2)
      (Filter.Eventually.of_forall fun y => ?_)
    exact mul_le_mul_of_nonneg_right (hΦ.chartJ_le y) (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt h0]
  linarith

/-- `‖∇(ψ ∘ Φ)‖₂ ≤ C ‖∇ψ‖₂` with `C = 8 dim E + 1`. -/
theorem IsNormalChart.gradL2_comp_le (hΦ : IsNormalChart ρ p e c₀ r Φ) (ψ : E → ℂ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    gradL2 (fun x => ψ (Φ x)) ≤ (8 * (Module.finrank ℝ E : ℝ) + 1) * gradL2 ψ := by
  set b := stdOrthonormalBasis ℝ E with hb
  set G : E → ℝ := fun y => ∑ m, ‖fderiv ℝ ψ y (b m)‖ ^ 2 with hG
  have hGm : ∀ m, Continuous fun y => ‖fderiv ℝ ψ y (b m)‖ ^ 2 := fun m =>
    (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).norm).pow 2
  have hGms : ∀ m, HasCompactSupport fun y => ‖fderiv ℝ ψ y (b m)‖ ^ 2 := fun m =>
    hψc.mono' fun y hy => by_contra fun h => hy (by
      have : fderiv ℝ ψ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) h
      simp [this])
  have hGmi : ∀ m, Integrable (fun y => ‖fderiv ℝ ψ y (b m)‖ ^ 2) volume := fun m =>
    (hGm m).integrable_of_hasCompactSupport (hGms m)
  have hGi : Integrable G volume := integrable_finsetSum _ fun m _ => hGmi m
  have hG0 : ∀ y, 0 ≤ G y := fun y => Finset.sum_nonneg fun m _ => by positivity
  have hS : (gradL2 ψ) ^ 2 = ∫ y, G y := by
    unfold gradL2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun m _ => integral_nonneg fun y => by positivity),
      integral_finsetSum _ fun m _ => hGmi m]
  have hchain : ∀ x v, fderiv ℝ (fun x => ψ (Φ x)) x v = fderiv ℝ ψ (Φ x) (fderiv ℝ Φ x v) := by
    intro x v
    have h := ((hψ.differentiable (by simp) (Φ x)).hasFDerivAt).comp x (hΦ.hasFDerivAt x)
    have h' : fderiv ℝ (fun x => ψ (Φ x)) x = (fderiv ℝ ψ (Φ x)).comp (fderiv ℝ Φ x) := h.fderiv
    rw [h']
    rfl
  have hpt : ∀ i x, ‖fderiv ℝ (fun x => ψ (Φ x)) x (b i)‖ ^ 2 ≤ 4 * G (Φ x) := by
    intro i x
    rw [hchain]
    have h1 := norm_clm_apply_sq_le b (fderiv ℝ ψ (Φ x)) (fderiv ℝ Φ x (b i))
    have h2 : ‖fderiv ℝ Φ x (b i)‖ ≤ 2 := by
      calc ‖fderiv ℝ Φ x (b i)‖ ≤ ‖fderiv ℝ Φ x‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 := by rw [b.orthonormal.1 i, mul_one]; exact hΦ.fderiv_le x
    have h3 : ‖fderiv ℝ Φ x (b i)‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (fderiv ℝ Φ x (b i))]
    calc _ ≤ ‖fderiv ℝ Φ x (b i)‖ ^ 2 * G (Φ x) := h1
      _ ≤ 4 * G (Φ x) := mul_le_mul_of_nonneg_right h3 (hG0 _)
  have hGΦ : ∫ x, G (Φ x) ≤ 2 * ∫ y, G y := by
    rw [hΦ.integral_comp_chartJ G, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
      smul_nonneg (hΦ.chartJ_pos y).le (hG0 y)) (hGi.const_mul 2)
      (Filter.Eventually.of_forall fun y => ?_)
    exact mul_le_mul_of_nonneg_right (hΦ.chartJ_le y) (hG0 y)
  have hGΦi : Integrable (fun x => G (Φ x)) volume := by
    have hc : Continuous G := continuous_finset_sum _ fun m _ => hGm m
    have hs : HasCompactSupport G := hψc.mono' fun y hy => by_contra fun h => hy (by
      have : fderiv ℝ ψ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) h
      simp [hG, this])
    exact (hc.comp Φ.continuous).integrable_of_hasCompactSupport (hs.comp_homeomorph Φ)
  have hi : ∀ i, ∫ x, ‖fderiv ℝ (fun x => ψ (Φ x)) x (b i)‖ ^ 2 ≤ 8 * ∫ y, G y := by
    intro i
    calc ∫ x, ‖fderiv ℝ (fun x => ψ (Φ x)) x (b i)‖ ^ 2 ≤ ∫ x, 4 * G (Φ x) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
            (hGΦi.const_mul 4) (Filter.Eventually.of_forall fun x => hpt i x)
      _ = 4 * ∫ x, G (Φ x) := integral_const_mul _ _
      _ ≤ 8 * ∫ y, G y := by linarith
  have hIG0 : 0 ≤ ∫ y, G y := integral_nonneg hG0
  have hg0 : 0 ≤ gradL2 ψ := Real.sqrt_nonneg _
  have hd0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  unfold gradL2
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (by positivity) (Real.sqrt_nonneg _), ?_⟩
  have hsum : ∑ i, ∫ x, ‖fderiv ℝ (fun x => ψ (Φ x)) x (b i)‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * (8 * ∫ y, G y) := by
    calc _ ≤ ∑ _i : Fin (Module.finrank ℝ E), 8 * ∫ y, G y :=
          Finset.sum_le_sum fun i _ => hi i
      _ = _ := by simp
  have hgs : Real.sqrt (∑ i, ∫ y, ‖fderiv ℝ ψ y (b i)‖ ^ 2) = gradL2 ψ := rfl
  rw [hgs, mul_pow, hS]
  have : (Module.finrank ℝ E : ℝ) * 8 ≤ (8 * (Module.finrank ℝ E : ℝ) + 1) ^ 2 := by nlinarith
  calc _ ≤ (Module.finrank ℝ E : ℝ) * (8 * ∫ y, G y) := hsum
    _ = ((Module.finrank ℝ E : ℝ) * 8) * ∫ y, G y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this hIG0

end CConvexGromov.Standard.Mkh
