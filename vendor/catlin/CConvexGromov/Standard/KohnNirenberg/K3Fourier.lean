import CConvexGromov.Standard.KohnNirenberg.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.LpSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Fourier side of node 18.27.3 (a subelliptic gain is at most one)

* `k3_fourier_testFnToL2_ae`: the `L²` Fourier transform of a smooth compactly supported
 function is its Fourier integral.
* `k3_fourier_char_mul`: modulation by `𝐞 ⟪x, a⟫` shifts the Fourier transform by `a`.
* `k3_peetre`: Peetre's inequality `(1+|η+a|²)^{-s} ≤ 2^s (1+|a|²)^{-s} (1+|η|²)^s`.
* `k3_lintegral_weight_fourier_lt_top`: test functions have finite `H^s` norms.
* `k3_sobolevNormSqFn_neg_le`: the `H^{-s}` norm of a modulated test function decays like
 `(1+|a|²)^{-s}`.
* `k3_restr_lower`: duality lower bound `‖u_I‖⁴ ≤ ‖u‖²_{H^s(D)} ‖u_I‖²_{H^{-s}}`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap Real

variable {n : ℕ}

/-- The `L²` Fourier transform of a smooth compactly supported function is a.e. its Fourier
integral. -/
theorem k3_fourier_testFnToL2_ae {h : Cn n → ℂ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ((𝓕 (testFnToL2 hs.continuous hc) : L2Fn n) : Cn n → ℂ) =ᵐ[volume] 𝓕 h := by
  set S : 𝓢(Cn n, ℂ) := hc.toSchwartzMap hs
  have hS : testFnToL2 hs.continuous hc = S.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [coeFn_testFnToL2 hs.continuous hc, S.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2]
    rfl
  rw [hS, SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 S).coeFn_toLp 2 volume] with x hx
  rw [hx, SchwartzMap.fourier_coe]
  rfl

/-- The character `x ↦ 𝐞 ⟪x, a⟫ = exp(2πi ⟪x, a⟫)`. -/
noncomputable def k3Char (a : Cn n) (x : Cn n) : ℂ := (𝐞 (⟪x, a⟫_ℝ) : ℂ)

/-- Modulation shifts the Fourier transform. -/
theorem k3_fourier_char_mul (a : Cn n) (h : Cn n → ℂ) (w : Cn n) :
    𝓕 (fun x => k3Char a x * h x) w = 𝓕 h (w - a) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  congr 1
  ext v
  simp only [k3Char, Circle.smul_def, smul_eq_mul]
  rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_right]
  congr 3
  ring

/-- Peetre's inequality. -/
theorem k3_peetre {s : ℝ} (hs : 0 ≤ s) (η a : Cn n) :
    (1 + ‖η + a‖ ^ 2) ^ (-s) ≤ 2 ^ s * (1 + ‖a‖ ^ 2) ^ (-s) * (1 + ‖η‖ ^ 2) ^ s := by
  have hA : 0 < 1 + ‖a‖ ^ 2 := by positivity
  have hB : 0 < 1 + ‖η + a‖ ^ 2 := by positivity
  have hC : 0 < 1 + ‖η‖ ^ 2 := by positivity
  have hkey : 1 + ‖a‖ ^ 2 ≤ 2 * ((1 + ‖η + a‖ ^ 2) * (1 + ‖η‖ ^ 2)) := by
    have h1 : ‖a‖ ≤ ‖η + a‖ + ‖η‖ := by
      calc ‖a‖ = ‖(η + a) - η‖ := by congr 1; abel
        _ ≤ ‖η + a‖ + ‖η‖ := norm_sub_le _ _
    have h2 : ‖a‖ ^ 2 ≤ (‖η + a‖ + ‖η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [norm_nonneg a, norm_nonneg (η + a), norm_nonneg η, sq_nonneg (‖η + a‖ - ‖η‖),
      mul_nonneg (sq_nonneg ‖η + a‖) (sq_nonneg ‖η‖)]
  have hp := Real.rpow_le_rpow hA.le hkey hs
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hB.le hC.le] at hp
  have hAs : 0 < (1 + ‖a‖ ^ 2) ^ s := Real.rpow_pos_of_pos hA s
  have hBs : 0 < (1 + ‖η + a‖ ^ 2) ^ s := Real.rpow_pos_of_pos hB s
  rw [Real.rpow_neg hB.le, Real.rpow_neg hA.le]
  calc ((1 + ‖η + a‖ ^ 2) ^ s)⁻¹
      = (1 + ‖a‖ ^ 2) ^ s * ((1 + ‖a‖ ^ 2) ^ s)⁻¹ * ((1 + ‖η + a‖ ^ 2) ^ s)⁻¹ := by
        field_simp
    _ ≤ (2 ^ s * ((1 + ‖η + a‖ ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ s)) * ((1 + ‖a‖ ^ 2) ^ s)⁻¹ *
          ((1 + ‖η + a‖ ^ 2) ^ s)⁻¹ := by gcongr
    _ = 2 ^ s * ((1 + ‖a‖ ^ 2) ^ s)⁻¹ * (1 + ‖η‖ ^ 2) ^ s := by
        field_simp

/-- Smooth compactly supported functions have finite `H^s` norms. -/
theorem k3_lintegral_weight_fourier_lt_top {h : Cn n → ℂ} (hs : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (s : ℝ) :
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 h ξ‖ₑ ^ 2 < ⊤ := by
  set S : 𝓢(Cn n, ℂ) := hc.toSchwartzMap hs
  set G : 𝓢(Cn n, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ : Cn n => (1 + ‖ξ‖ ^ 2) ^ (s / 2)) (𝓕 S)
  have hG : ∀ ξ, G ξ = (1 + ‖ξ‖ ^ 2) ^ (s / 2) • 𝓕 h ξ := by
    intro ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Cn n) (s / 2)),
      SchwartzMap.fourier_coe]
    rfl
  have hfin := L2Fn.lintegral_enorm_sq (G.toLp 2 volume : L2Fn n)
  have heq : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 h ξ‖ₑ ^ 2 =
      ∫⁻ ξ, ‖((G.toLp 2 volume : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [G.coeFn_toLp 2 volume] with ξ hξ
    rw [hξ, hG, enorm_smul, mul_pow]
    congr 1
    have hpos : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by positivity
    rw [Real.enorm_eq_ofReal hpos, ← ENNReal.ofReal_pow hpos,
      ← Real.rpow_mul_natCast (by positivity)]
    congr 2
    push_cast
    ring
  rw [heq, hfin]
  exact ENNReal.ofReal_lt_top

/-- The `H^{-s}` norm of a test function whose Fourier transform is that of `h` shifted by `a`
is at most `2^s (1+|a|²)^{-s}` times the `H^s` norm of `h`. -/
theorem k3_sobolevNormSqFn_neg_le {h φ : Cn n → ℂ} (hφs : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (a : Cn n) (hshift : ∀ ξ, 𝓕 φ ξ = 𝓕 h (ξ - a))
    {s : ℝ} (hs : 0 ≤ s) :
    sobolevNormSqFn (-s) 0 (testFnToL2 hφs.continuous hφc) ≤
      ENNReal.ofReal (2 ^ s * (1 + ‖a‖ ^ 2) ^ (-s)) *
        ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 h ξ‖ₑ ^ 2 := by
  unfold sobolevNormSqFn
  have h1 : ∫⁻ ξ, ENNReal.ofReal (sobolevWeight (-s) 0 ξ) *
        ‖((𝓕 (testFnToL2 hφs.continuous hφc) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (-s)) * ‖𝓕 h (ξ - a)‖ₑ ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [k3_fourier_testFnToL2_ae hφs hφc] with ξ hξ
    rw [hξ, hshift, sobolevWeight_zero_right]
  rw [h1, ← lintegral_add_right_eq_self _ a, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  simp only [add_sub_cancel_right]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact k3_peetre hs ξ a

/-- Cauchy–Schwarz on the Fourier side: if `⟪f, g⟫ = ⟪g, g⟫` then
`‖g‖⁴ ≤ ‖f‖²_{H^s} ‖g‖²_{H^{-s}}`. -/
theorem k3_norm_pow_four_le {f g : L2Fn n} (s : ℝ) (hfg : ⟪f, g⟫_ℂ = ⟪g, g⟫_ℂ) :
    ENNReal.ofReal (‖g‖ ^ 4) ≤ sobolevNormSqFn s 0 f * sobolevNormSqFn (-s) 0 g := by
  set F : Cn n → ℂ := ((𝓕 f : L2Fn n) : Cn n → ℂ)
  set G : Cn n → ℂ := ((𝓕 g : L2Fn n) : Cn n → ℂ)
  set W : Cn n → ℝ := fun ξ => (1 + ‖ξ‖ ^ 2) ^ s
  have hWpos : ∀ ξ, 0 < W ξ := fun ξ => Real.rpow_pos_of_pos (by positivity) s
  have hW' : ∀ ξ, (1 + ‖ξ‖ ^ 2) ^ (-s) = (W ξ)⁻¹ := fun ξ =>
    Real.rpow_neg (by positivity) s
  set f₁ : Cn n → ℝ≥0∞ := fun ξ => ENNReal.ofReal (Real.sqrt (W ξ)) * ‖F ξ‖ₑ
  set g₁ : Cn n → ℝ≥0∞ := fun ξ => ENNReal.ofReal (Real.sqrt (W ξ)⁻¹) * ‖G ξ‖ₑ
  have hWm : Measurable W := by
    have : Continuous W := by
      refine Continuous.rpow_const (by fun_prop) fun ξ => Or.inl (by positivity)
    exact this.measurable
  have hf₁ : AEMeasurable f₁ volume :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hWm)).aemeasurable.mul
      (Lp.aestronglyMeasurable (𝓕 f : L2Fn n)).enorm
  have hg₁ : AEMeasurable g₁ volume :=
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_sqrt.measurable.comp hWm.inv)).aemeasurable.mul
      (Lp.aestronglyMeasurable (𝓕 g : L2Fn n)).enorm
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hf₁ hg₁
  have hfg₁ : ∀ ξ, (f₁ * g₁) ξ = ‖F ξ‖ₑ * ‖G ξ‖ₑ := by
    intro ξ
    simp only [Pi.mul_apply, f₁, g₁]
    have hs1 : Real.sqrt (W ξ) * Real.sqrt (W ξ)⁻¹ = 1 := by
      rw [← Real.sqrt_mul (hWpos ξ).le, mul_inv_cancel₀ (hWpos ξ).ne', Real.sqrt_one]
    calc ENNReal.ofReal (Real.sqrt (W ξ)) * ‖F ξ‖ₑ * (ENNReal.ofReal (Real.sqrt (W ξ)⁻¹) * ‖G ξ‖ₑ)
        = ENNReal.ofReal (Real.sqrt (W ξ) * Real.sqrt (W ξ)⁻¹) * (‖F ξ‖ₑ * ‖G ξ‖ₑ) := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; ring
      _ = ‖F ξ‖ₑ * ‖G ξ‖ₑ := by rw [hs1, ENNReal.ofReal_one, one_mul]
  have hf₁2 : ∫⁻ ξ, f₁ ξ ^ (2 : ℝ) = sobolevNormSqFn s 0 f := by
    unfold sobolevNormSqFn
    refine lintegral_congr fun ξ => ?_
    simp only [f₁, ENNReal.rpow_two, mul_pow, sobolevWeight_zero_right]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hWpos ξ).le]
  have hg₁2 : ∫⁻ ξ, g₁ ξ ^ (2 : ℝ) = sobolevNormSqFn (-s) 0 g := by
    unfold sobolevNormSqFn
    refine lintegral_congr fun ξ => ?_
    simp only [g₁, ENNReal.rpow_two, mul_pow, sobolevWeight_zero_right]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (inv_nonneg.mpr (hWpos ξ).le),
      hW' ξ]
  rw [hf₁2, hg₁2] at hH
  -- `‖g‖² = |⟪𝓕f, 𝓕g⟫| ≤ ∫ |F| |G|`.
  have hnorm : ENNReal.ofReal (‖g‖ ^ 2) ≤ ∫⁻ ξ, (f₁ * g₁) ξ := by
    have h1 : ENNReal.ofReal (‖g‖ ^ 2) = ‖⟪𝓕 f, 𝓕 g⟫_ℂ‖ₑ := by
      rw [Lp.inner_fourier_eq, hfg, inner_self_eq_norm_sq_to_K, ← ofReal_norm]
      congr 1
      simp
    rw [h1, L2.inner_def]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun ξ => ?_
    rw [hfg₁, RCLike.inner_apply, enorm_mul]
    simp [F, G, mul_comm]
  have hsq : ENNReal.ofReal (‖g‖ ^ 4) = ENNReal.ofReal (‖g‖ ^ 2) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity)]; ring_nf
  rw [hsq]
  calc ENNReal.ofReal (‖g‖ ^ 2) ^ 2
      ≤ ((sobolevNormSqFn s 0 f) ^ (1 / (2 : ℝ)) *
          (sobolevNormSqFn (-s) 0 g) ^ (1 / (2 : ℝ))) ^ 2 := by
        gcongr
        exact hnorm.trans hH
    _ = sobolevNormSqFn s 0 f * sobolevNormSqFn (-s) 0 g := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- Duality lower bound for the restriction norm: for `u` supported in `D` and any coefficient
`I₀`, `‖u_{I₀}‖⁴ ≤ ‖u‖²_{H^s(D)} · ‖u_{I₀}‖²_{H^{-s}}` (this holds for every extension). -/
theorem k3_restr_lower {D : Set (Cn n)} {q : ℕ} {u : L2Form n q}
    (hu : SupportedIn D u) (I₀ : MultiIdx n q) (s : ℝ)
    (hfin : sobolevNormSqFn (-s) 0 (u.ofLp I₀) ≠ ⊤) :
    ENNReal.ofReal (‖u.ofLp I₀‖ ^ 4) ≤
      restrSobolevNormSq D s u * sobolevNormSqFn (-s) 0 (u.ofLp I₀) := by
  set N := sobolevNormSqFn (-s) 0 (u.ofLp I₀)
  have hext : ∀ U : L2Form n q, (∀ I, ((U.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D]
      ((u.ofLp I : L2Fn n) : Cn n → ℂ)) →
      ENNReal.ofReal (‖u.ofLp I₀‖ ^ 4) ≤ sobolevNormSq s 0 U * N := by
    intro U hU
    have hin : ⟪U.ofLp I₀, u.ofLp I₀⟫_ℂ = ⟪u.ofLp I₀, u.ofLp I₀⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      have hall : ∀ᵐ x ∂(volume.restrict (D ∪ Dᶜ)),
          ⟪((U.ofLp I₀ : L2Fn n) : Cn n → ℂ) x, ((u.ofLp I₀ : L2Fn n) : Cn n → ℂ) x⟫_ℂ =
          ⟪((u.ofLp I₀ : L2Fn n) : Cn n → ℂ) x, ((u.ofLp I₀ : L2Fn n) : Cn n → ℂ) x⟫_ℂ := by
        rw [ae_restrict_union_iff]
        constructor
        · filter_upwards [hU I₀] with x hx
          rw [hx]
        · filter_upwards [hu I₀] with x hx
          rw [hx, Pi.zero_apply, inner_zero_right, inner_zero_right]
      rwa [Set.union_compl_self, Measure.restrict_univ] at hall
    refine (k3_norm_pow_four_le s hin).trans ?_
    gcongr
    unfold sobolevNormSq
    exact Finset.single_le_sum (f := fun I => sobolevNormSqFn s 0 (U.ofLp I))
      (fun _ _ => zero_le) (Finset.mem_univ I₀)
  by_cases hN : N = 0
  · have h0 := hext u (fun _ => Filter.EventuallyEq.rfl)
    rw [hN, mul_zero] at h0 ⊢
    exact h0
  · rw [← ENNReal.div_le_iff hN hfin]
    unfold restrSobolevNormSq
    refine le_iInf₂ fun U hU => ?_
    rw [ENNReal.div_le_iff hN hfin]
    exact hext U hU

end CConvexGromov.Standard.KohnNirenberg
