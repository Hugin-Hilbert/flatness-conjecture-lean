import CConvexGromov.Standard.KohnNirenberg.K15Multiplier

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `Λ_δ` commutes with complex conjugation (helpers for node 18.27.27)

* `k27_tanSymbol_neg`: the symbol `m_δ` is even.
* `k27_fourier_real_comp_neg`: `𝓕 (g ∘ neg) = conj (𝓕 g)` for a real-valued `g`.
* `k27_fourier_star`: `𝓕 (star u) (ξ) = conj (𝓕 u (-ξ))` a.e. for `u ∈ L²`.
* `k27_star`: `Λ_δ (star w) = star (Λ_δ w)`.
* `k27_bilinear`: `∫ (Λ_δ w) φ = ∫ w (Λ_δ φ)`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform ComplexConjugate
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap

variable {n : ℕ}

lemma k27_tanPart_neg (e ξ : Cn n) : tanPart e (-ξ) = -tanPart e ξ := by
  unfold tanPart
  rw [inner_neg_left, neg_smul]
  abel

lemma k27_tanSymbol_neg (e : Cn n) (s δ : ℝ) (ξ : Cn n) :
    tanSymbol e s δ (-ξ) = tanSymbol e s δ ξ := by
  unfold tanSymbol
  rw [k27_tanPart_neg, norm_neg]

/-- For a real-valued `g`, `𝓕 (g ∘ neg) = conj (𝓕 g)`. -/
lemma k27_fourier_real_comp_neg (g : Cn n → ℝ) (x : Cn n) :
    𝓕 (fun v => (g (-v) : ℂ)) x = conj (𝓕 (fun v => (g v : ℂ)) x) := by
  rw [show (𝓕 fun v => (g (-v) : ℂ)) = 𝓕⁻ (fun v => (g v : ℂ)) from
      (Real.fourierInv_eq_fourier_comp_neg (fun v => (g v : ℂ))).symm, Real.fourierInv_eq, Real.fourier_eq,
    ← integral_conj]
  congr 1
  ext v
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal, Circle.starRingEnd_addChar,
    neg_neg]

/-- `𝓕 (star u) (ξ) = conj (𝓕 u (-ξ))` almost everywhere, for `u ∈ L²`. -/
theorem k27_fourier_star (u : L2Fn n) :
    ((𝓕 (star u) : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun ξ => conj (((𝓕 u : L2Fn n) : Cn n → ℂ) (-ξ)) := by
  have hmp : MeasurePreserving (fun ξ : Cn n => -ξ) volume volume :=
    Measure.measurePreserving_neg volume
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((((Lp.memLp (𝓕 u : L2Fn n)).comp_measurePreserving hmp).star).locallyIntegrable
      (by norm_num)) ?_
  intro g hg hgc
  have hG1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hG2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  set G : 𝓢(Cn n, ℂ) := hG1.toSchwartzMap hG2 with hG
  let g' : Cn n → ℝ := fun y => g (-y)
  have hg' : ContDiff ℝ ∞ g' := hg.comp contDiff_neg
  have hgc' : HasCompactSupport g' := hgc.comp_homeomorph (Homeomorph.neg (Cn n))
  have hG1' : HasCompactSupport (Complex.ofRealCLM ∘ g') := hgc'.comp_left rfl
  have hG2' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g') := Complex.ofRealCLM.contDiff.comp hg'
  set G' : 𝓢(Cn n, ℂ) := hG1'.toSchwartzMap hG2' with hG'
  have hGx : ∀ x, G x = (g x : ℂ) := fun x => by simp [G]
  have hG'x : ∀ x, G' x = (g (-x) : ℂ) := fun x => by simp [G', g']
  have hFG' : ∀ x, 𝓕 G' x = conj (𝓕 G x) := by
    intro x
    have hc : (G' : Cn n → ℂ) = fun y => (g (-y) : ℂ) := by
      ext y
      rw [hG'x]
    have hc' : (G : Cn n → ℂ) = fun y => (g y : ℂ) := by
      ext y
      rw [hGx]
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hc, hc', k27_fourier_real_comp_neg]
  have L : ∫ ξ, g ξ • ((𝓕 (star u) : L2Fn n) : Cn n → ℂ) ξ =
      ∫ x, 𝓕 G x * conj ((u : Cn n → ℂ) x) := by
    have h1 := congrArg (fun T : 𝓢'(Cn n, ℂ) => T G)
      (Lp.fourier_toTemperedDistribution_eq (star u))
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h1
    have e1 : ∫ ξ, g ξ • ((𝓕 (star u) : L2Fn n) : Cn n → ℂ) ξ =
        ∫ ξ, G ξ • ((𝓕 (star u) : L2Fn n) : Cn n → ℂ) ξ := by
      congr 1
    rw [e1, ← h1]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star u] with x hx
    rw [hx, smul_eq_mul]
    rfl
  have R : ∫ ξ, g ξ • conj (((𝓕 u : L2Fn n) : Cn n → ℂ) (-ξ)) =
      ∫ x, 𝓕 G x * conj ((u : Cn n → ℂ) x) := by
    have h1 := congrArg (fun T : 𝓢'(Cn n, ℂ) => T G') (Lp.fourier_toTemperedDistribution_eq u)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h1
    have e1 : ∫ ξ, g ξ • conj (((𝓕 u : L2Fn n) : Cn n → ℂ) (-ξ)) =
        conj (∫ ξ, G' ξ • ((𝓕 u : L2Fn n) : Cn n → ℂ) ξ) := by
      rw [← integral_conj, ← integral_neg_eq_self]
      congr 1
      ext ξ
      simp only [hG'x, neg_neg, Complex.real_smul, smul_eq_mul, map_mul, Complex.conj_ofReal]
    rw [e1, ← h1, ← integral_conj]
    congr 1
    ext x
    rw [smul_eq_mul, map_mul, hFG', Complex.conj_conj]
  rw [L, R]

theorem k27_star (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (w : L2Fn n) :
    tanBessel e s δ (star w) = star (tanBessel e s δ w) := by
  apply L2Fn.fourier_injective
  have hmp : MeasurePreserving (fun ξ : Cn n => -ξ) volume volume :=
    Measure.measurePreserving_neg volume
  have h3 := hmp.quasiMeasurePreserving.ae_eq_comp (k15_fourier e hs1 hδ w)
  apply Lp.ext
  filter_upwards [k15_fourier e hs1 hδ (star w), k27_fourier_star w,
    k27_fourier_star (tanBessel e s δ w), h3] with ξ h1 h2 h4 h5
  rw [h1, h2, h4]
  simp only [Function.comp_apply] at h5
  rw [h5, k27_tanSymbol_neg, map_mul, Complex.conj_ofReal]

/-- `∫ u v = ⟪star u, v⟫` on `L²`. -/
lemma k27_integral_mul_eq_inner (u v : L2Fn n) :
    ∫ x, (u : Cn n → ℂ) x * (v : Cn n → ℂ) x = ⟪star u, v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u] with x hx
  rw [hx, RCLike.inner_apply, Pi.star_apply]
  simp only [Complex.star_def, Complex.conj_conj]
  ring

theorem k27_bilinear (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (w φ : L2Fn n) :
    ∫ x, ((tanBessel e s δ w : L2Fn n) : Cn n → ℂ) x * (φ : Cn n → ℂ) x =
      ∫ x, (w : Cn n → ℂ) x * ((tanBessel e s δ φ : L2Fn n) : Cn n → ℂ) x := by
  rw [k27_integral_mul_eq_inner, k27_integral_mul_eq_inner, ← k27_star e hs1 hδ,
    k15_inner e hs1 hδ]

end CConvexGromov.Standard.KohnNirenberg
