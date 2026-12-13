import CConvexGromov.Standard.KohnNirenberg.K1Defs
import CConvexGromov.Cited.Gagliardo

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Composition with a bi-Lipschitz measure-preserving map on `H^s`, `0 ≤ s < 1` (helper for
node 18.27.13)

* `coeFn_compL2`, `norm_compL2`: for a measure-preserving `T`, `compL2 T w = w ∘ T` a.e. and
 `‖compL2 T w‖ = ‖w‖`.
* `gagFn s u = ∬ ‖u(x+h) - u(x)‖² ‖h‖^{-(2n+2s)} dx dh` for an arbitrary function `u`;
 `gagFn_congr`: it depends only on the a.e. class of `u`; `gagFn_eq_double`: for measurable `u` it
 is `∫⁻ x ∫⁻ y ‖u y - u x‖² ‖y - x‖^{-(2n+2s)}`.
* `gagFn_comp_le`: for a measure-preserving homeomorphism `T` that is `K`-Lipschitz,
 `gagFn s (u ∘ T) ≤ K^{2n+2s} gagFn s u` (change of variables `(x, y) ↦ (T x, T y)`).
* `sobolevNormSqFn_compL2_le_of_lt_one`: for `0 < s < 1`, `‖w ∘ T‖²_{H^s} ≤ C ‖w‖²_{H^s}`
 (via `gagliardo_equiv`); `sobolevNormSqFn_zero_compL2`: the case `s = 0`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory
open scoped ENNReal NNReal

variable {n : ℕ}

/-! ### Composition on `L²` -/

lemma compL2_of_mp {T : Cn n → Cn n} (hT : MeasurePreserving T volume volume) (w : L2Fn n) :
    compL2 T w = Lp.compMeasurePreserving T hT w := by
  unfold compL2
  simp only [hT, ↓reduceDIte]
  rfl

lemma coeFn_compL2 {T : Cn n → Cn n} (hT : MeasurePreserving T volume volume) (w : L2Fn n) :
    ((compL2 T w : L2Fn n) : Cn n → ℂ) =ᵐ[volume] (w : Cn n → ℂ) ∘ T := by
  rw [compL2_of_mp hT]
  exact Lp.coeFn_compMeasurePreserving w hT

lemma norm_compL2 {T : Cn n → Cn n} (hT : MeasurePreserving T volume volume) (w : L2Fn n) :
    ‖compL2 T w‖ = ‖w‖ := by
  rw [compL2_of_mp hT]
  exact Lp.norm_compMeasurePreserving w hT

/-- `s = 0`: composition with a measure-preserving map preserves the `L²` norm. -/
lemma sobolevNormSqFn_zero_compL2 {T : Cn n → Cn n} (hT : MeasurePreserving T volume volume)
    (w : L2Fn n) : sobolevNormSqFn 0 0 (compL2 T w) = sobolevNormSqFn 0 0 w := by
  rw [sobolevNormSqFn_zero_zero, sobolevNormSqFn_zero_zero, norm_compL2 hT]

/-! ### The Gagliardo double integral of a function -/

/-- The Gagliardo kernel `‖z‖^{-(2n+2s)}` (with `0^{-p} = 0`). -/
noncomputable def gagKernel (n : ℕ) (s : ℝ) (z : Cn n) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z‖ ^ (-(2 * (n : ℝ) + 2 * s)))

lemma measurable_gagKernel (n : ℕ) (s : ℝ) : Measurable (gagKernel n s) := by
  unfold gagKernel
  exact ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)

/-- `∬ ‖u(x+h) - u(x)‖² ‖h‖^{-(2n+2s)} dx dh` for an arbitrary function `u`. -/
noncomputable def gagFn (s : ℝ) (u : Cn n → ℂ) : ℝ≥0∞ :=
  ∫⁻ h : Cn n, ∫⁻ x : Cn n, ‖u (x + h) - u x‖ₑ ^ 2 * gagKernel n s h

lemma gagliardoSeminormSqFn_eq_gagFn (s : ℝ) (f : L2Fn n) :
    gagliardoSeminormSqFn s f = gagFn s (f : Cn n → ℂ) := rfl

lemma gagFn_congr (s : ℝ) {u u' : Cn n → ℂ} (huu : u =ᵐ[volume] u') :
    gagFn s u = gagFn s u' := by
  unfold gagFn
  refine lintegral_congr fun h => lintegral_congr_ae ?_
  have h1 : (fun x => u (x + h)) =ᵐ[volume] fun x => u' (x + h) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp huu
  filter_upwards [huu, h1] with x hx hxh
  rw [hx, hxh]

lemma gagFn_eq_double (s : ℝ) {u : Cn n → ℂ} (hu : Measurable u) :
    gagFn s u = ∫⁻ x : Cn n, ∫⁻ y : Cn n, ‖u y - u x‖ₑ ^ 2 * gagKernel n s (y - x) := by
  unfold gagFn
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    have := lintegral_add_left_eq_self (μ := volume)
      (fun y => ‖u y - u x‖ₑ ^ 2 * gagKernel n s (y - x)) x
    simp only [add_sub_cancel_left] at this
    rw [← this]
  · refine Measurable.aemeasurable ?_
    refine Measurable.mul ?_ ((measurable_gagKernel n s).comp measurable_fst)
    refine Measurable.pow_const ?_ 2
    refine Measurable.enorm ?_
    exact (hu.comp (measurable_snd.add measurable_fst)).sub (hu.comp measurable_snd)

/-- The kernel comparison: if `‖c - d‖ ≤ K ‖a - b‖` and `c = d → a = b`, then
`‖a - b‖^{-p} ≤ K^p ‖c - d‖^{-p}`. -/
lemma gagKernel_le {s : ℝ} (hp : 0 < 2 * (n : ℝ) + 2 * s) {K : ℝ≥0} {a b c d : Cn n}
    (h : ‖c - d‖ ≤ K * ‖a - b‖) (hcd : c = d → a = b) :
    gagKernel n s (a - b) ≤
      ENNReal.ofReal ((K : ℝ) ^ (2 * (n : ℝ) + 2 * s)) * gagKernel n s (c - d) := by
  set p := 2 * (n : ℝ) + 2 * s with hpdef
  unfold gagKernel
  rw [← hpdef]
  by_cases hab : a = b
  · rw [hab, sub_self, norm_zero, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]
    exact bot_le
  have hcd' : c ≠ d := fun h' => hab (hcd h')
  have hcd0 : 0 < ‖c - d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcd')
  have hab0 : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hK0 : 0 < (K : ℝ) := by
    by_contra hK
    have : (K : ℝ) = 0 := le_antisymm (not_lt.mp hK) K.coe_nonneg
    rw [this, zero_mul] at h
    linarith
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg K.coe_nonneg p)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : ((K : ℝ) * ‖a - b‖) ^ (-p) ≤ ‖c - d‖ ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos hcd0 h (by linarith)
  rw [Real.mul_rpow hK0.le hab0.le] at h1
  have h2 : (K : ℝ) ^ p * (K : ℝ) ^ (-p) = 1 := by
    rw [← Real.rpow_add hK0]; simp
  calc ‖a - b‖ ^ (-p) = (K : ℝ) ^ p * ((K : ℝ) ^ (-p) * ‖a - b‖ ^ (-p)) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ (K : ℝ) ^ p * ‖c - d‖ ^ (-p) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg K.coe_nonneg _)

/-- Change of variables `(x, y) ↦ (T x, T y)` in the Gagliardo double integral. -/
theorem gagFn_comp_le {s : ℝ} (hp : 0 < 2 * (n : ℝ) + 2 * s) (T : Cn n ≃ₜ Cn n)
    (hT : MeasurePreserving T volume volume) {K : ℝ≥0} (hK : LipschitzWith K T)
    {u : Cn n → ℂ} (hu : Measurable u) :
    gagFn s (u ∘ T) ≤ ENNReal.ofReal ((K : ℝ) ^ (2 * (n : ℝ) + 2 * s)) * gagFn s u := by
  have hemb : MeasurableEmbedding T := T.toMeasurableEquiv.measurableEmbedding
  rw [gagFn_eq_double s (hu.comp T.continuous.measurable), gagFn_eq_double s hu,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- substitute in both variables
  have e1 : ∀ x : Cn n, ∫⁻ y : Cn n, ‖(u ∘ T) y - (u ∘ T) x‖ₑ ^ 2 * gagKernel n s (y - x) =
      ∫⁻ y' : Cn n, ‖u y' - u (T x)‖ₑ ^ 2 * gagKernel n s (T.symm y' - x) := fun x => by
    rw [← hT.lintegral_comp_emb hemb
      (fun y' => ‖u y' - u (T x)‖ₑ ^ 2 * gagKernel n s (T.symm y' - x))]
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  simp_rw [e1]
  have e2 := hT.lintegral_comp_emb hemb (fun x' => ∫⁻ y' : Cn n,
    ‖u y' - u x'‖ₑ ^ 2 * gagKernel n s (T.symm y' - T.symm x'))
  simp only [Homeomorph.symm_apply_apply] at e2
  rw [e2]
  refine lintegral_mono fun x' => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y' => ?_
  rw [mul_left_comm]
  gcongr
  refine gagKernel_le hp ?_ ?_
  · have := hK.dist_le_mul (T.symm y') (T.symm x')
    simpa [dist_eq_norm] using this
  · intro h
    rw [h]

/-- For `0 < s < 1` and a measure-preserving `K`-Lipschitz homeomorphism `T`,
`‖w ∘ T‖²_{H^s} ≤ C ‖w‖²_{H^s}`. -/
theorem sobolevNormSqFn_compL2_le_of_lt_one (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s ∧ s < 1)
    (T : Cn n ≃ₜ Cn n) (hT : MeasurePreserving T volume volume) {K : ℝ≥0}
    (hK : LipschitzWith K T) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : L2Fn n,
      sobolevNormSqFn s 0 (compL2 T w) ≤ ENNReal.ofReal C * sobolevNormSqFn s 0 w := by
  obtain ⟨A, c₁, c₂, -, hc₁, hc₂, -, hequiv⟩ := CConvexGromov.Cited.gagliardo_equiv hn s hs
  have hp : 0 < 2 * (n : ℝ) + 2 * s := by linarith [hs.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set M : ℝ := max 1 ((K : ℝ) ^ (2 * (n : ℝ) + 2 * s)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨c₁⁻¹ * (M * c₂), mul_pos (inv_pos.mpr hc₁) (mul_pos (by linarith) hc₂), fun w => ?_⟩
  have hG : gagliardoSeminormSqFn s (compL2 T w) ≤
      ENNReal.ofReal M * gagliardoSeminormSqFn s w := by
    rw [gagliardoSeminormSqFn_eq_gagFn, gagFn_congr s (coeFn_compL2 hT w),
      gagliardoSeminormSqFn_eq_gagFn]
    refine (gagFn_comp_le hp T hT hK (Lp.stronglyMeasurable w).measurable).trans ?_
    gcongr
    exact le_max_right _ _
  have h1 := (hequiv (compL2 T w)).1
  have h2 := (hequiv w).2
  rw [norm_compL2 hT] at h1
  have h3 : ENNReal.ofReal c₁ * sobolevNormSqFn s 0 (compL2 T w) ≤
      ENNReal.ofReal (M * c₂) * sobolevNormSqFn s 0 w := by
    calc ENNReal.ofReal c₁ * sobolevNormSqFn s 0 (compL2 T w)
        ≤ ENNReal.ofReal (‖w‖ ^ 2) + gagliardoSeminormSqFn s (compL2 T w) := h1
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (‖w‖ ^ 2) +
            ENNReal.ofReal M * gagliardoSeminormSqFn s w := by
          gcongr
          calc ENNReal.ofReal (‖w‖ ^ 2) = 1 * ENNReal.ofReal (‖w‖ ^ 2) := (one_mul _).symm
            _ ≤ _ := by
              gcongr
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal hM1
      _ = ENNReal.ofReal M * (ENNReal.ofReal (‖w‖ ^ 2) + gagliardoSeminormSqFn s w) := by
          rw [mul_add]
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal c₂ * sobolevNormSqFn s 0 w) := by gcongr
      _ = ENNReal.ofReal (M * c₂) * sobolevNormSqFn s 0 w := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
  calc sobolevNormSqFn s 0 (compL2 T w)
      = ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal c₁ * sobolevNormSqFn s 0 (compL2 T w)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁.le), inv_mul_cancel₀ hc₁.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal (M * c₂) * sobolevNormSqFn s 0 w) := by gcongr
    _ = ENNReal.ofReal (c₁⁻¹ * (M * c₂)) * sobolevNormSqFn s 0 w := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁.le)]

end CConvexGromov.Standard.KohnNirenberg
