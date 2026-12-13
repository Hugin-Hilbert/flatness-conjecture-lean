import CConvexGromov.Paper.S18.Prop_18_23_6
import CConvexGromov.Standard.Mkh.PartATwist

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- `[prop:R-twisted]` The twisted interior identity and inequality for a `(0,q+1)`-form `v` with
compactly supported `C²` coefficients, a weight `φ ∈ C²(ℂⁿ)` and a twist `0 ≤ a ∈ C²(ℂⁿ)`:
`∫ a|∂̄v|² e^{-φ} + ∫ a|ϑ_φ v|² e^{-φ} = ∫ a|∇̄v|² e^{-φ} + ∫ (a Levi^φ(v) - Levi^a(v)) e^{-φ}
+ 2 Re ∫ ⟨∂a ⌟ v, ϑ_φ v⟩ e^{-φ}`, and the inequality obtained by dropping the gradient term. -/
theorem prop_18_23_7 {n q : ℕ} (φ a : Cn n → ℝ) (hφ : ContDiff ℝ 2 φ) (ha : ContDiff ℝ 2 a)
    (ha0 : ∀ x, 0 ≤ a x) (v : CForm n (q + 1)) (hv : ∀ I, ContDiff ℝ 2 (v I))
    (hvc : ∀ I, HasCompactSupport (v I)) :
    ((∫ x, a x * (∑ J : MultiIdx n (q + 1 + 1), ‖classicalDbarCoeff v J x‖ ^ 2) *
          Real.exp (-φ x)) +
        (∫ x, a x * (∑ K : MultiIdx n q, ‖thetaW φ v K x‖ ^ 2) * Real.exp (-φ x)) =
      (∫ x, a x * gradbarSq v x * Real.exp (-φ x)) +
        (∫ x, (a x * leviC φ v x - leviC a v x) * Real.exp (-φ x)) +
        2 * ∫ x, (∑ K : MultiIdx n q, contrC a v K x * star (thetaW φ v K x)).re *
          Real.exp (-φ x)) ∧
    ((∫ x, (a x * leviC φ v x - leviC a v x) * Real.exp (-φ x)) +
        2 * (∫ x, (∑ K : MultiIdx n q, contrC a v K x * star (thetaW φ v K x)).re *
          Real.exp (-φ x)) ≤
      (∫ x, a x * (∑ J : MultiIdx n (q + 1 + 1), ‖classicalDbarCoeff v J x‖ ^ 2) *
          Real.exp (-φ x)) +
        (∫ x, a x * (∑ K : MultiIdx n q, ‖thetaW φ v K x‖ ^ 2) * Real.exp (-φ x))) := by
  have hψ : ContDiff ℝ 2 (twistW φ a) := contDiff_twistW hφ ha ha0
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hv1 : ∀ I, ContDiff ℝ 1 (v I) := fun I => (hv I).of_le (by norm_num)
  have hv0 : ∀ I, Continuous (v I) := fun I => (hv I).continuous
  have hS : IsCompact (formSupp v) := isCompact_formSupp hvc
  -- the pointwise quantities, as opaque functions
  obtain ⟨E, hE⟩ : ∃ E : Cn n → ℝ, ∀ x, E x = Real.exp (-φ x) := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Cn n → ℝ, ∀ x, r x = (1 + a x)⁻¹ := ⟨_, fun _ => rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S : Cn n → ℝ, ∀ x,
      S x = ∑ J : MultiIdx n (q + 1 + 1), ‖classicalDbarCoeff v J x‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T : Cn n → ℝ, ∀ x,
      T x = ∑ K : MultiIdx n q, ‖thetaW φ v K x‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G : Cn n → ℝ, ∀ x, G x = gradbarSq v x := ⟨_, fun _ => rfl⟩
  obtain ⟨Lp, hLpd⟩ : ∃ Lp : Cn n → ℝ, ∀ x, Lp x = leviC φ v x := ⟨_, fun _ => rfl⟩
  obtain ⟨La, hLad⟩ : ∃ La : Cn n → ℝ, ∀ x, La x = leviC a v x := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P : Cn n → ℝ, ∀ x,
      P x = (∑ K : MultiIdx n q, contrC a v K x * star (thetaW φ v K x)).re := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : Cn n → ℝ, ∀ x,
      R x = ∑ K : MultiIdx n q, ‖contrC a v K x‖ ^ 2 := ⟨_, fun _ => rfl⟩
  -- continuity
  have cE : Continuous E := by
    rw [show E = fun x => Real.exp (-φ x) from funext hE]
    exact Real.continuous_exp.comp hφ.continuous.neg
  have ca : Continuous a := ha.continuous
  have cr : Continuous r := by
    rw [show r = fun x => (1 + a x)⁻¹ from funext hr]
    exact (continuous_const.add ca).inv₀ fun x => one_add_ne_zero ha0 x
  have cS : Continuous S := by
    rw [show S = _ from funext hSd]
    exact continuous_finsetSum _ fun J _ => (continuous_classicalDbarCoeff hv1 J).norm.pow 2
  have cT : Continuous T := by
    rw [show T = _ from funext hTd]
    exact continuous_finsetSum _ fun K _ => (continuous_thetaW hφ1 hv1 K).norm.pow 2
  have cG : Continuous G := by
    rw [show G = _ from funext hGd]
    exact continuous_gradbarSq hv1
  have cLp : Continuous Lp := by
    rw [show Lp = _ from funext hLpd]
    exact continuous_leviC hφ hv0
  have cLa : Continuous La := by
    rw [show La = _ from funext hLad]
    exact continuous_leviC ha hv0
  have cP : Continuous P := by
    rw [show P = _ from funext hPd]
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun K _ =>
      (continuous_contrC ha1 hv0 K).mul (continuous_star.comp (continuous_thetaW hφ1 hv1 K)))
  have cR : Continuous R := by
    rw [show R = _ from funext hRd]
    exact continuous_finsetSum _ fun K _ => (continuous_contrC ha1 hv0 K).norm.pow 2
  -- vanishing outside the support of `v`
  have zS : ∀ x, x ∉ formSupp v → S x = 0 := fun x hx => by
    rw [hSd]; simp [classicalDbarCoeff_eq_zero_of_notMem_formSupp hx]
  have zT : ∀ x, x ∉ formSupp v → T x = 0 := fun x hx => by
    rw [hTd]; simp [thetaW_eq_zero_of_notMem_formSupp φ hx]
  have zG : ∀ x, x ∉ formSupp v → G x = 0 := fun x hx => by
    rw [hGd]; exact gradbarSq_eq_zero_of_notMem_formSupp hx
  have zLp : ∀ x, x ∉ formSupp v → Lp x = 0 := fun x hx => by
    rw [hLpd]; exact leviC_eq_zero_of_notMem_formSupp φ hx
  have zLa : ∀ x, x ∉ formSupp v → La x = 0 := fun x hx => by
    rw [hLad]; exact leviC_eq_zero_of_notMem_formSupp a hx
  have zP : ∀ x, x ∉ formSupp v → P x = 0 := fun x hx => by
    rw [hPd]; simp [contrC_eq_zero_of_notMem_formSupp a hx]
  have zR : ∀ x, x ∉ formSupp v → R x = 0 := fun x hx => by
    rw [hRd]; simp [contrC_eq_zero_of_notMem_formSupp a hx]
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    rw [hGd]
    unfold gradbarSq
    positivity
  have hE0 : ∀ x, 0 ≤ E x := fun x => by rw [hE]; exact (Real.exp_pos _).le
  have hr1 : ∀ x, r x * (1 + a x) = 1 := fun x => by
    rw [hr]; exact inv_mul_cancel₀ (one_add_ne_zero ha0 x)
  have I : ∀ F : Cn n → ℝ, Continuous F → (∀ x, x ∉ formSupp v → F x = 0) →
      Integrable F volume := fun F hF h0 => integrable_of_cont_vanish hS hF h0
  -- pointwise formulas for the twisted weight
  have hTψ : ∀ x, (∑ K : MultiIdx n q, ‖thetaW (twistW φ a) v K x‖ ^ 2) =
      T x - 2 * r x * P x + r x ^ 2 * R x := by
    intro x
    rw [hTd, hPd, hRd, hr, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [thetaW_twistW hφ ha ha0 v K x, norm_sq_sub_real_mul]
  have hLψ : ∀ x, leviC (twistW φ a) v x = Lp x - r x * La x + r x ^ 2 * R x := by
    intro x
    rw [hLpd, hLad, hRd, hr]
    exact leviC_twistW hφ ha ha0 v x
  -- the two interior identities
  have h6φ : (∫ x, S x * E x) + (∫ x, T x * E x) = (∫ x, G x * E x) + ∫ x, Lp x * E x := by
    have h := prop_18_23_6 φ hφ v hv hvc
    simp only [← hSd, ← hTd, ← hGd, ← hLpd, ← hE] at h
    exact h
  have h6ψ : (∫ x, S x * ((1 + a x) * E x)) +
      (∫ x, (T x - 2 * r x * P x + r x ^ 2 * R x) * ((1 + a x) * E x)) =
      (∫ x, G x * ((1 + a x) * E x)) +
        ∫ x, (Lp x - r x * La x + r x ^ 2 * R x) * ((1 + a x) * E x) := by
    have h := prop_18_23_6 (twistW φ a) hψ v hv hvc
    simp only [exp_neg_twistW ha0, hTψ, hLψ, ← hSd, ← hGd, ← hE] at h
    exact h
  -- integrability
  have iSE : Integrable (fun x => S x * E x) volume :=
    I _ (cS.mul cE) fun x hx => by simp [zS x hx]
  have iaSE : Integrable (fun x => a x * S x * E x) volume :=
    I _ ((ca.mul cS).mul cE) fun x hx => by simp [zS x hx]
  have iTE : Integrable (fun x => T x * E x) volume :=
    I _ (cT.mul cE) fun x hx => by simp [zT x hx]
  have iaTE : Integrable (fun x => a x * T x * E x) volume :=
    I _ ((ca.mul cT).mul cE) fun x hx => by simp [zT x hx]
  have iGE : Integrable (fun x => G x * E x) volume :=
    I _ (cG.mul cE) fun x hx => by simp [zG x hx]
  have iaGE : Integrable (fun x => a x * G x * E x) volume :=
    I _ ((ca.mul cG).mul cE) fun x hx => by simp [zG x hx]
  have iLE : Integrable (fun x => Lp x * E x) volume :=
    I _ (cLp.mul cE) fun x hx => by simp [zLp x hx]
  have iLaE : Integrable (fun x => (a x * Lp x - La x) * E x) volume :=
    I _ (((ca.mul cLp).sub cLa).mul cE) fun x hx => by simp [zLp x hx, zLa x hx]
  have iPE : Integrable (fun x => P x * E x) volume :=
    I _ (cP.mul cE) fun x hx => by simp [zP x hx]
  have iRE : Integrable (fun x => R x * (r x * E x)) volume :=
    I _ (cR.mul (cr.mul cE)) fun x hx => by simp [zR x hx]
  -- splitting the four integrals of the identity for `ψ`
  have k1 : (∫ x, S x * ((1 + a x) * E x)) = (∫ x, S x * E x) + ∫ x, a x * S x * E x := by
    rw [← integral_add iSE iaSE]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have k3 : (∫ x, G x * ((1 + a x) * E x)) = (∫ x, G x * E x) + ∫ x, a x * G x * E x := by
    rw [← integral_add iGE iaGE]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have k2 : (∫ x, (T x - 2 * r x * P x + r x ^ 2 * R x) * ((1 + a x) * E x)) =
      (∫ x, T x * E x) + (∫ x, a x * T x * E x) - 2 * (∫ x, P x * E x) +
        ∫ x, R x * (r x * E x) := by
    have i1 : Integrable (fun x => T x * E x + a x * T x * E x) volume := iTE.add iaTE
    have i2 : Integrable (fun x => 2 * (P x * E x)) volume := iPE.const_mul 2
    have i3 : Integrable (fun x => T x * E x + a x * T x * E x - 2 * (P x * E x)) volume :=
      i1.sub i2
    have e : (∫ x, (T x - 2 * r x * P x + r x ^ 2 * R x) * ((1 + a x) * E x)) =
        ∫ x, (T x * E x + a x * T x * E x - 2 * (P x * E x) + R x * (r x * E x)) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        show (T x - 2 * r x * P x + r x ^ 2 * R x) * ((1 + a x) * E x) =
          T x * E x + a x * T x * E x - 2 * (P x * E x) + R x * (r x * E x)
        linear_combination (-2 * P x * E x + r x * R x * E x) * hr1 x)
    rw [e, integral_add i3 iRE, integral_sub i1 i2, integral_add iTE iaTE, integral_const_mul]
  have k4 : (∫ x, (Lp x - r x * La x + r x ^ 2 * R x) * ((1 + a x) * E x)) =
      (∫ x, Lp x * E x) + (∫ x, (a x * Lp x - La x) * E x) + ∫ x, R x * (r x * E x) := by
    have i1 : Integrable (fun x => Lp x * E x + (a x * Lp x - La x) * E x) volume :=
      iLE.add iLaE
    have e : (∫ x, (Lp x - r x * La x + r x ^ 2 * R x) * ((1 + a x) * E x)) =
        ∫ x, (Lp x * E x + (a x * Lp x - La x) * E x + R x * (r x * E x)) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        show (Lp x - r x * La x + r x ^ 2 * R x) * ((1 + a x) * E x) =
          Lp x * E x + (a x * Lp x - La x) * E x + R x * (r x * E x)
        linear_combination (-La x * E x + r x * R x * E x) * hr1 x)
    rw [e, integral_add i1 iRE, integral_add iLE iLaE]
  rw [k1, k2, k3, k4] at h6ψ
  have hnn : 0 ≤ ∫ x, a x * G x * E x :=
    integral_nonneg fun x => mul_nonneg (mul_nonneg (ha0 x) (hG0 x)) (hE0 x)
  simp only [← hSd, ← hTd, ← hGd, ← hLpd, ← hLad, ← hPd, ← hE]
  constructor
  · linarith
  · linarith

end CConvexGromov.Paper
