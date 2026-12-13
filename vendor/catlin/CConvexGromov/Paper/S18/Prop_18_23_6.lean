import CConvexGromov.Standard.Mkh.PartAInterior

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- `[prop:R-interior-mkh]` The interior Morrey–Kohn–Hörmander identity for a `(0,q+1)`-form with
compactly supported `C²` coefficients and a weight `φ ∈ C²(ℂⁿ)`:
`∫ |∂̄v|² e^{-φ} + ∫ |ϑ_φ v|² e^{-φ} = ∫ |∇̄v|² e^{-φ} + ∫ Levi^φ(v) e^{-φ}`. -/
theorem prop_18_23_6 {n q : ℕ} (φ : Cn n → ℝ) (hφ : ContDiff ℝ 2 φ) (v : CForm n (q + 1))
    (hv : ∀ I, ContDiff ℝ 2 (v I)) (hvc : ∀ I, HasCompactSupport (v I)) :
    (∫ x, (∑ J : MultiIdx n (q + 1 + 1), ‖classicalDbarCoeff v J x‖ ^ 2) * Real.exp (-φ x)) +
      (∫ x, (∑ K : MultiIdx n q, ‖thetaW φ v K x‖ ^ 2) * Real.exp (-φ x)) =
    (∫ x, gradbarSq v x * Real.exp (-φ x)) + ∫ x, leviC φ v x * Real.exp (-φ x) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hv1 : ∀ I, ContDiff ℝ 1 (v I) := fun I => (hv I).of_le (by norm_num)
  have hw1 : ∀ j K, ContDiff ℝ 1 (cext v j K) := contDiff_cext hv1
  have hS : IsCompact (formSupp v) := isCompact_formSupp hvc
  have cE : Continuous (wE φ) := (contDiff_wE hφ1).continuous
  have cs : ∀ {u : Cn n → ℂ}, Continuous u → Continuous fun x => star (u x) :=
    fun hu => continuous_star.comp hu
  have key := interior_identity_complex φ v hφ hv hvc
  have re_int : ∀ G : Cn n → ℂ, Integrable G volume → ∫ x, (G x).re = (∫ x, G x).re :=
    fun G hG => by simpa using Complex.reCLM.integral_comp_comm hG
  have hns : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have i1 : Integrable (fun x => (∑ J : MultiIdx n (q + 1 + 1),
      classicalDbarCoeff v J x * star (classicalDbarCoeff v J x)) * wE φ x) volume :=
    integrable_of_cont_vanish hS
      ((continuous_finsetSum _ fun J _ => (continuous_classicalDbarCoeff hv1 J).mul
        (cs (continuous_classicalDbarCoeff hv1 J))).mul cE)
      fun x hx => by simp [classicalDbarCoeff_eq_zero_of_notMem_formSupp hx]
  have i2 : Integrable (fun x => (∑ K : MultiIdx n q,
      thetaW φ v K x * star (thetaW φ v K x)) * wE φ x) volume :=
    integrable_of_cont_vanish hS
      ((continuous_finsetSum _ fun K _ => (continuous_thetaW hφ1 hv1 K).mul
        (cs (continuous_thetaW hφ1 hv1 K))).mul cE)
      fun x hx => by simp [thetaW_eq_zero_of_notMem_formSupp φ hx]
  have i3 : Integrable (fun x => (∑ I : MultiIdx n (q + 1), ∑ j : Fin n,
      dbarPartial j (v I) x * star (dbarPartial j (v I) x)) * wE φ x) volume :=
    integrable_of_cont_vanish hS
      ((continuous_finsetSum _ fun I _ => continuous_finsetSum _ fun j _ =>
        (continuous_dbarPartial (hv1 I) j).mul (cs (continuous_dbarPartial (hv1 I) j))).mul cE)
      fun x hx => by
        have h0 : ∀ (I : MultiIdx n (q + 1)) (j : Fin n), dbarPartial j (v I) x = 0 :=
          fun I j => (coeff_eq_zero_of_notMem_formSupp hx I j).2.1
        simp [h0]
  have i4 : Integrable (fun x => (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest φ j k x * cext v j K x * star (cext v k K x)) * wE φ x) volume :=
    integrable_of_cont_vanish hS
      ((continuous_finsetSum _ fun K _ => continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun k _ => ((continuous_ddbarTest hφ j k).mul
          (hw1 j K).continuous).mul (cs (hw1 k K).continuous)).mul cE)
      fun x hx => by simp [cext_eq_zero_of_notMem_formSupp hx]
  have r1 : (∫ x, (∑ J : MultiIdx n (q + 1 + 1), ‖classicalDbarCoeff v J x‖ ^ 2) *
      Real.exp (-φ x)) = (∫ x, (∑ J : MultiIdx n (q + 1 + 1),
        classicalDbarCoeff v J x * star (classicalDbarCoeff v J x)) * wE φ x).re := by
    rw [← re_int _ i1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show _ = ((∑ J : MultiIdx n (q + 1 + 1),
      classicalDbarCoeff v J x * star (classicalDbarCoeff v J x)) * wE φ x).re
    unfold wE
    rw [Complex.re_mul_ofReal, Complex.re_sum]
    simp only [hns]
  have r2 : (∫ x, (∑ K : MultiIdx n q, ‖thetaW φ v K x‖ ^ 2) * Real.exp (-φ x)) =
      (∫ x, (∑ K : MultiIdx n q, thetaW φ v K x * star (thetaW φ v K x)) * wE φ x).re := by
    rw [← re_int _ i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show _ = ((∑ K : MultiIdx n q, thetaW φ v K x * star (thetaW φ v K x)) * wE φ x).re
    unfold wE
    rw [Complex.re_mul_ofReal, Complex.re_sum]
    simp only [hns]
  have r3 : (∫ x, gradbarSq v x * Real.exp (-φ x)) =
      (∫ x, (∑ I : MultiIdx n (q + 1), ∑ j : Fin n,
        dbarPartial j (v I) x * star (dbarPartial j (v I) x)) * wE φ x).re := by
    rw [← re_int _ i3]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show _ = ((∑ I : MultiIdx n (q + 1), ∑ j : Fin n,
      dbarPartial j (v I) x * star (dbarPartial j (v I) x)) * wE φ x).re
    unfold wE gradbarSq
    rw [Complex.re_mul_ofReal]
    simp only [Complex.re_sum, hns]
  have r4 : (∫ x, leviC φ v x * Real.exp (-φ x)) =
      (∫ x, (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
        ddbarTest φ j k x * cext v j K x * star (cext v k K x)) * wE φ x).re := by
    rw [← re_int _ i4]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show _ = ((∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest φ j k x * cext v j K x * star (cext v k K x)) * wE φ x).re
    unfold wE leviC
    rw [Complex.re_mul_ofReal]
    simp only [Complex.re_sum]
  have h := congrArg Complex.re key
  rw [Complex.add_re, Complex.add_re] at h
  rw [r1, r2, r3, r4]
  exact h

end CConvexGromov.Paper
