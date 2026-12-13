import CConvexGromov.Standard.Mkh.PartAForms

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh
open scoped ContDiff

/-- `[lem:R-box]` `∂̄ϑΘ + ϑ∂̄Θ = -□Θ` coefficientwise, `□ = ∑_j ∂_j ∂̄_j`, for every `(0,q+1)`-form
`Θ` with `C²` coefficients (in particular for test forms: `IsTestFn D (Θ I)` gives
`(hΘ I).1.of_le` the hypothesis). -/
theorem lem_18_23_11 {n q : ℕ} (Θ : CForm n (q + 1)) (hΘ : ∀ I, ContDiff ℝ 2 (Θ I))
    (I : MultiIdx n (q + 1)) (x : Cn n) :
    classicalDbarCoeff (thetaC Θ) I x + thetaC (classicalDbarCoeff Θ) I x =
      -∑ j : Fin n, dPartial j (dbarPartial j (Θ I)) x := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have dΘ : ∀ I' y, DifferentiableAt ℝ (Θ I') y := fun I' y =>
    ((hΘ I').differentiable (by norm_num)) y
  have hd1 : ∀ (j : Fin n) (I' : MultiIdx n (q + 1)), ContDiff ℝ 1 (dPartial j (Θ I')) :=
    fun j I' => contDiff_dPartial (hΘ I') h12 j
  have hb1 : ∀ (k : Fin n) (I' : MultiIdx n (q + 1)), ContDiff ℝ 1 (dbarPartial k (Θ I')) :=
    fun k I' => contDiff_dbarPartial (hΘ I') h12 k
  set H : Fin n → Fin n → MultiIdx n (q + 1) → ℂ :=
    fun j k I' => dbarPartial k (dPartial j (Θ I')) x with hH
  -- `∂̄ϑΘ = -∑_{j,k} e_k ι_j ∂̄_k ∂_j Θ`
  have hA : classicalDbarCoeff (thetaC Θ) I x =
      -∑ k : Fin n, ∑ j : Fin n, extMul k (formCoeffExt (H j k) j) I := by
    rw [classicalDbarCoeff_eq_sum_extMul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ K : MultiIdx n q,
        dbarPartial k (thetaC Θ K) x = -∑ j : Fin n, formCoeffExt (H j k) j K := by
      intro K
      have e : thetaC Θ K = fun y => -∑ j : Fin n, cext (fun I' => dPartial j (Θ I')) j K y := by
        funext y
        unfold thetaC
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        exact dPartial_cext Θ y (fun I' => dΘ I' y) j j K
      rw [e, dbarPartial_neg, dbarPartial_sum]
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        exact dbarPartial_cext (fun I' => dPartial j (Θ I')) x
          (fun I' => ((hd1 j I').differentiable one_ne_zero) x) k j K
      · intro j _
        exact ((contDiff_cext (fun I' => hd1 j I') j K).differentiable one_ne_zero) x
    simp only [h1]
    rw [extMul_neg, extMul_sum]
  -- `ϑ∂̄Θ = -∑_{j,k} ι_j e_k ∂_j ∂̄_k Θ`
  have hB : thetaC (classicalDbarCoeff Θ) I x =
      -∑ j : Fin n, ∑ k : Fin n, formCoeffExt (extMul k (H j k)) j I := by
    unfold thetaC
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dPartial_cext (classicalDbarCoeff Θ) x
      (fun J => ((contDiff_classicalDbarCoeff (k := 1) hΘ J).differentiable one_ne_zero) x) j j I]
    have h2 : ∀ J : MultiIdx n (q + 1 + 1),
        dPartial j (classicalDbarCoeff Θ J) x = ∑ k : Fin n, extMul k (H j k) J := by
      intro J
      have e : classicalDbarCoeff Θ J =
          fun y => ∑ k : Fin n, extMul k (fun I' => dbarPartial k (Θ I') y) J :=
        funext fun y => classicalDbarCoeff_eq_sum_extMul Θ J y
      rw [e, dPartial_sum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [(isCoord_extMul k J).dPartial_comp (fun I' => dbarPartial k (Θ I')) x
          (fun I' => ((hb1 k I').differentiable one_ne_zero) x) j]
        congr 1
        funext I'
        exact dPartial_dbarPartial_comm (hΘ I') j k x
      · intro k _
        exact (((isCoord_extMul k J).contDiff_comp (fun I' => hb1 k I')).differentiable
          one_ne_zero) x
    simp only [h2]
    exact formCoeffExt_sum _ _ j I
  have hC : ∀ j k : Fin n, extMul k (formCoeffExt (H j k) j) I +
      formCoeffExt (extMul k (H j k)) j I = if j = k then H j k I else 0 := fun j k => by
    rw [add_comm]
    exact formCoeffExt_extMul_add j k (H j k) I
  rw [hA, hB, Finset.sum_comm, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  simp only [hC, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact (dPartial_dbarPartial_comm (hΘ I) j j x).symm

end CConvexGromov.Paper
