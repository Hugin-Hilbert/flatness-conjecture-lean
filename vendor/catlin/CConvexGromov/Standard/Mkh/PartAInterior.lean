import CConvexGromov.Standard.Mkh.PartAForms

/-!
# The interior identity in complex form (Part A of the plan `mkh`)
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff

variable {n q : ℕ}

lemma sum3_rot {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

lemma integral_sum3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → Cn n → ℂ) (hF : ∀ a b c, Integrable (F a b c) volume) :
    ∫ x, ∑ a, ∑ b, ∑ c, F a b c x = ∑ a, ∑ b, ∑ c, ∫ x, F a b c x := by
  rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ =>
    integrable_finset_sum _ fun c _ => hF a b c]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finset_sum _ fun b _ => integrable_finset_sum _ fun c _ => hF a b c]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finset_sum _ fun c _ => hF a b c]

/-- Pointwise: `|∂̄v|² = |∇̄v|² - ∑_{K,j,k} ∂̄_j v_{kK} conj(∂̄_k v_{jK})`. -/
theorem sum_classicalDbarCoeff_mul_star (v : CForm n (q + 1)) (x : Cn n)
    (hd : ∀ I, DifferentiableAt ℝ (v I) x) :
    ∑ J : MultiIdx n (q + 1 + 1), classicalDbarCoeff v J x * star (classicalDbarCoeff v J x) =
      (∑ I : MultiIdx n (q + 1), ∑ j : Fin n,
          dbarPartial j (v I) x * star (dbarPartial j (v I) x)) -
        ∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
          dbarPartial j (cext v k K) x * star (dbarPartial k (cext v j K) x) := by
  obtain ⟨D, hD⟩ : ∃ D : Fin n → MultiIdx n (q + 1) → ℂ, ∀ j I, D j I = dbarPartial j (v I) x :=
    ⟨_, fun _ _ => rfl⟩
  have hDf : ∀ j, (fun I => dbarPartial j (v I) x) = D j := fun j => funext fun I => (hD j I).symm
  have h1 : ∀ J, classicalDbarCoeff v J x * star (classicalDbarCoeff v J x) =
      ∑ j, ∑ k, extMul j (D j) J * star (extMul k (D k) J) := by
    intro J
    rw [classicalDbarCoeff_eq_sum_extMul, star_sum, Finset.sum_mul_sum]
    simp only [hDf]
  have h2 : ∀ (j k : Fin n) (K : MultiIdx n q),
      dbarPartial j (cext v k K) x = formCoeffExt (D j) k K := fun j k K => by
    rw [dbarPartial_cext v x hd j k K, hDf]
  have h3 : ∑ J : MultiIdx n (q + 1 + 1), ∑ j, ∑ k, extMul j (D j) J * star (extMul k (D k) J) =
      ∑ j, ∑ k, ∑ J : MultiIdx n (q + 1 + 1), extMul j (D j) J * star (extMul k (D k) J) :=
    (sum3_rot _).symm
  have h4 : (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      formCoeffExt (D j) k K * star (formCoeffExt (D k) j K)) =
      ∑ j : Fin n, ∑ k : Fin n, ∑ K : MultiIdx n q,
        formCoeffExt (D j) k K * star (formCoeffExt (D k) j K) := (sum3_rot _).symm
  have h5 : (∑ I : MultiIdx n (q + 1), ∑ j : Fin n, D j I * star (D j I)) =
      ∑ j : Fin n, ∑ I : MultiIdx n (q + 1), D j I * star (D j I) := Finset.sum_comm
  simp only [h1, h2, ← hD]
  rw [h3, h4, h5]
  simp only [sum_extMul_mul_star_extMul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

section integrals

variable (φ : Cn n → ℝ) (v : CForm n (q + 1))

/-- The interior identity for complex integrals. -/
theorem interior_identity_complex (hφ : ContDiff ℝ 2 φ) (hv : ∀ I, ContDiff ℝ 2 (v I))
    (hvc : ∀ I, HasCompactSupport (v I)) :
    (∫ x, (∑ J : MultiIdx n (q + 1 + 1),
        classicalDbarCoeff v J x * star (classicalDbarCoeff v J x)) * wE φ x) +
      (∫ x, (∑ K : MultiIdx n q, thetaW φ v K x * star (thetaW φ v K x)) * wE φ x) =
    (∫ x, (∑ I : MultiIdx n (q + 1), ∑ j : Fin n,
        dbarPartial j (v I) x * star (dbarPartial j (v I) x)) * wE φ x) +
      ∫ x, (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
        ddbarTest φ j k x * cext v j K x * star (cext v k K x)) * wE φ x := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hv1 : ∀ I, ContDiff ℝ 1 (v I) := fun I => (hv I).of_le (by norm_num)
  have dv : ∀ I x, DifferentiableAt ℝ (v I) x := fun I x => ((hv1 I).differentiable one_ne_zero) x
  have hw2 : ∀ j K, ContDiff ℝ 2 (cext v j K) := contDiff_cext hv
  have hw1 : ∀ j K, ContDiff ℝ 1 (cext v j K) := contDiff_cext hv1
  have hwc : ∀ j K, HasCompactSupport (cext v j K) := hasCompactSupport_cext hvc
  have hS : IsCompact (formSupp v) := isCompact_formSupp hvc
  have cE : Continuous (wE φ) := (contDiff_wE hφ1).continuous
  have cs : ∀ {u : Cn n → ℂ}, Continuous u → Continuous fun x => star (u x) :=
    fun hu => continuous_star.comp hu
  -- the three families of integrals
  obtain ⟨X, hX⟩ : ∃ X : MultiIdx n q → Fin n → Fin n → ℂ, ∀ K j k, X K j k =
      ∫ x, dbarPartial j (cext v k K) x * star (dbarPartial k (cext v j K) x) * wE φ x :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : MultiIdx n q → Fin n → Fin n → ℂ, ∀ K j k, Y K j k =
      ∫ x, ddbarTest φ j k x * cext v j K x * star (cext v k K x) * wE φ x :=
    ⟨_, fun _ _ _ => rfl⟩
  have hZ : ∀ (K : MultiIdx n q) (j k : Fin n),
      (∫ x, deltaW φ j (cext v j K) x * star (deltaW φ k (cext v k K) x) * wE φ x) =
        X K k j + Y K j k := fun K j k => by
    rw [hX, hY]
    exact ibp_twice φ hφ (cext v j K) (cext v k K) (hw2 j K) (hw2 k K) (hwc j K) (hwc k K) j k
  have iX : ∀ (K : MultiIdx n q) (j k : Fin n), Integrable (fun x =>
      dbarPartial j (cext v k K) x * star (dbarPartial k (cext v j K) x) * wE φ x) volume :=
    fun K j k => integrable_of_cont_vanish hS
      (((continuous_dbarPartial (hw1 k K) j).mul (cs (continuous_dbarPartial (hw1 j K) k))).mul cE)
      fun x hx => by simp [(cext_deriv_eq_zero_of_notMem_formSupp hx k K j).2.1]
  have iY : ∀ (K : MultiIdx n q) (j k : Fin n), Integrable (fun x =>
      ddbarTest φ j k x * cext v j K x * star (cext v k K x) * wE φ x) volume :=
    fun K j k => integrable_of_cont_vanish hS
      ((((continuous_ddbarTest hφ j k).mul (hw1 j K).continuous).mul
        (cs (hw1 k K).continuous)).mul cE)
      fun x hx => by simp [cext_eq_zero_of_notMem_formSupp hx j K]
  have iZ : ∀ (K : MultiIdx n q) (j k : Fin n), Integrable (fun x =>
      deltaW φ j (cext v j K) x * star (deltaW φ k (cext v k K) x) * wE φ x) volume :=
    fun K j k => integrable_of_cont_vanish hS
      (((continuous_deltaW hφ1 (hw1 j K) j).mul (cs (continuous_deltaW hφ1 (hw1 k K) k))).mul cE)
      fun x hx => by
        simp [deltaW_eq_zero_of_notMem_tsupport φ
          (fun h => hx (tsupport_cext_subset v j K h)) j]
  have iG : Integrable (fun x => (∑ I : MultiIdx n (q + 1), ∑ j : Fin n,
      dbarPartial j (v I) x * star (dbarPartial j (v I) x)) * wE φ x) volume :=
    integrable_of_cont_vanish hS
      ((continuous_finsetSum _ fun I _ => continuous_finsetSum _ fun j _ =>
        (continuous_dbarPartial (hv1 I) j).mul (cs (continuous_dbarPartial (hv1 I) j))).mul cE)
      fun x hx => by
        have h0 : ∀ (I : MultiIdx n (q + 1)) (j : Fin n), dbarPartial j (v I) x = 0 :=
          fun I j => (coeff_eq_zero_of_notMem_formSupp hx I j).2.1
        simp [h0]
  have A1 : (∫ x, (∑ J : MultiIdx n (q + 1 + 1),
        classicalDbarCoeff v J x * star (classicalDbarCoeff v J x)) * wE φ x) =
      (∫ x, (∑ I : MultiIdx n (q + 1), ∑ j : Fin n,
        dbarPartial j (v I) x * star (dbarPartial j (v I) x)) * wE φ x) -
        ∑ K, ∑ j, ∑ k, X K j k := by
    have hpt : ∀ x, (∑ J : MultiIdx n (q + 1 + 1),
        classicalDbarCoeff v J x * star (classicalDbarCoeff v J x)) * wE φ x =
        (∑ I : MultiIdx n (q + 1), ∑ j : Fin n,
          dbarPartial j (v I) x * star (dbarPartial j (v I) x)) * wE φ x -
        ∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
          dbarPartial j (cext v k K) x * star (dbarPartial k (cext v j K) x) * wE φ x := by
      intro x
      rw [sum_classicalDbarCoeff_mul_star v x (fun I => dv I x), sub_mul]
      simp only [Finset.sum_mul]
    simp only [hpt]
    rw [integral_sub iG (integrable_finset_sum _ fun K _ => integrable_finset_sum _ fun j _ =>
      integrable_finset_sum _ fun k _ => iX K j k), integral_sum3 _ iX]
    simp only [hX]
  have A2 : (∫ x, (∑ K : MultiIdx n q, thetaW φ v K x * star (thetaW φ v K x)) * wE φ x) =
      ∑ K, ∑ j, ∑ k, (X K k j + Y K j k) := by
    have hpt : ∀ x, (∑ K : MultiIdx n q, thetaW φ v K x * star (thetaW φ v K x)) * wE φ x =
        ∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
          deltaW φ j (cext v j K) x * star (deltaW φ k (cext v k K) x) * wE φ x := by
      intro x
      have h : ∀ K : MultiIdx n q, thetaW φ v K x * star (thetaW φ v K x) =
          ∑ j : Fin n, ∑ k : Fin n,
            deltaW φ j (cext v j K) x * star (deltaW φ k (cext v k K) x) := by
        intro K
        rw [thetaW_eq, star_neg, neg_mul_neg, star_sum, Finset.sum_mul_sum]
      simp only [h, Finset.sum_mul]
    simp only [hpt]
    rw [integral_sum3 _ iZ]
    simp only [hZ]
  have A4 : (∫ x, (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
        ddbarTest φ j k x * cext v j K x * star (cext v k K x)) * wE φ x) =
      ∑ K, ∑ j, ∑ k, Y K j k := by
    simp only [Finset.sum_mul]
    rw [integral_sum3 _ iY]
    simp only [hY]
  have hsw : ∑ K, ∑ j, ∑ k, X K k j = ∑ K, ∑ j, ∑ k, X K j k :=
    Finset.sum_congr rfl fun K _ => Finset.sum_comm
  rw [A1, A2, A4]
  simp only [Finset.sum_add_distrib]
  rw [hsw]
  ring

end integrals

end CConvexGromov.Standard.Mkh
