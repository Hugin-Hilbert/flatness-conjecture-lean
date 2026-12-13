import CConvexGromov.Standard.Mkh.Defs
import CConvexGromov.Standard.Mkh.Wirtinger

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- An `L²` function times a continuous compactly supported function is integrable. -/
theorem integrable_l2_mul_cs {n : ℕ} {u c : Cn n → ℂ} (hu : MemLp u 2 volume)
    (hc : Continuous c) (hcs : HasCompactSupport c) : Integrable (fun x => u x * c x) volume :=
  MemLp.integrable_mul hu (hc.memLp_of_hasCompactSupport hcs : MemLp c 2 volume)

theorem cext_mul {n q : ℕ} (χ : Cn n → ℂ) (u : CForm n (q + 1)) (j : Fin n) (K : MultiIdx n q)
    (x : Cn n) : cext (fun I x => χ x * u I x) j K x = χ x * cext u j K x := by
  unfold cext formCoeffExt
  split_ifs <;> ring

theorem memLp_cext {n q : ℕ} {u : CForm n (q + 1)} (hu : L2C u) (j : Fin n) (K : MultiIdx n q) :
    MemLp (cext u j K) 2 volume := by
  by_cases hj : j ∈ K.1
  · have : cext u j K = fun _ => 0 := by
      funext x; simp [cext, formCoeffExt, hj]
    rw [this]; exact MemLp.zero
  · have : cext u j K = fun x => wedgeSign K.1 j *
        u ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩ x := by
      funext x; simp [cext, formCoeffExt, hj]
    rw [this]; exact (hu _).const_mul _

/-- `[lem:mkh-leibniz]` Leibniz rule for the weak operators: for `χ ∈ C_c^∞(ℂⁿ)`,
`∂̄(χu) = χ ∂̄u + ∂̄χ ∧ u` weakly on `U` and `ϑ(χu) = χ ϑu - ∂χ ⌟ u` in distributions on `ℂⁿ`. -/
theorem weak_leibniz {n q : ℕ} (U : Set (Cn n)) (hU : IsOpen U) (χ : Cn n → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (u : CForm n (q + 1))
    (f : CForm n (q + 1 + 1)) (g : CForm n q) (hu : L2C u) (hf : L2C f) (hg : L2C g)
    (h1 : WeakDbar U u f) (h2 : WeakTheta u g) :
    WeakDbar U (fun I x => χ x * u I x)
        (fun J x => χ x * f J x + ∑ j ∈ J.1.attach,
          wedgeSign J.1 j.1 * dbarPartial j.1 χ x * u (J.erase j.1 j.2) x) ∧
      WeakTheta (fun I x => χ x * u I x)
        (fun K x => χ x * g K x - ∑ j : Fin n, dPartial j χ x * cext u j K x) := by
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ 1 := by norm_num
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have cχ : Continuous χ := hχ.continuous
  have dχ : ∀ x, DifferentiableAt ℝ χ x := fun x => (hχ1.differentiable one_ne_zero) x
  constructor
  · intro J ψ hψ
    beta_reduce
    have hψ1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by simp)
    have cψ : Continuous ψ := hψ.1.continuous
    have hT : IsTestFn U (fun x => χ x * ψ x) :=
      ⟨hχ.mul hψ.1, hψ.2.1.mul_left, (tsupport_mul_subset_right).trans hψ.2.2⟩
    have key := h1 J _ hT
    have cdχ : ∀ j : Fin n, Continuous (dbarPartial j χ) := fun j =>
      (contDiff_dbarPartial hχ1 h01 j).continuous
    have cdψ : ∀ j : Fin n, Continuous (dbarPartial j ψ) := fun j =>
      (contDiff_dbarPartial hψ1 h01 j).continuous
    have sdψ : ∀ j : Fin n, HasCompactSupport (dbarPartial j ψ) := fun j =>
      hψ.2.1.mono' ((subset_tsupport _).trans (tsupport_dbarPartial_subset j ψ))
    have ia : ∀ (I : MultiIdx n (q + 1)) (j : Fin n),
        Integrable (fun x => u I x * (dbarPartial j χ x * ψ x)) volume := fun I j =>
      integrable_l2_mul_cs (hu I) ((cdχ j).mul cψ) hψ.2.1.mul_left
    have ib : ∀ (I : MultiIdx n (q + 1)) (j : Fin n),
        Integrable (fun x => u I x * (χ x * dbarPartial j ψ x)) volume := fun I j =>
      integrable_l2_mul_cs (hu I) (cχ.mul (cdψ j)) (sdψ j).mul_left
    have hsplit : ∀ (I : MultiIdx n (q + 1)) (j : Fin n),
        (∫ x, u I x * dbarPartial j (fun y => χ y * ψ y) x) =
          (∫ x, u I x * (dbarPartial j χ x * ψ x)) +
            ∫ x, u I x * (χ x * dbarPartial j ψ x) := by
      intro I j
      rw [← integral_add (ia I j) (ib I j)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show u I x * dbarPartial j (fun y => χ y * ψ y) x = _
      rw [dbarPartial_mul (f := χ) (g := ψ) (dχ x) ((hψ1.differentiable one_ne_zero) x)]
      ring
    have i0 : Integrable (fun x => f J x * (χ x * ψ x)) volume :=
      integrable_l2_mul_cs (hf J) (cχ.mul cψ) hψ.2.1.mul_left
    have lhs : (∫ x, (χ x * f J x + ∑ j ∈ J.1.attach,
          wedgeSign J.1 j.1 * dbarPartial j.1 χ x * u (J.erase j.1 j.2) x) * ψ x) =
        (∫ x, f J x * (χ x * ψ x)) + ∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
          ∫ x, u (J.erase j.1 j.2) x * (dbarPartial j.1 χ x * ψ x) := by
      have i1 : ∀ j ∈ J.1.attach, Integrable (fun x => wedgeSign J.1 j.1 *
          (u (J.erase j.1 j.2) x * (dbarPartial j.1 χ x * ψ x))) volume := fun j _ =>
        (ia _ _).const_mul _
      rw [← Finset.sum_congr rfl (fun j _ => integral_const_mul (wedgeSign J.1 j.1) _),
        ← integral_finset_sum _ i1, ← integral_add i0 (integrable_finset_sum _ i1)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    rw [lhs, key, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsplit, show (∫ x, χ x * u (J.erase j.1 j.2) x * dbarPartial j.1 ψ x) =
      ∫ x, u (J.erase j.1 j.2) x * (χ x * dbarPartial j.1 ψ x) from
      integral_congr_ae (Eventually.of_forall fun x => by ring)]
    ring
  · intro K ψ hψ
    beta_reduce
    have hψ1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by simp)
    have cψ : Continuous ψ := hψ.1.continuous
    have hT : IsTestFn Set.univ (fun x => χ x * ψ x) :=
      ⟨hχ.mul hψ.1, hψ.2.1.mul_left, Set.subset_univ _⟩
    have key := h2 K _ hT
    have cdχ : ∀ j : Fin n, Continuous (dPartial j χ) := fun j =>
      (contDiff_dPartial hχ1 h01 j).continuous
    have cdψ : ∀ j : Fin n, Continuous (dPartial j ψ) := fun j =>
      (contDiff_dPartial hψ1 h01 j).continuous
    have sdψ : ∀ j : Fin n, HasCompactSupport (dPartial j ψ) := fun j =>
      hψ.2.1.mono' ((subset_tsupport _).trans (tsupport_dPartial_subset j ψ))
    have ia : ∀ j : Fin n,
        Integrable (fun x => cext u j K x * (dPartial j χ x * ψ x)) volume := fun j =>
      integrable_l2_mul_cs (memLp_cext hu j K) ((cdχ j).mul cψ) hψ.2.1.mul_left
    have ib : ∀ j : Fin n,
        Integrable (fun x => cext u j K x * (χ x * dPartial j ψ x)) volume := fun j =>
      integrable_l2_mul_cs (memLp_cext hu j K) (cχ.mul (cdψ j)) (sdψ j).mul_left
    have hsplit : ∀ j : Fin n,
        (∫ x, cext u j K x * dPartial j (fun y => χ y * ψ y) x) =
          (∫ x, cext u j K x * (dPartial j χ x * ψ x)) +
            ∫ x, cext u j K x * (χ x * dPartial j ψ x) := by
      intro j
      rw [← integral_add (ia j) (ib j)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show cext u j K x * dPartial j (fun y => χ y * ψ y) x = _
      rw [dPartial_mul (f := χ) (g := ψ) (dχ x) ((hψ1.differentiable one_ne_zero) x)]
      ring
    have i0 : Integrable (fun x => g K x * (χ x * ψ x)) volume :=
      integrable_l2_mul_cs (hg K) (cχ.mul cψ) hψ.2.1.mul_left
    have lhs : (∫ x, (χ x * g K x - ∑ j : Fin n, dPartial j χ x * cext u j K x) * ψ x) =
        (∫ x, g K x * (χ x * ψ x)) -
          ∑ j : Fin n, ∫ x, cext u j K x * (dPartial j χ x * ψ x) := by
      have i1 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          Integrable (fun x => cext u j K x * (dPartial j χ x * ψ x)) volume := fun j _ => ia j
      rw [← integral_finset_sum _ i1, ← integral_sub i0 (integrable_finset_sum _ i1)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [sub_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    rw [lhs, key, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsplit, show (∫ x, cext (fun I x => χ x * u I x) j K x * dPartial j ψ x) =
      ∫ x, cext u j K x * (χ x * dPartial j ψ x) from
      integral_congr_ae (Eventually.of_forall fun x => by simp only [cext_mul]; ring)]
    ring

end CConvexGromov.Standard.Mkh
