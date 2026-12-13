import CConvexGromov.Standard.Mkh.PartAForms
import CConvexGromov.Standard.Mkh.WeakLeibniz
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Cut-off forms `χu` and their weak equations on `ℂⁿ` (Part A of the plan `mkh`)

For `u` with `∂̄u = f` and `ϑu = g` weakly on `D` and a test function `χ` on `D`:
`cutV χ u = χu`, `cutF χ u f = χf + ∂̄χ ∧ u`, `cutG χ u g = χg - ∂χ ⌟ u`, and
`∂̄(χu) = cutF`, `ϑ(χu) = cutG` weakly on all of `ℂⁿ` (`cut_weak`).
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

variable {n q : ℕ}

/-- `χu`. -/
noncomputable def cutV (χ : Cn n → ℝ) (u : L2Form n q) : CForm n q :=
  fun I x => (χ x : ℂ) * frm u I x

/-- `χf + ∂̄χ ∧ u`. -/
noncomputable def cutF (χ : Cn n → ℝ) (u : L2Form n q) (f : L2Form n (q + 1)) : CForm n (q + 1) :=
  fun J x => (χ x : ℂ) * frm f J x + wedgeC χ (frm u) J x

/-- `χg - ∂χ ⌟ u`. -/
noncomputable def cutG (χ : Cn n → ℝ) (u : L2Form n (q + 1)) (g : L2Form n q) : CForm n q :=
  fun K x => (χ x : ℂ) * frm g K x - dPhiContract χ u K x

lemma l2C_frm (u : L2Form n q) : L2C (frm u) := fun I => Lp.memLp (u.ofLp I)

lemma memLp_cs_mul {c h : Cn n → ℂ} (hc : Continuous c) (hcs : HasCompactSupport c)
    (hh : MemLp h 2 volume) : MemLp (fun x => c x * h x) 2 volume := by
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hc
  exact MemLp.of_le_mul hh (hc.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

lemma wedgeC_eq_sum_attach (χ : Cn n → ℝ) (w : CForm n q) (J : MultiIdx n (q + 1)) (x : Cn n) :
    wedgeC χ w J x = ∑ j ∈ J.1.attach,
      wedgeSign J.1 j.1 * dbarPartial j.1 (fun y => (χ y : ℂ)) x * w (J.erase j.1 j.2) x := by
  unfold wedgeC
  have h0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ J.1 →
      dbarPartial k (fun y => (χ y : ℂ)) x * extMul k (fun I => w I x) J = 0 := fun k _ hk => by
    rw [extMul_of_notMem k _ hk, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ J.1) h0, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [extMul_of_mem k.1 (fun I => w I x) k.2]
  ring

section cut

variable {χ : Cn n → ℝ} (hχ1 : ContDiff ℝ 1 (fun x => (χ x : ℂ)))
  (hχc : HasCompactSupport (fun x => (χ x : ℂ)))

include hχ1 hχc in
lemma memLp_cutV (u : L2Form n q) (I : MultiIdx n q) : MemLp (cutV χ u I) 2 volume :=
  memLp_cs_mul hχ1.continuous hχc (Lp.memLp _)

include hχ1 hχc in
lemma memLp_cutF (u : L2Form n q) (f : L2Form n (q + 1)) (J : MultiIdx n (q + 1)) :
    MemLp (cutF χ u f J) 2 volume :=
  (memLp_cs_mul hχ1.continuous hχc (Lp.memLp _)).add
    (memLp_finset_sum _ fun k _ => memLp_cs_mul (continuous_dbarPartial hχ1 k)
      (hasCompactSupport_dbarPartial hχc k)
      ((isCoord_extMul k J).memLp_comp fun I => Lp.memLp (u.ofLp I)))

include hχ1 hχc in
lemma memLp_cutG (u : L2Form n (q + 1)) (g : L2Form n q) (K : MultiIdx n q) :
    MemLp (cutG χ u g K) 2 volume :=
  (memLp_cs_mul hχ1.continuous hχc (Lp.memLp _)).sub
    (memLp_finset_sum _ fun j _ => memLp_cs_mul (continuous_dPartial hχ1 j)
      (hasCompactSupport_dPartial hχc j)
      ((isCoord_formCoeffExt j K).memLp_comp fun I => Lp.memLp (u.ofLp I)))

end cut

lemma cutV_eq_zero {χ : Cn n → ℝ} {x : Cn n} (hx : x ∉ tsupport (fun y => (χ y : ℂ)))
    (u : L2Form n q) (I : MultiIdx n q) : cutV χ u I x = 0 := by
  unfold cutV
  rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

lemma cutF_eq_zero {χ : Cn n → ℝ} {x : Cn n} (hx : x ∉ tsupport (fun y => (χ y : ℂ)))
    (u : L2Form n q) (f : L2Form n (q + 1)) (J : MultiIdx n (q + 1)) : cutF χ u f J x = 0 := by
  unfold cutF wedgeC
  rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_add]
  exact Finset.sum_eq_zero fun k _ => by
    rw [(eq_zero_of_notMem_tsupport hx k).2.1, zero_mul]

lemma cutG_eq_zero {χ : Cn n → ℝ} {x : Cn n} (hx : x ∉ tsupport (fun y => (χ y : ℂ)))
    (u : L2Form n (q + 1)) (g : L2Form n q) (K : MultiIdx n q) : cutG χ u g K x = 0 := by
  unfold cutG dPhiContract
  rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_sub, neg_eq_zero]
  exact Finset.sum_eq_zero fun j _ => by
    rw [(eq_zero_of_notMem_tsupport hx j).2.2, zero_mul]

lemma cext_cutV (χ : Cn n → ℝ) (u : L2Form n (q + 1)) (j : Fin n) (K : MultiIdx n q)
    (x : Cn n) : cext (cutV χ u) j K x = (χ x : ℂ) * cext (frm u) j K x :=
  cext_mul (fun x => (χ x : ℂ)) (frm u) j K x

lemma contrC_cutV (b χ : Cn n → ℝ) (u : L2Form n (q + 1)) (K : MultiIdx n q) (x : Cn n) :
    contrC b (cutV χ u) K x = (χ x : ℂ) * dPhiContract b u K x := by
  show (∑ j : Fin n, dPartial j (fun y => (b y : ℂ)) x * cext (cutV χ u) j K x) =
    (χ x : ℂ) * ∑ j : Fin n, dPartial j (fun y => (b y : ℂ)) x * cext (frm u) j K x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cext_cutV]
  ring

lemma leviC_cutV (b χ : Cn n → ℝ) (u : L2Form n (q + 1)) (x : Cn n) :
    leviC b (cutV χ u) x = χ x ^ 2 * leviFormForm b u x := by
  have ht : ∀ (p w w' : ℂ), (p * ((χ x : ℂ) * w) * star ((χ x : ℂ) * w')).re =
      χ x ^ 2 * (p * w * star w').re := by
    intro p w w'
    have h : p * ((χ x : ℂ) * w) * star ((χ x : ℂ) * w') =
        ((χ x ^ 2 : ℝ) : ℂ) * (p * w * star w') := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    rw [h, Complex.re_ofReal_mul]
  show (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      (ddbarTest b j k x * cext (cutV χ u) j K x * star (cext (cutV χ u) k K x)).re) =
    χ x ^ 2 * ∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      (ddbarTest b j k x * cext (frm u) j K x * star (cext (frm u) k K x)).re
  simp only [cext_cutV, ht, Finset.mul_sum]

/-- Pairing of a test form with an `L²` form, as integrals of coefficient functions. -/
lemma inner_testFormToL2 {D : Set (Cn n)} {r : ℕ} (w : CForm n r)
    (hw : ∀ I, IsTestFn D (w I)) (h : L2Form n r) :
    ⟪testFormToL2 w hw, h⟫_ℂ = ∑ I : MultiIdx n r, ∫ x, frm h I x * star (w I x) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [testFormToL2_ofLp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testFnToL2 (hw I).1.continuous (hw I).2.1] with x hx
  rw [hx]
  simp [RCLike.inner_apply, frm]

/-- The weak equation `ϑu = g` on `D`, tested with scalar test functions. -/
theorem weakTheta_of_isWeakTheta {D : Set (Cn n)} (u : L2Form n (q + 1)) (g : L2Form n q)
    (hg : IsWeakTheta D u g) (K : MultiIdx n q) (ψ : Cn n → ℂ) (hψ : IsTestFn D ψ) :
    (∫ x, frm g K x * ψ x) = ∑ j : Fin n, ∫ x, cext (frm u) j K x * dPartial j ψ x := by
  classical
  obtain ⟨w, hwd⟩ : ∃ w : CForm n q, ∀ K' x, w K' x = if K' = K then star (ψ x) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hwK : w K = fun x => star (ψ x) := funext fun x => by rw [hwd, if_pos rfl]
  have hwne : ∀ K', K' ≠ K → w K' = fun _ => 0 := fun K' h => funext fun x => by
    rw [hwd, if_neg h]
  have hstar : IsTestFn D (fun x => star (ψ x)) :=
    ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hψ.1, hψ.2.1.comp_left (star_zero _),
      (tsupport_comp_subset (star_zero _) ψ).trans hψ.2.2⟩
  have hw : ∀ K', IsTestFn D (w K') := fun K' => by
    by_cases h : K' = K
    · rw [h, hwK]; exact hstar
    · rw [hwne K' h]; exact isTestFn_zero D
  have key := hg.2 w hw
  rw [inner_testFormToL2, inner_testFormToL2] at key
  have hα : ∀ (x : Cn n) (k : Fin n) (K' : MultiIdx n q),
      dbarPartial k (w K') x = if K' = K then star (dPartial k ψ x) else 0 := by
    intro x k K'
    by_cases h : K' = K
    · rw [h, hwK, if_pos rfl, dbarPartial_star]
    · rw [hwne K' h, if_neg h, dbarPartial_const]
  have hpt : ∀ x, (∑ J : MultiIdx n (q + 1), frm u J x * star (classicalDbarCoeff w J x)) =
      ∑ j : Fin n, cext (frm u) j K x * dPartial j ψ x := by
    intro x
    have h1 : ∀ J : MultiIdx n (q + 1), frm u J x * star (classicalDbarCoeff w J x) =
        star (classicalDbarCoeff w J x * star (frm u J x)) := fun J => by
      rw [star_mul', star_star, mul_comm]
    have h2 : (∑ J : MultiIdx n (q + 1), classicalDbarCoeff w J x * star (frm u J x)) =
        ∑ k : Fin n, star (dPartial k ψ x) * star (cext (frm u) k K x) := by
      simp only [classicalDbarCoeff_eq_sum_extMul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_extMul_mul_star k (fun K' => dbarPartial k (w K') x) (fun J => frm u J x)]
      simp only [hα, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    simp only [h1]
    rw [← star_sum, h2, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul', star_star, star_star, mul_comm]
  have iJ : ∀ J : MultiIdx n (q + 1),
      Integrable (fun x => frm u J x * star (classicalDbarCoeff w J x)) volume := fun J =>
    integrable_l2_mul_cs (l2C_frm u J)
      (continuous_star.comp (isTestFn_classicalDbarCoeff hw J).1.continuous)
      ((isTestFn_classicalDbarCoeff hw J).2.1.comp_left (star_zero _))
  have ij : ∀ j : Fin n, Integrable (fun x => cext (frm u) j K x * dPartial j ψ x) volume :=
    fun j => integrable_l2_mul_cs (memLp_cext (l2C_frm u) j K) (hψ.dPartial j).1.continuous
      (hψ.dPartial j).2.1
  have hsingle : (∑ K' : MultiIdx n q, ∫ x, frm g K' x * star (w K' x)) =
      ∫ x, frm g K x * ψ x := by
    rw [Finset.sum_eq_single K (fun K' _ hne => ?_) (fun h => absurd (Finset.mem_univ K) h)]
    · rw [hwK]
      simp only [star_star]
    · rw [hwne K' hne]
      simp
  calc (∫ x, frm g K x * ψ x)
      = ∑ J : MultiIdx n (q + 1), ∫ x, frm u J x * star (classicalDbarCoeff w J x) := by
        rw [← hsingle, key]
    _ = ∫ x, ∑ J : MultiIdx n (q + 1), frm u J x * star (classicalDbarCoeff w J x) :=
        (integral_finset_sum _ fun J _ => iJ J).symm
    _ = ∫ x, ∑ j : Fin n, cext (frm u) j K x * dPartial j ψ x :=
        integral_congr_ae (Eventually.of_forall hpt)
    _ = ∑ j : Fin n, ∫ x, cext (frm u) j K x * dPartial j ψ x :=
        integral_finset_sum _ fun j _ => ij j

/-- Leibniz rule for the weak operators with a test function `χ` on `D`: the equations hold on
`D` and the products satisfy them on all of `ℂⁿ` (variant of `weak_leibniz`). -/
theorem weak_leibniz_local (D : Set (Cn n)) (χ : Cn n → ℂ) (hχD : IsTestFn D χ)
    (u : CForm n (q + 1)) (f : CForm n (q + 1 + 1)) (g : CForm n q) (hu : L2C u) (hf : L2C f)
    (hg : L2C g) (h1 : WeakDbar D u f)
    (h2 : ∀ (K : MultiIdx n q) (ψ : Cn n → ℂ), IsTestFn D ψ →
      (∫ x, g K x * ψ x) = ∑ j : Fin n, ∫ x, cext u j K x * dPartial j ψ x) :
    WeakDbar Set.univ (fun I x => χ x * u I x)
        (fun J x => χ x * f J x + ∑ j ∈ J.1.attach,
          wedgeSign J.1 j.1 * dbarPartial j.1 χ x * u (J.erase j.1 j.2) x) ∧
      WeakTheta (fun I x => χ x * u I x)
        (fun K x => χ x * g K x - ∑ j : Fin n, dPartial j χ x * cext u j K x) := by
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ 1 := by norm_num
  have hχ : ContDiff ℝ ∞ χ := hχD.1
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have cχ : Continuous χ := hχ.continuous
  have dχ : ∀ x, DifferentiableAt ℝ χ x := fun x => (hχ1.differentiable one_ne_zero) x
  constructor
  · intro J ψ hψ
    beta_reduce
    have hψ1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by simp)
    have cψ : Continuous ψ := hψ.1.continuous
    have hT : IsTestFn D (fun x => χ x * ψ x) :=
      ⟨hχ.mul hψ.1, hψ.2.1.mul_left, (tsupport_mul_subset_left).trans hχD.2.2⟩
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
    have hT : IsTestFn D (fun x => χ x * ψ x) :=
      ⟨hχ.mul hψ.1, hψ.2.1.mul_left, (tsupport_mul_subset_left).trans hχD.2.2⟩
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

/-- `∂̄(χu) = χf + ∂̄χ ∧ u` and `ϑ(χu) = χg - ∂χ ⌟ u` weakly on all of `ℂⁿ`. -/
theorem cut_weak {D : Set (Cn n)} (u : L2Form n (q + 1)) (f : L2Form n (q + 1 + 1))
    (g : L2Form n q) (hf : IsDbar D u f) (hg : IsWeakTheta D u g)
    (χ : Cn n → ℝ) (hχ : IsTestFn D (fun x => (χ x : ℂ))) :
    WeakDbar Set.univ (cutV χ u) (cutF χ u f) ∧ WeakTheta (cutV χ u) (cutG χ u g) := by
  have h := weak_leibniz_local D (fun x => (χ x : ℂ)) hχ (frm u) (frm f) (frm g) (l2C_frm u)
    (l2C_frm f) (l2C_frm g) hf.2 (weakTheta_of_isWeakTheta u g hg)
  have e : cutF χ u f = fun J x => (χ x : ℂ) * frm f J x + ∑ j ∈ J.1.attach,
      wedgeSign J.1 j.1 * dbarPartial j.1 (fun y => (χ y : ℂ)) x * frm u (J.erase j.1 j.2) x := by
    funext J x
    unfold cutF
    rw [wedgeC_eq_sum_attach]
  rw [e]
  exact h

end CConvexGromov.Standard.Mkh
