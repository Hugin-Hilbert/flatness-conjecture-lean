-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.PartAForms
import CConvexGromov.Standard.Mkh.WeakLeibniz

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- The conjugate of a test function is a test function. -/
theorem isTestFn_star {n : ℕ} {D : Set (Cn n)} {φ : Cn n → ℂ} (hφ : IsTestFn D φ) :
    IsTestFn D (fun x => star (φ x)) := by
  have hsupp : Function.support (fun x => star (φ x)) = Function.support φ := by
    ext x; simp
  have htsupp : tsupport (fun x => star (φ x)) = tsupport φ := by
    rw [tsupport, tsupport, hsupp]
  refine ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hφ.1, ?_, ?_⟩
  · rw [HasCompactSupport, htsupp]; exact hφ.2.1
  · rw [htsupp]; exact hφ.2.2

/-- The pairing of a test form with an `L²` form, written with the representatives:
`⟪w, v⟫ = ∑_I ∫ v_I conj(w_I)`. -/
theorem inner_testFormToL2 {n q : ℕ} {D : Set (Cn n)} (w : CForm n q)
    (hw : ∀ I, IsTestFn D (w I)) (v : L2Form n q) :
    inner ℂ (testFormToL2 w hw) v = ∑ I, ∫ x, frm v I x * star (w I x) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [testFormToL2_ofLp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testFnToL2 (hw I).1.continuous (hw I).2.1] with x hx
  rw [hx]
  simp [RCLike.inner_apply, frm]

/-- An `L²` coefficient times the conjugate of a continuous compactly supported function is
integrable. -/
theorem integrable_frm_mul_star {n q : ℕ} (v : L2Form n q) (I : MultiIdx n q) {c : Cn n → ℂ}
    (hc : Continuous c) (hcs : HasCompactSupport c) :
    Integrable (fun x => frm v I x * star (c x)) volume := by
  have hsupp : Function.support (fun x => star (c x)) = Function.support c := by
    ext x; simp
  have hcs' : HasCompactSupport (fun x => star (c x)) := by
    rw [HasCompactSupport, tsupport, hsupp]; exact hcs
  exact integrable_l2_mul_cs (Lp.memLp _) (continuous_star.comp hc) hcs'

/-- Part (i): `(f, Φ) = (u, ϑΦ)` for test forms `Φ`. -/
private theorem part_one {n q : ℕ} (D : Set (Cn n)) (u : L2Form n (q + 1))
    (f : L2Form n (q + 1 + 1)) (hf : IsDbar D u f)
    (Φ : CForm n (q + 1 + 1)) (hΦ : ∀ J, IsTestFn D (Φ J))
    (hθ : ∀ I, IsTestFn D (thetaC Φ I)) :
    inner ℂ (testFormToL2 Φ hΦ) f = inner ℂ (testFormToL2 (thetaC Φ) hθ) u := by
  rw [inner_testFormToL2, inner_testFormToL2]
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have hL : ∀ J : MultiIdx n (q + 1 + 1), ∫ x, frm f J x * star (Φ J x) =
      -∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
        ∫ x, frm u (J.erase j.1 j.2) x * star (dPartial j.1 (Φ J) x) := by
    intro J
    have h := hf.2 J _ (isTestFn_star (hΦ J))
    simp only [dbarPartial_star] at h
    exact h
  have hI : ∀ (I : MultiIdx n (q + 1)) (J : MultiIdx n (q + 1 + 1)) (j : Fin n),
      Integrable (fun x => frm u I x * star (dPartial j (Φ J) x)) volume := fun I J j =>
    integrable_frm_mul_star u I ((hΦ J).dPartial j).1.continuous ((hΦ J).dPartial j).2.1
  have hpt : ∀ x, ∑ J : MultiIdx n (q + 1 + 1), ∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
        (frm u (J.erase j.1 j.2) x * star (dPartial j.1 (Φ J) x)) =
      -∑ K : MultiIdx n (q + 1), frm u K x * star (thetaC Φ K x) := by
    intro x
    have ha : ∀ J : MultiIdx n (q + 1 + 1), ∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
          (frm u (J.erase j.1 j.2) x * star (dPartial j.1 (Φ J) x)) =
        ∑ k : Fin n, extMul k (fun I => frm u I x) J * star (dPartial k (Φ J) x) := by
      intro J
      have h0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ J.1 →
          extMul k (fun I => frm u I x) J * star (dPartial k (Φ J) x) = 0 := fun k _ hk => by
        rw [extMul_of_notMem k _ hk, zero_mul]
      have e1 : ∑ k ∈ J.1, extMul k (fun I => frm u I x) J * star (dPartial k (Φ J) x) =
          ∑ k : Fin n, extMul k (fun I => frm u I x) J * star (dPartial k (Φ J) x) :=
        Finset.sum_subset (Finset.subset_univ J.1) h0
      rw [← e1, ← Finset.sum_attach J.1
        (fun k => extMul k (fun I => frm u I x) J * star (dPartial k (Φ J) x))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [extMul_of_mem j.1 _ j.2]
      ring
    simp_rw [ha]
    rw [Finset.sum_comm]
    have hb : ∀ k : Fin n, ∑ J : MultiIdx n (q + 1 + 1),
          extMul k (fun I => frm u I x) J * star (dPartial k (Φ J) x) =
        ∑ K : MultiIdx n (q + 1), frm u K x *
          star (formCoeffExt (fun J => dPartial k (Φ J) x) k K) := fun k =>
      sum_extMul_mul_star k (fun I => frm u I x) (fun J => dPartial k (Φ J) x)
    simp_rw [hb]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hth : thetaC Φ K x = -∑ k : Fin n, formCoeffExt (fun J => dPartial k (Φ J) x) k K := by
      unfold thetaC
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      exact dPartial_cext Φ x
        (fun I => ((hΦ I).1.differentiable (by simp)) x) k k K
    rw [hth, star_neg, star_sum, mul_neg, neg_neg, Finset.mul_sum]
  calc ∑ J : MultiIdx n (q + 1 + 1), ∫ x, frm f J x * star (Φ J x)
      = -∫ x, ∑ J : MultiIdx n (q + 1 + 1), ∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
          (frm u (J.erase j.1 j.2) x * star (dPartial j.1 (Φ J) x)) := by
        rw [integral_finsetSum _ fun J _ => integrable_finsetSum _ fun j _ =>
          (hI _ J j.1).const_mul _, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [hL J, integral_finsetSum _ fun j _ => (hI _ J j.1).const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]
    _ = ∫ x, ∑ K : MultiIdx n (q + 1), frm u K x * star (thetaC Φ K x) := by
        simp_rw [hpt]
        rw [integral_neg, neg_neg]
    _ = ∑ K : MultiIdx n (q + 1), ∫ x, frm u K x * star (thetaC Φ K x) :=
        integral_finsetSum _ fun K _ =>
          integrable_frm_mul_star u K (hθ K).1.continuous (hθ K).2.1

/-- Part (ii): `g = ∂̄*u` on `D` gives `g = ϑu` weakly on `D`. -/
private theorem part_two {n q : ℕ} (D : Set (Cn n)) (u : L2Form n (q + 1)) (g : L2Form n q)
    (hg : IsDbarStar D u g) : IsWeakTheta D u g :=
  ⟨hg.1, fun w hw => hg.2 (testFormToL2 w hw)
    (testFormToL2 (classicalDbarCoeff w) (isTestFn_classicalDbarCoeff hw))
    (supportedIn_testFormToL2 w hw) (isDbar_testForm w hw)⟩

/-- Part (iii): for `u` supported in `U` with `g = ∂̄*u` on `U`, `ϑu = g` in distributions on
`ℂⁿ`. -/
private theorem part_three {n q : ℕ} (U : Set (Cn n)) (u : L2Form n (q + 1)) (g : L2Form n q)
    (hU : IsOpen U) (hu : SupportedIn U u) (hg : IsDbarStar U u g) :
    WeakTheta (frm u) (frm g) := by
  classical
  have hguniv : IsDbarStar (Set.univ : Set (Cn n)) u g :=
    hg.zeroExt (Set.subset_univ U) hU.measurableSet hu
  have hw := part_two Set.univ u g hguniv
  intro K ψ hψ
  -- the test form with the single coefficient `conj ψ` at `K`
  set w : CForm n q := fun I x => if I = K then star (ψ x) else 0 with hwdef
  have hwt : ∀ I, IsTestFn (Set.univ : Set (Cn n)) (w I) := by
    intro I
    by_cases hIK : I = K
    · have : w I = fun x => star (ψ x) := by funext x; simp [hwdef, hIK]
      rw [this]; exact isTestFn_star hψ
    · have : w I = (0 : Cn n → ℂ) := by funext x; simp [hwdef, hIK]
      rw [this]; exact isTestFn_zero _
  have key := hw.2 w hwt
  rw [inner_testFormToL2, inner_testFormToL2] at key
  -- right-hand side: only the coefficient `K` survives
  have hR : ∑ I : MultiIdx n q, ∫ x, frm g I x * star (w I x) = ∫ x, frm g K x * ψ x := by
    rw [Finset.sum_eq_single K]
    · simp [hwdef]
    · intro I _ hIK
      simp [hwdef, hIK]
    · intro h; exact absurd (Finset.mem_univ K) h
  -- left-hand side
  have hd : ∀ (k : Fin n) (I : MultiIdx n q) (x : Cn n),
      dbarPartial k (w I) x = if I = K then star (dPartial k ψ x) else 0 := by
    intro k I x
    by_cases hIK : I = K
    · have : w I = fun x => star (ψ x) := by funext x; simp [hwdef, hIK]
      rw [this, dbarPartial_star, if_pos hIK]
    · have : w I = fun _ => (0 : ℂ) := by funext x; simp [hwdef, hIK]
      rw [this, dbarPartial_const, if_neg hIK]
  have hpt : ∀ x, ∑ J : MultiIdx n (q + 1), frm u J x * star (classicalDbarCoeff w J x) =
      ∑ j : Fin n, cext (frm u) j K x * dPartial j ψ x := by
    intro x
    have h1 : ∀ J : MultiIdx n (q + 1), frm u J x * star (classicalDbarCoeff w J x) =
        ∑ k : Fin n, frm u J x * star (extMul k (fun I => dbarPartial k (w I) x) J) := by
      intro J
      rw [classicalDbarCoeff_eq_sum_extMul, star_sum, Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 := sum_extMul_mul_star k (fun I => dbarPartial k (w I) x) (fun J => frm u J x)
    have h3 : ∑ J : MultiIdx n (q + 1),
          frm u J x * star (extMul k (fun I => dbarPartial k (w I) x) J) =
        star (∑ J : MultiIdx n (q + 1),
          extMul k (fun I => dbarPartial k (w I) x) J * star (frm u J x)) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [star_mul', star_star, mul_comm]
    rw [h3, h2, star_sum, Finset.sum_eq_single K]
    · rw [hd k K x, if_pos rfl, star_mul', star_star, star_star, mul_comm]
      rfl
    · intro I _ hIK
      rw [hd k I x, if_neg hIK, zero_mul, star_zero]
    · intro h; exact absurd (Finset.mem_univ K) h
  have hIJ : ∀ J : MultiIdx n (q + 1),
      Integrable (fun x => frm u J x * star (classicalDbarCoeff w J x)) volume := fun J =>
    integrable_frm_mul_star u J (isTestFn_classicalDbarCoeff hwt J).1.continuous
      (isTestFn_classicalDbarCoeff hwt J).2.1
  have hIj : ∀ j : Fin n, Integrable (fun x => cext (frm u) j K x * dPartial j ψ x) volume :=
    fun j => integrable_l2_mul_cs (memLp_cext (fun I => Lp.memLp _) j K)
      (hψ.dPartial j).1.continuous (hψ.dPartial j).2.1
  have hLHS : ∑ J : MultiIdx n (q + 1), ∫ x, frm u J x * star (classicalDbarCoeff w J x) =
      ∑ j : Fin n, ∫ x, cext (frm u) j K x * dPartial j ψ x := by
    rw [← integral_finsetSum _ fun J _ => hIJ J, ← integral_finsetSum _ fun j _ => hIj j]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [hR, hLHS] at key
  exact key.symm

/-- `[lem:R-weak-forms]` The weak equations as pairings. (i) `∂̄u = f` weakly on `D` gives
`(f, Φ) = (u, ϑΦ)` for test `(0,q+2)`-forms `Φ` on `D`. (ii) `g = ∂̄*u` on `D` gives `g = ϑu` weakly
on `D`. (iii) If moreover `u` is supported in the open set `U` and `g = ∂̄*u` on `U`, then `ϑu = g`
in distributions on all of `ℂⁿ`: `∑_j ∫ (∂_j ω) u_{jK} = ∫ ω g_K` for all `ω ∈ C_c^∞(ℂⁿ)`. -/
theorem lem_18_23_31 {n q : ℕ} :
    (∀ (D : Set (Cn n)) (u : L2Form n (q + 1)) (f : L2Form n (q + 1 + 1)), IsDbar D u f →
      ∀ (Φ : CForm n (q + 1 + 1)) (hΦ : ∀ J, IsTestFn D (Φ J))
        (hθ : ∀ I, IsTestFn D (thetaC Φ I)),
        inner ℂ (testFormToL2 Φ hΦ) f = inner ℂ (testFormToL2 (thetaC Φ) hθ) u) ∧
    (∀ (D : Set (Cn n)) (u : L2Form n (q + 1)) (g : L2Form n q),
      IsDbarStar D u g → IsWeakTheta D u g) ∧
    (∀ (U : Set (Cn n)) (u : L2Form n (q + 1)) (g : L2Form n q), IsOpen U → SupportedIn U u →
      IsDbarStar U u g → WeakTheta (frm u) (frm g)) :=
  ⟨fun D u f hf Φ hΦ hθ => part_one D u f hf Φ hΦ hθ, fun D u g hg => part_two D u g hg,
    fun U u g hU hu hg => part_three U u g hU hu hg⟩

end CConvexGromov.Paper
