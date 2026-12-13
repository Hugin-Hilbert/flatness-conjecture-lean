import CConvexGromov.Standard.Mkh.PartAMollify

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- `[lem:R-interior-approx]` If `∂̄u = f` and `ϑu = g` weakly on the open set `D` and `χ` is a real
test function on `D`, then `χu` is the `L²` limit of test forms `v_m` on `D`, all supported in one
compact subset `S` of `D`, with `∂̄v_m → χf + ∂̄χ ∧ u` and `ϑv_m → χg - ∂χ ⌟ u` in `L²`. -/
theorem lem_18_23_9 {n q : ℕ} (D : Set (Cn n)) (hD : IsOpen D)
    (u : L2Form n (q + 1)) (f : L2Form n (q + 1 + 1)) (g : L2Form n q)
    (hf : IsDbar D u f) (hg : IsWeakTheta D u g)
    (χ : Cn n → ℝ) (hχ : IsTestFn D (fun x => (χ x : ℂ))) :
    ∃ (S : Set (Cn n)) (v : ℕ → CForm n (q + 1)), IsCompact S ∧ S ⊆ D ∧
      (∀ m I, IsTestFn D (v m I) ∧ tsupport (v m I) ⊆ S) ∧
      (∀ I, Tendsto (fun m => eLpNorm (fun x => v m I x - (χ x : ℂ) * frm u I x) 2 volume)
        atTop (𝓝 0)) ∧
      (∀ J, Tendsto (fun m => eLpNorm (fun x => classicalDbarCoeff (v m) J x -
          ((χ x : ℂ) * frm f J x + wedgeC χ (frm u) J x)) 2 volume) atTop (𝓝 0)) ∧
      (∀ K, Tendsto (fun m => eLpNorm (fun x => thetaC (v m) K x -
          ((χ x : ℂ) * frm g K x - dPhiContract χ u K x)) 2 volume) atTop (𝓝 0)) := by
  have hχ1 : ContDiff ℝ 1 (fun x => (χ x : ℂ)) := hχ.1.of_le (by simp)
  have hχc : HasCompactSupport (fun x => (χ x : ℂ)) := hχ.2.1
  obtain ⟨hWD, hWT⟩ := cut_weak u f g hf hg χ hχ
  have hU : L2C (cutV χ u) := fun I => memLp_cutV hχ1 hχc u I
  obtain ⟨r, hr, hrD⟩ := IsCompact.exists_cthickening_subset_open hχc hD hχ.2.2
  -- bumps with radii `r / (m + 1)`
  have hlt : ∀ m : ℕ, r / (2 * ((m : ℝ) + 1)) < r / ((m : ℝ) + 1) := fun m => by
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) h1]
    nlinarith [mul_pos hr h1]
  obtain ⟨φs, hφs⟩ : ∃ φs : ℕ → ContDiffBump (0 : Cn n), ∀ m, (φs m).rOut = r / ((m : ℝ) + 1) :=
    ⟨fun m => ⟨r / (2 * ((m : ℝ) + 1)), r / ((m : ℝ) + 1), by positivity, hlt m⟩, fun _ => rfl⟩
  have hr0 : Tendsto (fun m => (φs m).rOut) atTop (𝓝 0) := by
    have e : (fun m => (φs m).rOut) = fun m : ℕ => r * (1 / ((m : ℝ) + 1)) := by
      funext m
      rw [hφs]
      ring
    rw [e]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
  have hrle : ∀ m, (φs m).rOut ≤ r := fun m => by
    rw [hφs]
    exact div_le_self hr.le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hScomp : IsCompact (Metric.cthickening r (tsupport fun x => (χ x : ℂ))) :=
    IsCompact.cthickening hχc
  refine ⟨Metric.cthickening r (tsupport fun x => (χ x : ℂ)),
    fun m I => mollify (φs m) (cutV χ u I), hScomp, hrD, ?_, ?_, ?_, ?_⟩
  · intro m I
    have hsm := (lem_18_23_8 (cutV χ u I) (hU I)).1 (φs m)
    have hsub : tsupport (mollify (φs m) (cutV χ u I)) ⊆
        Metric.cthickening r (tsupport fun x => (χ x : ℂ)) := by
      refine closure_minimal ?_ Metric.isClosed_cthickening
      intro x hx
      by_contra hxn
      apply hx
      refine hsm.2.2.2.2 (tsupport fun x => (χ x : ℂ))
        (Eventually.of_forall fun y hy => cutV_eq_zero hy u I) x (fun y hy => ?_)
      by_contra hlt'
      push_neg at hlt'
      exact hxn (Metric.mem_cthickening_of_dist_le x y r _ hy (hlt'.le.trans (hrle m)))
    exact ⟨⟨hsm.1, hScomp.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hrD⟩, hsub⟩
  · intro I
    exact tendsto_mollify (hU I) φs hr0
  · intro J
    have e : ∀ m x, classicalDbarCoeff (fun I => mollify (φs m) (cutV χ u I)) J x =
        mollify (φs m) (cutF χ u f J) x := fun m x =>
      mollify_form_dbar (φs m) (cutV χ u) (cutF χ u f) hU hWD J x
    simp only [e]
    exact tendsto_mollify (memLp_cutF hχ1 hχc u f J) φs hr0
  · intro K
    have e : ∀ m x, thetaC (fun I => mollify (φs m) (cutV χ u I)) K x =
        mollify (φs m) (cutG χ u g K) x := fun m x =>
      mollify_form_theta (φs m) (cutV χ u) (cutG χ u g) hU hWT K x
    simp only [e]
    exact tendsto_mollify (memLp_cutG hχ1 hχc u g K) φs hr0

end CConvexGromov.Paper
