import CConvexGromov.Standard.Mkh.PartFTang

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[lem:R-normal-deriv-mollified]` Assume `(α)`: `∫ N D_e θ = ∫ G₀ θ + ∑ ∫ G_i D_{w_i} θ` for
test functions, with `N, G₀, G_i ∈ L²` and `w_i ⟂ e`. Then `J N ∈ H¹(E)` and
`D_e (J N) = -J G₀ + ∑ D_{w_i} (J G_i)`, where `D_{w_i} (J G_i)` is the function of
`lem_18_23_25`. -/
theorem lem_18_23_27 (e : E) (he : ‖e‖ = 1)
    (N : E → ℂ) (hN : MemLp N 2 volume)
    (m : ℕ) (G₀ : E → ℂ) (G : Fin m → E → ℂ) (w : Fin m → E)
    (hG₀ : MemLp G₀ 2 volume) (hG : ∀ i, MemLp (G i) 2 volume)
    (hw : ∀ i, inner ℝ (w i) e = 0)
    (hα : ∀ θ : E → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ∫ y, N y * fderiv ℝ θ y e =
        (∫ y, G₀ y * θ y) + ∑ i, ∫ y, G i y * fderiv ℝ θ y (w i))
    (φ : ContDiffBump (0 : E)) :
    HasWeakDeriv e (tmoll e φ N)
      (fun y => -tmoll e φ G₀ y +
        ∑ i, tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ (w i)) (G i) y) ∧
    ∀ u : E, ∃ g : E → ℂ, HasWeakDeriv u (tmoll e φ N) g := by
  have hJ : ∀ i, HasWeakDeriv (w i) (tmoll e φ (G i))
      (tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ (w i)) (G i)) := fun i =>
    hasWeakDeriv_tmoll_tangential φ he (hw i) (hG i)
  have hmain : HasWeakDeriv e (tmoll e φ N)
      (fun y => -tmoll e φ G₀ y +
        ∑ i, tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ (w i)) (G i) y) := by
    refine ⟨tmoll_memLp e φ hN, ?_, fun θ hθ hθc => ?_⟩
    · exact (MemLp.neg (tmoll_memLp e φ hG₀)).add
        (memLp_finsetSum _ fun i _ => (hJ i).2.1)
    · have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by simp)
      have hJθ := contDiff_tmoll e φ hθ hθc
      have hJθc := hasCompactSupport_tmoll e φ hθc
      have hθL : MemLp θ 2 volume := hθ.continuous.memLp_of_hasCompactSupport hθc
      have hdθ : ∀ u : E, MemLp (fun y => fderiv ℝ θ y u) 2 volume := fun u =>
        ((hθ1.continuous_fderiv one_ne_zero).clm_apply
          continuous_const).memLp_of_hasCompactSupport (hθc.fderiv_apply ℝ u)
      have h1 : Integrable (fun y => tmoll e φ G₀ y * θ y) volume :=
        MemLp.integrable_mul (tmoll_memLp e φ hG₀) hθL
      have h2 : ∀ i, Integrable (fun y =>
          tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ (w i)) (G i) y * θ y) volume :=
        fun i => MemLp.integrable_mul (hJ i).2.1 hθL
      have hsum : ∫ y, (-tmoll e φ G₀ y +
            ∑ i, tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ (w i)) (G i) y) * θ y =
          -(∫ y, tmoll e φ G₀ y * θ y) + ∑ i, ∫ y,
            tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ (w i)) (G i) y * θ y := by
        have hfun : (fun y => (-tmoll e φ G₀ y +
              ∑ i, tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ (w i)) (G i) y) * θ y) =
            fun y => -(tmoll e φ G₀ y * θ y) + ∑ i,
              tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ (w i)) (G i) y * θ y := by
          funext y
          rw [add_mul, neg_mul, Finset.sum_mul]
        have h1n : Integrable (fun y => -(tmoll e φ G₀ y * θ y)) volume := h1.neg
        have hs : Integrable (fun y => ∑ i,
            tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ (w i)) (G i) y * θ y) volume :=
          integrable_finsetSum _ fun i _ => h2 i
        rw [hfun, integral_add h1n hs, integral_neg, integral_finsetSum _ fun i _ => h2 i]
      calc ∫ y, tmoll e φ N y * fderiv ℝ θ y e
          = ∫ y, N y * tmoll e φ (fun z => fderiv ℝ θ z e) y :=
            integral_tmoll_mul e φ hN (hdθ e)
        _ = ∫ y, N y * fderiv ℝ (tmoll e φ θ) y e := by
            simp only [fderiv_tmoll_apply e φ hθ1 hθc]
        _ = (∫ y, G₀ y * tmoll e φ θ y) +
              ∑ i, ∫ y, G i y * fderiv ℝ (tmoll e φ θ) y (w i) := hα _ hJθ hJθc
        _ = (∫ y, tmoll e φ G₀ y * θ y) +
              ∑ i, ∫ y, tmoll e φ (G i) y * fderiv ℝ θ y (w i) := by
            rw [integral_tmoll_mul e φ hG₀ hθL]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_tmoll_mul e φ (hG i) (hdθ (w i))]
            simp only [fderiv_tmoll_apply e φ hθ1 hθc]
        _ = (∫ y, tmoll e φ G₀ y * θ y) + ∑ i, -∫ y,
              tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ (w i)) (G i) y * θ y := by
            congr 1
            exact Finset.sum_congr rfl fun i _ => (hJ i).2.2 θ hθ hθc
        _ = -∫ y, (-tmoll e φ G₀ y +
              ∑ i, tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ (w i)) (G i) y) * θ y := by
            rw [hsum, Finset.sum_neg_distrib]
            ring
  refine ⟨hmain, fun u => ?_⟩
  have h1 := hasWeakDeriv_tmoll_tangential φ he (inner_tproj he u) hN
  have h3 := h1.add_dir (hmain.smul_dir (inner ℝ e u))
  rw [tproj_add_smul] at h3
  exact ⟨_, h3⟩

end CConvexGromov.Paper
