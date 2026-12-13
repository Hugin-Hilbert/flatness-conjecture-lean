import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.PartLHessian

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- `[lem:R-hessian-11]` The `(1,1)` part of the real Hessian:
`∑_{j,k} g_{j k̄} t_j conj t_k = ¼ (D²g[t,t] + D²g[it,it])`, and `□g = ¼ Δg`. -/
theorem lem_18_23_19 {n : ℕ} (g : Cn n → ℂ) (x : Cn n) (hg : ContDiffAt ℝ 2 g x) :
    (∀ t : Cn n,
      (∑ j : Fin n, ∑ k : Fin n, dPartial j (dbarPartial k g) x * t.ofLp j * star (t.ofLp k)) =
        (1 / 4 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ g y t) x t +
          fderiv ℝ (fun y => fderiv ℝ g y (Complex.I • t)) x (Complex.I • t))) ∧
    (∑ j : Fin n, dPartial j (dbarPartial j g) x) =
      (1 / 4 : ℂ) * ∑ j : Fin n,
        (fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single j (1 : ℂ))) x
            (EuclideanSpace.single j (1 : ℂ)) +
          fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single j Complex.I)) x
            (EuclideanSpace.single j Complex.I)) := by
  obtain ⟨hsymm, hdir, hD⟩ := hessian_facts g x hg
  refine ⟨fun t => ?_, ?_⟩
  · rw [hdir, hdir]
    exact hessian11 g x hg t
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdir, hdir, hD j j,
      hsymm (EuclideanSpace.single j Complex.I) (EuclideanSpace.single j 1)]
    ring

end CConvexGromov.Paper
