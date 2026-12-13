import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Paper.S18.Thm_18_23

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov MeasureTheory

/-- [cite:mkh] Morrey–Kohn–Hörmander weighted inequality (Result 7.1 / `res:morrey-kohn-hormander`,
Hörmander 1965, Kohn 1963, Morrey 1958): on a bounded pseudoconvex open set `U` with `C^∞`
boundary, for any `C²` real weight `φ` and `u ∈ 𝒱_{q+1}(U)`,
`∫_U ℒ^φ_{q+1}(u) e^{-φ} ≤ ‖∂̄u‖²_φ + ‖∂̄*u + (∂φ) ⌟ u‖²_φ`. -/
theorem morreyKohnHormander {n q : ℕ} (U : Set (Cn n)) (hb : Bornology.IsBounded U)
    (hpc : IsPseudoconvex U) (hs : HasSmoothBoundary U) (φ : Cn n → ℝ)
    (hφ : ContDiff ℝ 2 φ) (u : L2Form n (q + 1)) (du : L2Form n (q + 1 + 1))
    (dsu : L2Form n q) (hu : InV U u) (hdu : IsDbar U u du) (hdsu : IsDbarStar U u dsu) :
    (∫ x in U, leviFormForm φ u x * Real.exp (-φ x)) ≤
      (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
        ‖((du.ofLp J : L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x)) +
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ u K x‖ ^ 2) * Real.exp (-φ x)) :=
  CConvexGromov.Paper.thm_18_23 U hb hpc hs φ hφ u du dsu hu hdu hdsu

end CConvexGromov.Cited
