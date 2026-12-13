import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Paper.S18.Prop_18_23_13
import CConvexGromov.Paper.S18.Lem_18_23_14
import CConvexGromov.Paper.S18.Lem_18_23_15
import CConvexGromov.Paper.S18.Prop_18_23_22
import CConvexGromov.Paper.S18.Lem_18_23_31
import CConvexGromov.Paper.S18.Prop_18_23_36
import CConvexGromov.Paper.S18.Prop_18_23_37
import CConvexGromov.Standard.Mkh.PartGTarget

/-!
# Proof of `CConvexGromov.Cited.morreyKohnHormander`

Self-contained proof of `CConvexGromov.Cited.morreyKohnHormander`.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory

/-- [cite:mkh] Morrey–Kohn–Hörmander weighted inequality (Result 7.1 / `res:morrey-kohn-hormander`,
Hörmander 1965, Kohn 1963, Morrey 1958): on a bounded pseudoconvex open set `U` with `C^∞`
boundary, for any `C²` real weight `φ` and `u ∈ 𝒱_{q+1}(U)`,
`∫_U ℒ^φ_{q+1}(u) e^{-φ} ≤ ‖∂̄u‖²_φ + ‖∂̄*u + (∂φ) ⌟ u‖²_φ`. -/
theorem thm_18_23 {n q : ℕ} (U : Set (Cn n)) (hb : Bornology.IsBounded U)
    (hpc : IsPseudoconvex U) (hs : HasSmoothBoundary U) (φ : Cn n → ℝ)
    (hφ : ContDiff ℝ 2 φ) (u : L2Form n (q + 1)) (du : L2Form n (q + 1 + 1))
    (dsu : L2Form n q) (hu : InV U u) (hdu : IsDbar U u du) (hdsu : IsDbarStar U u dsu) :
    (∫ x in U, leviFormForm φ u x * Real.exp (-φ x)) ≤
      (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
        ‖((du.ofLp J : L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x)) +
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ u K x‖ ^ 2) * Real.exp (-φ x)) := by
  -- the case `n ≤ q`: no multi-index of length `q + 1`
  by_cases hq : n ≤ q
  · exact Standard.Mkh.mkh_of_le hq U φ u du dsu
  have hU : IsOpen U := hpc.1
  -- node 13: a global defining function
  obtain ⟨ρ, hρ⟩ := prop_18_23_13 U hU hb hs
  have hsupp : SupportedIn U u := hu.1
  -- node 31 (ii): `∂̄*u = dsu` gives `ϑu = dsu` weakly on `U`
  have hwt : Standard.Mkh.IsWeakTheta U u dsu :=
    (lem_18_23_31 (n := n) (q := q)).2.1 U u dsu hdsu
  -- node 22: the Levi form of `ρ` in a collar
  obtain ⟨L₀, C₁, hL₀, hC₁, -, hlevi⟩ := prop_18_23_22 U hb hpc hs ρ hρ
  -- node 36: decay of the normal component
  have hdecay := prop_18_23_36 U hU hb hs ρ hρ u du dsu hsupp hdu hdsu
  -- node 14: integrals over shrinking collars
  obtain ⟨-, -, -, hcollar, -⟩ := lem_18_23_14 U hU hb ρ hρ
  -- node 15: the twist profile
  obtain ⟨-, ⟨hα_smooth, hα01, -, -, -, Cσ, hCσ, hCσb⟩, -⟩ := lem_18_23_15 ρ hρ.smooth
  refine Standard.Mkh.mkh_assembly U hU hb ρ hρ φ hφ u du dsu L₀ C₁ hL₀ hC₁ (hlevi q u) hdecay
    hcollar ?_
  -- node 37: the twisted inequality for the twist `alpha1 (ρ/L)`
  intro L hL
  have hLi : 0 < L⁻¹ := inv_pos.2 hL
  have hd1 : ∀ s : ℝ, deriv (fun s => Standard.Mkh.alpha1 (L⁻¹ * s)) s =
      L⁻¹ * deriv Standard.Mkh.alpha1 (L⁻¹ * s) := by
    intro s
    have h := deriv_comp_mul_left L⁻¹ Standard.Mkh.alpha1 s
    simpa using h
  refine prop_18_23_37 U hU hb ρ hρ φ hφ u du dsu hsupp hdu hwt
    (fun s => Standard.Mkh.alpha1 (L⁻¹ * s)) ?_ ?_ (Cσ * L⁻¹ ^ 2) ?_ ?_
  · exact hα_smooth.comp (contDiff_const.mul contDiff_id)
  · intro s
    exact (hα01 _).1
  · intro s _
    calc |Standard.Mkh.alpha1 (L⁻¹ * s)| ≤ Cσ * (L⁻¹ * s) ^ 2 := (hCσb (L⁻¹ * s)).1
      _ = Cσ * L⁻¹ ^ 2 * s ^ 2 := by ring
  · intro s _
    rw [hd1 s, abs_mul, abs_of_pos hLi]
    calc L⁻¹ * |deriv Standard.Mkh.alpha1 (L⁻¹ * s)| ≤ L⁻¹ * (Cσ * |L⁻¹ * s|) :=
          mul_le_mul_of_nonneg_left (hCσb (L⁻¹ * s)).2.1 hLi.le
      _ = Cσ * L⁻¹ ^ 2 * |s| := by
          rw [abs_mul, abs_of_pos hLi]
          ring

end CConvexGromov.Paper
