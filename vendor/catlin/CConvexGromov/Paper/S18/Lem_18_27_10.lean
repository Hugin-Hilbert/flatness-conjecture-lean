import CConvexGromov.Standard.KohnNirenberg.K1Defs
import CConvexGromov.Foundations.Domains
import CConvexGromov.Standard.KohnNirenberg.K10Graph

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Smooth graph chart at a boundary point, node 18.27.10
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg
open scoped ContDiff

/-- `[lem:K-graph]` If `D` has smooth boundary and `p ∈ ∂D`, there is a smooth graph chart of `D`
at `p`: a real unit vector `e`, a radius `r > 0` and a smooth function `h`, invariant along `e`
and vanishing for large `|x'|` (compact support modulo `ℝ e`), with `h(p) = 0` and
`x ∈ D ↔ ⟨x - p, e⟩ < h(x)` for `x ∈ B(p, r)` (`e` is the outward direction). -/
theorem lem_18_27_10 {n : ℕ} {D : Set (Cn n)} (hD : HasSmoothBoundary D) {p : Cn n}
    (hp : p ∈ frontier D) : Nonempty (GraphChart D p) := by
  obtain ⟨ρ, hρ⟩ := hD p hp
  have hρp : ρ p = 0 := hρ.apply_eq_zero hp
  have hdiff : DifferentiableAt ℝ ρ p := hρ.differentiableAt
  obtain ⟨V, hV, hpV, hcd, hiff, -⟩ := hρ.exists_open_nhds
  obtain ⟨_, _, _, _, hdf_ne⟩ := hρ
  -- `ν = ∇ρ(p) / |∇ρ(p)|` and the normalised defining function `ρ / |∇ρ(p)|`.
  let g₀ : Cn n := realGrad ρ p
  have hg₀_ne : g₀ ≠ 0 := (realLinearToVec_eq_zero_iff (fderiv ℝ ρ p)).not.mpr hdf_ne
  let b : ℝ := ‖g₀‖
  have hb_pos : 0 < b := norm_pos_iff.mpr hg₀_ne
  have hbinv_pos : 0 < b⁻¹ := inv_pos.mpr hb_pos
  let ν : Cn n := b⁻¹ • g₀
  have hν : ‖ν‖ = 1 := by
    simp only [ν, norm_smul, Real.norm_eq_abs, abs_of_pos hbinv_pos]
    exact inv_mul_cancel₀ hb_pos.ne'
  let ρ' : Cn n → ℝ := fun x => b⁻¹ * ρ x
  have hcd' : ContDiffOn ℝ ∞ ρ' V := contDiffOn_const.mul hcd
  have hiff' : ∀ x ∈ V, x ∈ D ↔ ρ' x < 0 := by
    intro x hx
    rw [hiff x hx]
    constructor
    · intro h
      exact mul_neg_of_pos_of_neg hbinv_pos h
    · intro h
      by_contra h'
      have := mul_nonneg hbinv_pos.le (not_lt.mp h')
      exact absurd h (not_lt.mpr this)
  have hρ'p : ρ' p = 0 := by simp [ρ', hρp]
  have hL' : ∀ w, fderiv ℝ ρ' p w = inner ℝ w ν := by
    intro w
    have hfd : fderiv ℝ ρ' p = b⁻¹ • fderiv ℝ ρ p := fderiv_const_mul hdiff b⁻¹
    rw [hfd, smul_apply, smul_eq_mul, ← re_inner_realGrad,
      real_inner_smul_right, real_inner_comm]
    rfl
  obtain ⟨h, r, hr, hh, hhp, hinv, hsupp, hmem⟩ :=
    k10_exists_graph hV hpV hcd' hiff' hρ'p hν hL'
  exact ⟨{ e := ν, h := h, norm_e := hν, smooth := hh, invariant := hinv,
            tanSupport := hsupp, r := r, r_pos := hr, h_p := hhp, mem_iff := hmem }⟩

end CConvexGromov.Paper
