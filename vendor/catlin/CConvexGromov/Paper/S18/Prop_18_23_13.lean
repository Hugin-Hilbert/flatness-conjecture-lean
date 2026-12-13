import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.SignedDistCollar
import CConvexGromov.Foundations.API.Domains

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- The case of empty boundary: `U` is open and closed, and `ρ = ∓1` is a defining function. -/
lemma exists_definingFunction_of_frontier_eq_empty {n : ℕ} (U : Set (Cn n))
    (hfr : frontier U = ∅) : ∃ ρ : Cn n → ℝ, IsDefiningFunction U ρ := by
  classical
  have hclopen : IsClopen U := isClopen_iff_frontier_eq_empty.2 hfr
  refine ⟨fun x => if x ∈ U then -1 else 1, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · have : (fun y : Cn n => if y ∈ U then (-1 : ℝ) else 1) =ᶠ[𝓝 x] fun _ => -1 := by
        filter_upwards [hclopen.isOpen.mem_nhds hx] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq this
    · have : (fun y : Cn n => if y ∈ U then (-1 : ℝ) else 1) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [hclopen.compl.isOpen.mem_nhds hx] with y hy
        simp [show y ∉ U from hy]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · intro x
    by_cases hx : x ∈ U <;> simp [hx]
  · intro x
    rw [hfr]
    by_cases hx : x ∈ U <;> simp [hx]
  · intro x hx
    rw [hfr] at hx
    exact hx.elim

/-- `[prop:R-global-defining]` A bounded open set with `C^∞` boundary has a global defining
function: `ρ ∈ C^∞(ℂⁿ)`, `U = {ρ < 0}`, `∂U = {ρ = 0}`, `dρ ≠ 0` on `∂U`. -/
theorem prop_18_23_13 {n : ℕ} (U : Set (Cn n)) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hs : HasSmoothBoundary U) : ∃ ρ : Cn n → ℝ, IsDefiningFunction U ρ := by
  classical
  by_cases hne : (frontier U).Nonempty
  swap
  · exact exists_definingFunction_of_frontier_eq_empty U (Set.not_nonempty_iff_eq_empty.1 hne)
  obtain ⟨r, hr, hsm, hgrad⟩ := signedDist_collar U hU hb hs
  set d : Cn n → ℝ := signedDist U with hd
  set a : ℝ := r / 2 with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  set g : Cn n → ℝ := fun x => Real.smoothTransition (2 - d x ^ 2 / a ^ 2) with hg
  set s : Cn n → ℝ := fun x => if x ∈ U then -1 else 1 with hsdef
  have hsq : ∀ x, d x ^ 2 = bdist U x ^ 2 := fun x => by
    rw [← abs_signedDist U x, sq_abs]
  have bdist_nonneg : ∀ (V : Set (Cn n)) (x : Cn n), 0 ≤ bdist V x := fun _ _ =>
    Metric.infDist_nonneg
  have hg0 : ∀ x, 0 ≤ g x := fun x => Real.smoothTransition.nonneg _
  have hg1 : ∀ x, g x ≤ 1 := fun x => Real.smoothTransition.le_one _
  -- `g = 1` on the tubular neighbourhood of radius `a`
  have hg_one : ∀ x, bdist U x ≤ a → g x = 1 := by
    intro x hx
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : d x ^ 2 / a ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), hsq]
      exact pow_le_pow_left₀ (bdist_nonneg U x) hx 2
    linarith
  -- `g = 0` far from the boundary
  have hg_zero : ∀ x, 3 / 4 * r < bdist U x → g x = 0 := by
    intro x hx
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h1 : 2 ≤ d x ^ 2 / a ^ 2 := by
      rw [le_div_iff₀ (by positivity), hsq, ha]
      nlinarith [bdist_nonneg U x]
    linarith
  have hfar : ∀ x, x ∉ tubularNbhd U r → {y : Cn n | 3 / 4 * r < bdist U y} ∈ 𝓝 x := by
    intro x hx
    have hx' : r ≤ bdist U x := by
      rw [_root_.CConvexGromov.mem_tubularNbhd_iff] at hx
      exact not_lt.1 fun h => hx ⟨hne, h⟩
    exact (isOpen_lt continuous_const (Metric.continuous_infDist_pt (frontier U))).mem_nhds
      (by
        show 3 / 4 * r < bdist U x
        linarith)
  have hd_at : ∀ x, x ∈ tubularNbhd U r → ContDiffAt ℝ ∞ d x := fun x hx =>
    (hsm x hx).contDiffAt ((isOpen_tubularNbhd U r).mem_nhds hx)
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tubularNbhd U r
    · exact Real.smoothTransition.contDiff.contDiffAt.comp x
        (contDiffAt_const.sub (((hd_at x hx).pow 2).div_const _))
    · have : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hfar x hx] with y hy using hg_zero y hy
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hdg_smooth : ContDiff ℝ ∞ (fun x => d x * g x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tubularNbhd U r
    · exact (hd_at x hx).mul hg_smooth.contDiffAt
    · have : (fun x => d x * g x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hfar x hx] with y hy
        rw [hg_zero y hy, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq this
  -- near the boundary the function is the signed distance
  have hnear : ∀ x ∈ frontier U,
      (fun y => d y * g y + (1 - g y) * s y) =ᶠ[𝓝 x] d := by
    intro x hx
    filter_upwards [tubularNbhd_mem_nhds ha0 hx] with y hy
    rw [_root_.CConvexGromov.mem_tubularNbhd_iff] at hy
    rw [hg_one y hy.2.le]
    ring
  have hdneg : ∀ x, x ∈ U → d x < 0 := fun x hx => (signedDist_neg_iff hU hne x).2 hx
  have hdnn : ∀ x, x ∉ U → 0 ≤ d x := fun x hx =>
    not_lt.1 fun h => hx ((signedDist_neg_iff hU hne x).1 h)
  have hval_in : ∀ x, x ∈ U → d x * g x + (1 - g x) * s x < 0 := by
    intro x hx
    have hsx : s x = -1 := by simp [hsdef, hx]
    rw [hsx]
    rcases (hg0 x).eq_or_lt with h0 | hpos
    · rw [← h0]; norm_num
    · nlinarith [hdneg x hx, hg1 x]
  have hval_out : ∀ x, x ∉ U → d x * g x + (1 - g x) * s x = d x * g x + (1 - g x) ∧
      0 ≤ d x * g x ∧ 0 ≤ 1 - g x := by
    intro x hx
    have hsx : s x = 1 := by simp [hsdef, hx]
    rw [hsx, mul_one]
    exact ⟨rfl, mul_nonneg (hdnn x hx) (hg0 x), by linarith [hg1 x]⟩
  refine ⟨fun x => d x * g x + (1 - g x) * s x, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ U
    · have : (fun y => d y * g y + (1 - g y) * s y) =ᶠ[𝓝 x]
          fun y => d y * g y + (1 - g y) * (-1) := by
        filter_upwards [hU.mem_nhds hxU] with y hy
        simp [hsdef, hy]
      exact ((hdg_smooth.add ((contDiff_const.sub hg_smooth).mul
        contDiff_const)).contDiffAt).congr_of_eventuallyEq this
    · by_cases hxcl : x ∈ closure U
      · have hxfr : x ∈ frontier U := by
          rw [frontier, hU.interior_eq]
          exact ⟨hxcl, hxU⟩
        exact (hd_at x (frontier_subset_tubularNbhd hr hxfr)).congr_of_eventuallyEq (hnear x hxfr)
      · have : (fun y => d y * g y + (1 - g y) * s y) =ᶠ[𝓝 x]
            fun y => d y * g y + (1 - g y) * 1 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hy
          have hyU : y ∉ U := fun h => hy (subset_closure h)
          simp [hsdef, hyU]
        exact ((hdg_smooth.add ((contDiff_const.sub hg_smooth).mul
          contDiff_const)).contDiffAt).congr_of_eventuallyEq this
  · intro x
    refine ⟨hval_in x, fun hlt => ?_⟩
    by_contra hx
    obtain ⟨h1, h2, h3⟩ := hval_out x hx
    have hlt' : d x * g x + (1 - g x) * s x < 0 := hlt
    linarith
  · intro x
    constructor
    · intro hx
      have hd0 : d x = 0 := signedDist_eq_zero_of_mem_frontier hx
      have hg1' : g x = 1 := hg_one x (by
        have : bdist U x = 0 := by rw [← abs_signedDist U x]; simp [← hd, hd0]
        rw [this]; exact ha0.le)
      simp only [hd0, hg1']
      ring
    · intro h0
      have hxU : x ∉ U := fun hx => by
        have := hval_in x hx
        have h0' : d x * g x + (1 - g x) * s x = 0 := h0
        linarith
      obtain ⟨h1, h2, h3⟩ := hval_out x hxU
      have h0' : d x * g x + (1 - g x) * s x = 0 := h0
      have hgx : g x = 1 := by linarith
      have hdx : d x = 0 := by
        have : d x * g x = 0 := by linarith
        rw [hgx, mul_one] at this
        exact this
      exact (signedDist_eq_zero_iff hne x).1 hdx
  · intro x hx
    have hfd : fderiv ℝ (fun y => d y * g y + (1 - g y) * s y) x = fderiv ℝ d x :=
      (hnear x hx).fderiv_eq
    rw [hfd]
    intro h0
    have := hgrad x (frontier_subset_tubularNbhd hr hx)
    rw [h0, norm_zero] at this
    exact zero_ne_one this

end CConvexGromov.Paper
