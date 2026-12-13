import Flatness.WeightedChange
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! A point outside the coordinate sup-norm ball is also outside the
Euclidean ball of the same radius. Transfer the weighted solution by
restriction and the finite Haar measure change. -/
noncomputable section
open MeasureTheory CConvexGromov Filter
open scoped Topology
namespace Flatness.Weighted
open Flatness.Local

theorem exterior_of_euclidean {n : ℕ} {ε R : ℝ} (_hR : 0 < R)
    {x : Point n} {φ : Cn n → EReal}
    (hmain : ∀ x : Cn n,
      (∀ V ∈ 𝓝 x, (∫⁻ z in V, EReal.exp (-φ z)) = ⊤) →
      (∀ᶠ y in 𝓝 x, y ≠ x → ∃ V ∈ 𝓝 y, (∫⁻ z in V, EReal.exp (-φ z)) < ⊤) →
      ∃ H : Cn n → ℂ, Differentiable ℂ H ∧ H x = 1 ∧
        (∫⁻ z in {z | R ≤ ‖z-x‖},
          ENNReal.ofReal (‖H z‖^2 * (1+‖z‖^2)^(-ε:ℝ)) * EReal.exp (-φ z)) < ⊤)
    (hfail : ∀ V ∈ 𝓝 x, (∫⁻ z in V, EReal.exp (-φ (WithLp.toLp 2 z))) = ⊤)
    (hoff : ∀ᶠ y in 𝓝 x, y ≠ x →
      ∃ V ∈ 𝓝 y, (∫⁻ z in V, EReal.exp (-φ (WithLp.toLp 2 z))) < ⊤) :
    ∃ H : Point n → ℂ, Differentiable ℂ H ∧ H x = 1 ∧
      (∫⁻ z in {z | R ≤ ‖z-x‖},
        ENNReal.ofReal (‖H z‖^2 * (1 + ∑ i, ‖z i‖^2)^(-ε)) *
          EReal.exp (-φ (WithLp.toLp 2 z))) < ⊤ := by
  let e : Point n ≃L[ℂ] Cn n :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
  let f (z : Cn n) := EReal.exp (-φ z)
  have hf : ∀ V ∈ 𝓝 (e x), (∫⁻ z in V, f z) = ⊤ := by
    intro V hV
    by_contra h
    obtain ⟨W,hW,hw⟩ := (toLp_locally f x).mp ⟨V,hV,lt_top_iff_ne_top.mpr h⟩
    exact hw.ne (hfail W hW)
  have ho : ∀ᶠ y in 𝓝 (e x), y ≠ e x → ∃ V ∈ 𝓝 y, (∫⁻ z in V, f z) < ⊤ := by
    have hu : Filter.map e (𝓝 x) = 𝓝 (e x) := e.toHomeomorph.map_nhds_eq x
    rw [← hu, eventually_map]
    filter_upwards [hoff] with y hy
    intro hyx
    exact (toLp_locally f y).mpr (hy fun heq => hyx (congrArg e heq))
  obtain ⟨H,hH,hx,hfi⟩ := hmain (e x) hf ho
  refine ⟨H ∘ e,hH.comp e.toContinuousLinearMap.differentiable,hx,?_⟩
  let F (z : Cn n) := ENNReal.ofReal (‖H z‖^2 * (1+‖z‖^2)^(-ε:ℝ)) * f z
  have hfin := (toLp_finite F {z | R ≤ ‖z-e x‖}).mp hfi
  have hsub : {z | R ≤ ‖z-x‖} ⊆ e ⁻¹' {z | R ≤ ‖z-e x‖} := by
    intro z hz
    change R ≤ ‖e z - e x‖
    rw [← map_sub]
    exact (show R ≤ ‖z-x‖ from hz).trans (norm_le_toLp _)
  refine lt_of_le_of_lt ?_ hfin
  refine le_of_eq_of_le ?_ (lintegral_mono_set (f := fun z => F (e z)) hsub)
  refine lintegral_congr fun z => ?_
  unfold F f
  simp only [Function.comp_apply, e, PiLp.coe_symm_continuousLinearEquiv, toLp_norm_sq]

end Flatness.Weighted
