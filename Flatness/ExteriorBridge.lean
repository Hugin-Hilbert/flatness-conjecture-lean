import Flatness.ExteriorShift
import Flatness.PshPair
import Flatness.TorusLower
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! Convert the plurisubharmonic representative and the weighted cutoff
solution to the precise exterior estimate. The two Euclidean input lemmas
are parameterized here so that the polar and shift arguments compile
independently of the weighted PDE library. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace Flatness.Local
variable {n : ℕ}

theorem extension_of_weighted_solution (hn : 0 < n)
    {P : (EuclideanSpace ℂ (Fin n) → EReal) → Prop}
    (represent : ∀ {ψ : Weight n} {x}, LogForm ψ → OnTorus x → IsolatedFailure x ψ →
      ∀ a : V n, 0 ≤ a → ∃ φ, P φ ∧
      (∀ᵐ z ∂(volume : Measure (Point n)),
        φ (WithLp.toLp 2 z) = ((2*(ψ z + pairing a (logModuli z)) : ℝ) : EReal)) ∧
      (∀ V ∈ 𝓝 x, (∫⁻ z in V, EReal.exp (-φ (WithLp.toLp 2 z))) = ⊤) ∧
      (∀ᶠ y in 𝓝 x, y ≠ x →
        ∃ V ∈ 𝓝 y, (∫⁻ z in V, EReal.exp (-φ (WithLp.toLp 2 z))) < ⊤))
    (solve : ∀ {x : Point n} {φ : EuclideanSpace ℂ (Fin n) → EReal} {ε R : ℝ},
      0 < ε → ε ≤ 1 → 1 ≤ n → P φ →
      (∀ V ∈ 𝓝 x, (∫⁻ z in V, EReal.exp (-φ (WithLp.toLp 2 z))) = ⊤) →
      (∀ᶠ y in 𝓝 x, y ≠ x →
        ∃ V ∈ 𝓝 y, (∫⁻ z in V, EReal.exp (-φ (WithLp.toLp 2 z))) < ⊤) →
      0 < R → ∃ H : Point n → ℂ, Differentiable ℂ H ∧ H x = 1 ∧
      (∫⁻ z in {z | R ≤ ‖z-x‖},
        ENNReal.ofReal (‖H z‖^2 * (1 + ∑ i, ‖z i‖^2)^(-ε)) *
          EReal.exp (-φ (WithLp.toLp 2 z))) < ⊤) :
    ExtensionEstimate n := by
  apply ExteriorEstimate.extension
  apply PositiveExterior.ordinary
  intro x ψ hx hψ hi a ha ε he he'
  obtain ⟨φ,hφ,hpair,hfail,hoff⟩ := represent hψ hx hi a ha
  have hnear : ∀ᶠ y in 𝓝 x, OnTorus y := by
    unfold OnTorus
    rw [eventually_all]
    exact fun i => (continuous_apply i).continuousAt.eventually (isOpen_ne.mem_nhds (hx i))
  obtain ⟨R,hR,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  obtain ⟨H,hH,hx',hfi⟩ := solve he he' hn hφ hfail hoff hR
  refine ⟨H,hH,hx',R,hR,fun z hz => hB (Metric.mem_closedBall.mpr
    (by rwa [dist_eq_norm])),lt_of_eq_of_lt (lintegral_congr_ae ?_) hfi⟩
  filter_upwards [ae_restrict_of_ae hpair] with z hz
  rw [hz,← EReal.coe_neg,EReal.exp_coe,neg_mul]

/-- Once the weighted exterior solver is available, all input weights
can be represented by the plurisubharmonic lifting theorem. -/
theorem extension_of_psh_solution (hn : 0 < n)
    (solve : ∀ {x : Point n} {φ : Catlin.Cn n → EReal} {ε R : ℝ},
      0 < ε → ε ≤ 1 → 1 ≤ n → Catlin.Standard.Psh.IsERealPshOn Set.univ φ →
      (∀ V ∈ 𝓝 x, (∫⁻ z in V, EReal.exp (-φ (WithLp.toLp 2 z))) = ⊤) →
      (∀ᶠ y in 𝓝 x, y ≠ x →
        ∃ V ∈ 𝓝 y, (∫⁻ z in V, EReal.exp (-φ (WithLp.toLp 2 z))) < ⊤) →
      0 < R → ∃ H : Point n → ℂ, Differentiable ℂ H ∧ H x = 1 ∧
      (∫⁻ z in {z | R ≤ ‖z-x‖},
        ENNReal.ofReal (‖H z‖^2 * (1 + ∑ i, ‖z i‖^2)^(-ε)) *
          EReal.exp (-φ (WithLp.toLp 2 z))) < ⊤) :
    ExtensionEstimate n :=
  extension_of_weighted_solution hn
    (P := fun φ => Catlin.Standard.Psh.IsERealPshOn Set.univ φ)
    (fun h hx hi a ha => h.psh_pair hx hi a ha) solve

end Flatness.Local
