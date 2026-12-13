import Flatness.WeightedWeyl
import Flatness.WeightedData
import Flatness.WeightedLocal

/-! Scalar correction, holomorphic representatives and normalization.
The fixed loss for division and the variable loss for extension use the
same distributional argument. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set Metric CConvexGromov
open scoped Topology ContDiff ENNReal
namespace Flatness.Weighted
variable {n : ℕ} {Ω : Set (Cn n)} {χ ψ θ : Cn n → ℂ}
    {ε : ℝ} {φ ρ : Cn n → EReal} {x : Cn n}

def ScalarSolver (Ω : Set (Cn n)) (φ ρ : Cn n → EReal) (ε : ℝ) :=
  ∀ χ : Cn n → ℂ, ContDiff ℝ 1 χ →
    (∫⁻ z in Ω, ENNReal.ofReal (∑ j : Fin n, ‖dbarPartial j χ z‖ ^ 2) *
      EReal.exp (-ρ z)) < ⊤ →
    ∃ θ : Cn n → ℂ, AEStronglyMeasurable θ (volume.restrict Ω) ∧
      (∀ K : Set (Cn n), IsCompact K → K ⊆ Ω → IntegrableOn (fun z => ‖θ z‖ ^ 2) K volume) ∧
      (∀ (j : Fin n) (ψ : Cn n → ℂ), IsTestFn Ω ψ →
        (∫ z in Ω, dbarPartial j χ z * ψ z) = -∫ z in Ω, θ z * dbarPartial j ψ z) ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖θ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
        EReal.exp (-φ z)) < ⊤

lemma weak_remainder (hΩ : IsOpen Ω) (hχ : ContDiff ℝ 1 χ)
    (hm : AEStronglyMeasurable θ (volume.restrict Ω))
    (hl : ∀ K : Set (Cn n), IsCompact K → K ⊆ Ω → IntegrableOn (fun z => ‖θ z‖ ^ 2) K volume)
    (he : ∀ (j : Fin n) (ψ : Cn n → ℂ), IsTestFn Ω ψ →
      (∫ z in Ω, dbarPartial j χ z * ψ z) = -∫ z in Ω, θ z * dbarPartial j ψ z) :
    WeakTest Ω (χ-θ) := by
  intro j ψ ht
  have ht' := ht.dbarPartial j
  have heq := he j ψ ht
  rw [pairing_derivative hΩ hχ ht,restrict_pairing θ ht',neg_inj] at heq
  have hχi : Integrable (fun y => χ y * dbarPartial j ψ y) volume :=
    (hχ.continuous.mul ht'.1.continuous).integrable_of_hasCompactSupport
      ht'.hasCompactSupport.mul_left
  have hθi : Integrable (fun y => θ y * dbarPartial j ψ y) volume := by
    let K := tsupport (dbarPartial j ψ)
    have hk : IsCompact K := ht'.hasCompactSupport
    have hsub : K ⊆ Ω := ht'.tsupport_subset
    haveI : IsFiniteMeasure (volume.restrict K) := by
      exact ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
    have hmem : MemLp θ 2 (volume.restrict K) :=
      (memLp_two_iff_integrable_sq_norm
        (hm.mono_measure (Measure.restrict_mono hsub le_rfl))).mpr (hl K hk hsub)
    apply (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
    · have hint : IntegrableOn θ K volume := hmem.integrable one_le_two
      exact hint.mul_continuousOn ht'.1.continuous.continuousOn hk
    · intro z hz
      exact subset_tsupport _ (right_ne_zero_of_mul hz)
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub hχi hθi,heq,sub_self]

theorem holomorphic_correction (sol : ScalarSolver Ω φ ρ ε) (hΩ : IsOpen Ω)
    (hχ : ContDiff ℝ 1 χ)
    (hf : (∫⁻ z in Ω, ENNReal.ofReal (∑ j : Fin n, ‖dbarPartial j χ z‖ ^ 2) *
      EReal.exp (-ρ z)) < ⊤) :
    ∃ H : Cn n → ℂ, DifferentiableOn ℂ H Ω ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖H z - χ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
        EReal.exp (-φ z)) < ⊤ := by
  obtain ⟨θ,hm,hl,he,hθ⟩ := sol χ hχ hf
  have hh : AEStronglyMeasurable (χ-θ) (volume.restrict Ω) :=
    hχ.continuous.aestronglyMeasurable.sub hm
  have hloc : ∀ K : Set (Cn n), IsCompact K → K ⊆ Ω →
      IntegrableOn (fun z => ‖(χ-θ) z‖ ^ 2) K volume := by
    intro K hk hsub
    have hχm : MemLp χ 2 (volume.restrict K) :=
      (memLp_two_iff_integrable_sq_norm hχ.continuous.aestronglyMeasurable).mpr
        ((hχ.continuous.norm.pow 2).continuousOn.integrableOn_compact hk)
    have hθm : MemLp θ 2 (volume.restrict K) :=
      (memLp_two_iff_integrable_sq_norm
        (hm.mono_measure (Measure.restrict_mono hsub le_rfl))).mpr (hl K hk hsub)
    exact (memLp_two_iff_integrable_sq_norm
      (hh.mono_measure (Measure.restrict_mono hsub le_rfl))).mp (hχm.sub hθm)
  obtain ⟨H,hd,hae⟩ := weyl hΩ hh hloc (weak_remainder hΩ hχ hm hl he)
  refine ⟨H,hd,lt_of_eq_of_lt (lintegral_congr_ae ?_) hθ⟩
  filter_upwards [hae] with z hz
  simp only [hz,Pi.sub_apply,sub_right_comm (χ z) (θ z) (χ z),sub_self,zero_sub,norm_neg]

theorem normalize_cutoff (sol : ScalarSolver Ω φ ρ ε) (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hfail : ∀ V ∈ 𝓝 x, (∫⁻ z in V, EReal.exp (-φ z)) = ⊤)
    (hχ : ContDiff ℝ 1 χ) (hχx : χ x = 1)
    (hf : (∫⁻ z in Ω, ENNReal.ofReal (∑ j : Fin n, ‖dbarPartial j χ z‖ ^ 2) *
      EReal.exp (-ρ z)) < ⊤) :
    ∃ H : Cn n → ℂ, DifferentiableOn ℂ H Ω ∧ H x = 1 ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖H z - χ z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
        EReal.exp (-φ z)) < ⊤ := by
  obtain ⟨H,hd,hi⟩ := holomorphic_correction sol hΩ hχ hf
  have hc := (hd.continuousOn.continuousAt (hΩ.mem_nhds hx)).sub hχ.continuous.continuousAt
  have he : H x - χ x = 0 := forced_value (v := H-χ) hΩ hx hfail hc hi
  exact ⟨H,hd,(sub_eq_zero.mp he).trans hχx,hi⟩

theorem exterior_euclidean (sol : ScalarSolver univ φ (adjusted ε φ) ε)
    {R : ℝ} (hR : 0 < R) (x : Cn n)
    (hfail : ∀ V ∈ 𝓝 x, (∫⁻ z in V, EReal.exp (-φ z)) = ⊤)
    (hoff : ∀ᶠ y in 𝓝 x, y ≠ x → ∃ V ∈ 𝓝 y, (∫⁻ z in V, EReal.exp (-φ z)) < ⊤) :
    ∃ H : Cn n → ℂ, Differentiable ℂ H ∧ H x = 1 ∧
      (∫⁻ z in {z | R ≤ ‖z-x‖}, ENNReal.ofReal (‖H z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-ε : ℝ)) *
        EReal.exp (-φ z)) < ⊤ := by
  obtain ⟨χ,hχ,hχx,hχ0,hf⟩ := exists_cutoff hoff hR ε
  obtain ⟨H,hd,hH,hi⟩ := normalize_cutoff sol isOpen_univ (mem_univ x) hfail hχ hχx
    (by rwa [setLIntegral_univ])
  refine ⟨H,differentiableOn_univ.mp hd,hH,?_⟩
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_)
    ((lintegral_mono_set (subset_univ {z | R ≤ ‖z-x‖})).trans_lt hi)
  filter_upwards [ae_restrict_mem
    (show MeasurableSet {z | R ≤ ‖z-x‖} from
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet)]
    with z hz
  simp only [hχ0 z hz,sub_zero]

end Flatness.Weighted
