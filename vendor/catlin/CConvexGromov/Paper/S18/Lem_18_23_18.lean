import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Paper.S18.Lem_18_23_16
import CConvexGromov.Paper.S18.Lem_18_23_17

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- `[lem:R-max-quadratic]` Maximum principle on quadratic discs for continuous plurisubharmonic
functions: if the quadratic disc `ζ ↦ P + ζT + ζ²M`, `|ζ| ≤ 1`, lies in the open set `D`, then
`ψ(P) ≤ ψ(P + ζT + ζ²M)` for some `|ζ| = 1`. -/
theorem lem_18_23_18 {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D) (ψ : Cn n → ℝ)
    (hψ : IsContinuousPSH D ψ) (P T M : Cn n)
    (hd : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → P + ζ • T + ζ ^ 2 • M ∈ D) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ψ P ≤ ψ (P + ζ • T + ζ ^ 2 • M) := by
  have hdcont : Continuous (fun ζ : ℂ => P + ζ • T + ζ ^ 2 • M) := by fun_prop
  obtain ⟨K, hKdef⟩ : ∃ K : Set (Cn n),
      K = (fun ζ : ℂ => P + ζ • T + ζ ^ 2 • M) '' Metric.closedBall 0 1 := ⟨_, rfl⟩
  have hKc : IsCompact K := by rw [hKdef]; exact (isCompact_closedBall 0 1).image hdcont
  have hKD : K ⊆ D := by
    rw [hKdef]; rintro _ ⟨ζ, hζ, rfl⟩; exact hd ζ (by simpa using hζ)
  have hmemK : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → P + ζ • T + ζ ^ 2 • M ∈ K := fun ζ hζ => by
    rw [hKdef]; exact ⟨ζ, by simpa using hζ, rfl⟩
  obtain ⟨ε₀, hε₀, hsub⟩ := hKc.exists_cthickening_subset_open hD hKD
  -- the maximum of `ψ ∘ d` on the unit circle
  have hψd : ContinuousOn (fun ζ : ℂ => ψ (P + ζ • T + ζ ^ 2 • M)) (Metric.closedBall 0 1) :=
    hψ.1.comp hdcont.continuousOn (fun ζ hζ => hd ζ (by simpa using hζ))
  obtain ⟨ζs, hζs, hmaxs⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨1, by simp⟩
    (hψd.mono Metric.sphere_subset_closedBall)
  refine ⟨ζs, by simpa using hζs, ?_⟩
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  -- uniform continuity on a compact neighbourhood
  have hK'c : IsCompact (Metric.cthickening ε₀ K) := hKc.cthickening
  have hunif := hK'c.uniformContinuousOn_of_continuous (hψ.1.mono hsub)
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 hunif (η / 2) (by positivity)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (ε₀ / 2) (δ / 2) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hεdef]; exact lt_min (by positivity) (by positivity)
  have hε2 : 2 * ε ≤ ε₀ := by
    have : ε ≤ ε₀ / 2 := by rw [hεdef]; exact min_le_left _ _
    linarith
  have hεδ : ε < δ := by
    have : ε ≤ δ / 2 := by rw [hεdef]; exact min_le_right _ _
    linarith
  have hK2 : Metric.cthickening (2 * ε) K ⊆ D := (Metric.cthickening_mono hε2 K).trans hsub
  obtain ⟨ψε, hsm, happ, hsubm⟩ := lem_18_23_16 D ψ hψ K hKc ε hεpos hK2
  have happK : ∀ x ∈ K, |ψε x - ψ x| ≤ η / 2 := by
    intro x hx
    apply happ x (Metric.self_subset_cthickening K hx)
    intro y hy
    have hxK' : x ∈ Metric.cthickening ε₀ K := Metric.self_subset_cthickening K hx
    have hyK' : y ∈ Metric.cthickening ε₀ K :=
      Metric.cthickening_mono (by linarith) K (Metric.mem_cthickening_of_dist_le y x ε K hx hy)
    have h := hδu y hyK' x hxK' (lt_of_le_of_lt hy hεδ)
    rw [Real.dist_eq] at h
    exact h.le
  -- the smooth maximum principle on the open `ε`-neighbourhood of `K`
  have hV : IsOpen (Metric.thickening ε K) := Metric.isOpen_thickening
  have hVsub : Metric.thickening ε K ⊆ Metric.cthickening ε K :=
    Metric.thickening_subset_cthickening ε K
  have hsm1 : ContDiff ℝ 1 ψε := hsm.of_le (by norm_cast)
  obtain ⟨ζ, hζ, hle⟩ := lem_18_23_17 (Metric.thickening ε K) hV ψε hsm1.contDiffOn
    (fun a b hab => hsubm a b (fun ζ hζ => hVsub (hab ζ hζ))) P T M
    (fun ζ hζ => Metric.self_subset_thickening hεpos K (hmemK ζ hζ))
  have hPK : P ∈ K := by
    have h := hmemK 0 (by simp)
    simpa using h
  have h1 := abs_le.1 (happK P hPK)
  have h2 := abs_le.1 (happK _ (hmemK ζ hζ.le))
  have h3 : ψ (P + ζ • T + ζ ^ 2 • M) ≤ ψ (P + ζs • T + ζs ^ 2 • M) :=
    hmaxs (show ζ ∈ Metric.sphere (0 : ℂ) 1 by simpa using hζ)
  linarith

end CConvexGromov.Paper
