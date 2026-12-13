import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Paper.S18.Lem_18_23_18
import CConvexGromov.Paper.S18.Lem_18_23_20

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- `[prop:R-levi]` Levi pseudoconvexity of the boundary: if `U` is pseudoconvex (it has a continuous
plurisubharmonic exhaustion) and `ρ` is a global defining function of `U`, then the Levi form of `ρ`
is nonnegative on complex tangent vectors at boundary points. (Boundedness of `U` is not needed.) -/
theorem prop_18_23_21 {n : ℕ} (U : Set (Cn n)) (hpc : IsPseudoconvex U) (ρ : Cn n → ℝ)
    (hρ : IsDefiningFunction U ρ) (p : Cn n) (hp : p ∈ frontier U) (t : Cn n)
    (ht : dFormReal ρ p t = 0) : 0 ≤ leviFormVec ρ p t := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨hU, ψ, hψ, hcomp⟩ := hpc
  have hρp : ρ p = 0 := (hρ.frontier_iff p).1 hp
  have hρ2 : ContDiff ℝ 2 ρ := hρ.smooth.of_le (by norm_cast)
  obtain ⟨ν, T, M, s₀, κ, hs₀, hκ, hdisc⟩ :=
    lem_18_23_20 ρ hρ2 p hρp (hρ.fderiv_ne p hp) t ht hneg
  set K : Set (Cn n) := Metric.closedBall p 1 ∩ {x | ρ x ≤ -κ} with hKdef
  have hKc : IsCompact K :=
    (isCompact_closedBall p 1).inter_right (isClosed_le hρ.smooth.continuous continuous_const)
  have hKU : K ⊆ U := fun x hx => (hρ.mem_iff x).2 (by
    have h2 : ρ x ≤ -κ := hx.2
    linarith)
  obtain ⟨m, hm⟩ := hKc.exists_bound_of_continuousOn (hψ.1.mono hKU)
  have hmem : ∀ s : ℝ, 0 < s → s ≤ s₀ → p - s • ν ∈ {z | z ∈ U ∧ ψ z ≤ m} := by
    intro s hs hs'
    have hin : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → (p - s • ν) + ζ • T + ζ ^ 2 • M ∈ U := fun ζ hζ =>
      (hρ.mem_iff _).2 (hdisc s hs hs' ζ hζ).2.1
    obtain ⟨ζ, hζ, hle⟩ := lem_18_23_18 U hU ψ hψ (p - s • ν) T M hin
    have h3 := hdisc s hs hs' ζ hζ.le
    have hK : (p - s • ν) + ζ • T + ζ ^ 2 • M ∈ K :=
      ⟨Metric.mem_closedBall.2 h3.1, h3.2.2 hζ⟩
    refine ⟨?_, hle.trans ((le_abs_self _).trans (hm _ hK))⟩
    have := hin 0 (by simp)
    simpa using this
  have hclosed : IsClosed {z | z ∈ U ∧ ψ z ≤ m} := (hcomp m).isClosed
  have htend : Tendsto (fun s : ℝ => p - s • ν) (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous (fun s : ℝ => p - s • ν) := by fun_prop
    have h := hc.tendsto 0
    simp only [zero_smul, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), p - s • ν ∈ {z | z ∈ U ∧ ψ z ≤ m} := by
    filter_upwards [Ioc_mem_nhdsGT hs₀] with s hs using hmem s hs.1 hs.2
  have hpU : p ∈ U := (hclosed.mem_of_tendsto htend hev).1
  rw [hU.frontier_eq] at hp
  exact hp.2 hpU

end CConvexGromov.Paper
