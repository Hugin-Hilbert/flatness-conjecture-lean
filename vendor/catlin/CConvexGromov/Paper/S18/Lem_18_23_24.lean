import CConvexGromov.Standard.Mkh.PartFTang

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[lem:R-tangential-mollifier]` Averages of translates and the tangential mollifier
`J = tmoll e φ` (`ε = φ.rOut`). (i) Schur bound for `y ↦ ∫ K(y,τ) v(y - Pτ) dτ` with
`|K(y,τ)| ≤ κ(τ)`, `κ ∈ L¹`; (ii) `‖J v‖₂ ≤ ‖v‖₂`, `J v → v` in `L²` as `ε → 0`, and
`∫ (J v) ζ = ∫ v (J ζ)`; (iii) `J` maps `C_c^∞` into itself, commutes with derivatives there and
enlarges supports by at most `ε`; (iv) `J` commutes with the indicator of a set `{⟨y,e⟩ ∈ I}`,
`J v (y)` only depends on `v` on the part of the ball `B(y,ε)` in the hyperplane through `y`, `J`
respects a.e. equality and decreases the `L²` norm over `{⟨y,e⟩ ∈ I}`; (v) `J` commutes with weak
derivatives. -/
theorem lem_18_23_24 (e : E) (he : ‖e‖ = 1) :
    (∀ (K : E → E → ℂ) (κ : E → ℝ) (v : E → ℂ), Measurable (Function.uncurry K) →
      Integrable κ volume → (∀ y τ, ‖K y τ‖ ≤ κ τ) → MemLp v 2 volume →
      MemLp (fun y => ∫ τ, K y τ * v (y - tproj e τ)) 2 volume ∧
      eLpNorm (fun y => ∫ τ, K y τ * v (y - tproj e τ)) 2 volume ≤
        ENNReal.ofReal (∫ τ, κ τ) * eLpNorm v 2 volume) ∧
    (∀ (φ : ContDiffBump (0 : E)) (v : E → ℂ), MemLp v 2 volume →
      MemLp (tmoll e φ v) 2 volume ∧ eLpNorm (tmoll e φ v) 2 volume ≤ eLpNorm v 2 volume) ∧
    (∀ v : E → ℂ, MemLp v 2 volume → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ φ : ContDiffBump (0 : E), φ.rOut < δ →
        eLpNorm (tmoll e φ v - v) 2 volume ≤ ENNReal.ofReal ε) ∧
    (∀ (φ : ContDiffBump (0 : E)) (v ζ : E → ℂ), MemLp v 2 volume → MemLp ζ 2 volume →
      ∫ y, tmoll e φ v y * ζ y = ∫ y, v y * tmoll e φ ζ y) ∧
    (∀ (φ : ContDiffBump (0 : E)) (ψ : E → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ContDiff ℝ ∞ (tmoll e φ ψ) ∧ HasCompactSupport (tmoll e φ ψ) ∧
      (∀ y w, fderiv ℝ (tmoll e φ ψ) y w = tmoll e φ (fun z => fderiv ℝ ψ z w) y) ∧
      tsupport (tmoll e φ ψ) ⊆ Metric.cthickening φ.rOut (tsupport ψ)) ∧
    (∀ (φ : ContDiffBump (0 : E)) (v : E → ℂ) (I : Set ℝ) (y : E),
      tmoll e φ (Set.indicator {z | inner ℝ z e ∈ I} v) y =
        Set.indicator {z | inner ℝ z e ∈ I} (tmoll e φ v) y) ∧
    (∀ (φ : ContDiffBump (0 : E)) (v : E → ℂ) (y : E),
      (∀ z, inner ℝ z e = inner ℝ y e → dist z y < φ.rOut → v z = 0) → tmoll e φ v y = 0) ∧
    (∀ (φ : ContDiffBump (0 : E)) (v v' : E → ℂ), MemLp v 2 volume → v =ᵐ[volume] v' →
      tmoll e φ v =ᵐ[volume] tmoll e φ v') ∧
    (∀ (φ : ContDiffBump (0 : E)) (v : E → ℂ) (I : Set ℝ), MeasurableSet I → MemLp v 2 volume →
      eLpNorm (tmoll e φ v) 2 (volume.restrict {z | inner ℝ z e ∈ I}) ≤
        eLpNorm v 2 (volume.restrict {z | inner ℝ z e ∈ I})) ∧
    (∀ (φ : ContDiffBump (0 : E)) (w : E) (v g : E → ℂ), HasWeakDeriv w v g →
      HasWeakDeriv w (tmoll e φ v) (tmoll e φ g)) := by
  refine ⟨fun K κ v hK hκ hKκ hv => schur_bound (tproj e) hK hκ hKκ hv,
    fun φ v hv => ⟨tmoll_memLp e φ hv, eLpNorm_tmoll_le e φ hv⟩,
    fun v hv ε hε => tmoll_tendsto e hv hε,
    fun φ v ζ hv hζ => integral_tmoll_mul e φ hv hζ,
    fun φ ψ hψ hψc => ⟨contDiff_tmoll e φ hψ hψc, hasCompactSupport_tmoll e φ hψc,
      fun y w => fderiv_tmoll_apply e φ (hψ.of_le (by simp)) hψc y w,
      tsupport_tmoll_subset φ he ψ⟩,
    fun φ v I y => tmoll_indicator φ he v I y,
    fun φ v y h => tmoll_eq_zero_of_forall φ he v y h,
    fun φ v v' _ h => tmoll_congr_ae e φ h,
    fun φ v I hI hv => eLpNorm_tmoll_restrict_le φ he hI hv,
    fun φ w v g h => HasWeakDeriv.tmoll e φ h⟩

end CConvexGromov.Paper
