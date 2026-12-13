-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.PartFWeak
import CConvexGromov.Paper.S18.Lem_18_23_8
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A translate of an `L²` function is in `L²`. -/
private theorem memLp_translate {h : E → ℂ} (hh : MemLp h 2 volume) (a : E) :
    MemLp (fun y => h (y + a)) 2 volume :=
  hh.comp_measurePreserving (measurePreserving_add_right volume a)

/-- Translations act continuously on `L²`: `h(· + a) → h` in `L²` as `a → 0`. -/
private theorem tendsto_eLpNorm_translate_sub {h : E → ℂ} (hh : MemLp h 2 volume) :
    Tendsto (fun a : E => eLpNorm ((fun y => h (y + a)) - h) 2 volume) (𝓝 0) (𝓝 0) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have hcont : Continuous (fun a : E => (DomAddAct.mk a) +ᵥ (hh.toLp h)) :=
    (DomAddAct.continuous_mk).vadd continuous_const
  have h0 := hcont.tendsto 0
  rw [tendsto_iff_edist_tendsto_0] at h0
  refine h0.congr (fun a => ?_)
  have e1 : (DomAddAct.mk (0 : E)) +ᵥ (hh.toLp h) = hh.toLp h := by
    rw [DomAddAct.mk_zero, zero_vadd]
  rw [e1, DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
  congr 1
  funext y
  simp [add_comm]

/-- Mollification is linear (difference of two `L²` functions). -/
private theorem mollify_sub (φ : ContDiffBump (0 : E)) {a b : E → ℂ} (ha : MemLp a 2 volume)
    (hb : MemLp b 2 volume) : mollify φ (a - b) = mollify φ a - mollify φ b := by
  funext x
  have ha' := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed (ha.locallyIntegrable one_le_two) x
  have hb' := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed (hb.locallyIntegrable one_le_two) x
  unfold ConvolutionExistsAt at ha' hb'
  simp only [mollify, convolution, Pi.sub_apply, map_sub]
  exact integral_sub ha' hb'

/-- Translating by `s_m e` with `s_m → 0` and mollifying with bumps of radius `→ 0` converges in
`L²`, for every fixed `L²` function. -/
private theorem tendsto_mollify_translate (e : E) {h : E → ℂ} (hh : MemLp h 2 volume)
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0)) (φ : ℕ → ContDiffBump (0 : E))
    (hφ : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm (mollify (φ m) (fun y => h (y + s m • e)) - h) 2 volume)
      atTop (𝓝 0) := by
  have h8 := lem_18_23_8 h hh
  have hA : Tendsto (fun m => eLpNorm ((fun y => h (y + s m • e)) - h) 2 volume)
      atTop (𝓝 0) := by
    have hse : Tendsto (fun m => s m • e) atTop (𝓝 (0 : E)) := by
      simpa using hs.smul_const e
    exact (tendsto_eLpNorm_translate_sub hh).comp hse
  have hB : Tendsto (fun m => eLpNorm (mollify (φ m) h - h) 2 volume) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hεtop : ε = ⊤
    · simp [hεtop]
    obtain ⟨δ, hδ, hδ'⟩ := h8.2 ε.toReal (ENNReal.toReal_pos hε.ne' hεtop)
    filter_upwards [hφ.eventually (gt_mem_nhds hδ)] with m hm
    exact (hδ' (φ m) hm).trans (ENNReal.ofReal_toReal hεtop).le
  have hsum := hA.add hB
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun m => ?_)
  have hts : MemLp (fun y => h (y + s m • e)) 2 volume := memLp_translate hh _
  have h1 := ((lem_18_23_8 _ (hts.sub hh)).1 (φ m)).2.2.1
  have heq : mollify (φ m) (fun y => h (y + s m • e)) - h =
      mollify (φ m) ((fun y => h (y + s m • e)) - h) + (mollify (φ m) h - h) := by
    rw [mollify_sub (φ m) hts hh]; abel
  show eLpNorm (mollify (φ m) (fun y => h (y + s m • e)) - h) 2 volume ≤
    eLpNorm ((fun y => h (y + s m • e)) - h) 2 volume + eLpNorm (mollify (φ m) h - h) 2 volume
  rw [heq]
  calc eLpNorm (mollify (φ m) ((fun y => h (y + s m • e)) - h) + (mollify (φ m) h - h)) 2 volume
      ≤ eLpNorm (mollify (φ m) ((fun y => h (y + s m • e)) - h)) 2 volume +
          eLpNorm (mollify (φ m) h - h) 2 volume :=
        eLpNorm_add_le ((lem_18_23_8 _ (hts.sub hh)).1 (φ m)).2.1.aestronglyMeasurable
          (((lem_18_23_8 _ hh).1 (φ m)).2.1.sub hh).aestronglyMeasurable one_le_two
    _ ≤ eLpNorm ((fun y => h (y + s m • e)) - h) 2 volume +
          eLpNorm (mollify (φ m) h - h) 2 volume := by gcongr

/-- `[lem:R-halfspace-approx]` Approximation from inside the half-space. Let `v ∈ L²(E)` vanish
a.e. outside a compact set `K₀` and a.e. on `{⟨y,e⟩ > 0}`, and let `W ⊇ K₀` be open. Then there are
`ψ_m ∈ C_c^∞({⟨y,e⟩ < 0} ∩ W)` with `ψ_m → v` in `L²` and `D_u ψ_m → D_u v` in `L²` for every
direction `u` in which `v` has a weak derivative in `L²`. -/
theorem lem_18_23_28 (e : E) (he : ‖e‖ = 1) (v : E → ℂ) (hv : MemLp v 2 volume)
    (K₀ W : Set E) (hK₀ : IsCompact K₀) (hW : IsOpen W) (hK₀W : K₀ ⊆ W)
    (hv0 : ∀ᵐ y, y ∉ K₀ → v y = 0) (hv1 : ∀ᵐ y, 0 < inner ℝ y e → v y = 0) :
    ∃ ψ : ℕ → E → ℂ,
      (∀ m, ContDiff ℝ ∞ (ψ m) ∧ HasCompactSupport (ψ m) ∧
        tsupport (ψ m) ⊆ {y | inner ℝ y e < 0} ∩ W) ∧
      Tendsto (fun m => eLpNorm (ψ m - v) 2 volume) atTop (𝓝 0) ∧
      ∀ (u : E) (g : E → ℂ), HasWeakDeriv u v g →
        Tendsto (fun m => eLpNorm ((fun y => fderiv ℝ (ψ m) y u) - g) 2 volume)
          atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hδW⟩ := hK₀.exists_cthickening_subset_open hW hK₀W
  set s : ℕ → ℝ := fun m => δ / (2 * ((m : ℝ) + 1)) with hs_def
  have hs_pos : ∀ m, 0 < s m := fun m => by positivity
  have hs_le : ∀ m, s m ≤ δ / 2 := by
    intro m
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    exact div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
  have hs_tend : Tendsto s atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (δ / 2) * (1 / ((m : ℝ) + 1))) atTop (𝓝 ((δ / 2) * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 2)
    rw [mul_zero] at h1
    refine h1.congr (fun m => ?_)
    simp only [hs_def]
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  let φ : ℕ → ContDiffBump (0 : E) := fun m =>
    ⟨s m / 4, s m / 2, by have := hs_pos m; positivity, by have := hs_pos m; linarith⟩
  have hφr : ∀ m, (φ m).rOut = s m / 2 := fun m => rfl
  have hφ_tend : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0) := by
    simpa [hφr] using hs_tend.div_const 2
  refine ⟨fun m => mollify (φ m) (fun y => v (y + s m • e)), ?_, ?_, ?_⟩
  · intro m
    have hvs : MemLp (fun y => v (y + s m • e)) 2 volume := memLp_translate hv _
    obtain ⟨hsm, -, -, -, hsupp⟩ := (lem_18_23_8 _ hvs).1 (φ m)
    set A : Set E := {y | y + s m • e ∈ K₀ ∧ inner ℝ (y + s m • e) e ≤ 0} with hA_def
    have hqmp := (measurePreserving_add_right (volume : Measure E) (s m • e)).quasiMeasurePreserving
    have hA : ∀ᵐ y, y ∉ A → v (y + s m • e) = 0 := by
      have h0 := hqmp.tendsto_ae.eventually hv0
      have h1 := hqmp.tendsto_ae.eventually hv1
      filter_upwards [h0, h1] with y hy0 hy1 hyA
      by_cases hK : y + s m • e ∈ K₀
      · apply hy1
        by_contra hle
        exact hyA ⟨hK, not_lt.mp hle⟩
      · exact hy0 hK
    set C : Set E := Metric.cthickening δ K₀ ∩ {x | inner ℝ x e ≤ -(s m / 2)} with hC_def
    have hCclosed : IsClosed C :=
      Metric.isClosed_cthickening.inter (isClosed_le (by fun_prop) continuous_const)
    have hsub : Function.support (mollify (φ m) fun y => v (y + s m • e)) ⊆ C := by
      intro x hx
      by_contra hxC
      apply hx
      apply hsupp A hA x
      intro y hy
      by_contra hlt
      rw [not_le, hφr] at hlt
      apply hxC
      have hsm_pos := hs_pos m
      have hsm_le := hs_le m
      constructor
      · apply Metric.mem_cthickening_of_dist_le x (y + s m • e) δ K₀ hy.1
        have hd : dist y (y + s m • e) = s m := by
          rw [dist_eq_norm]
          simp [norm_smul, he, abs_of_pos hsm_pos]
        calc dist x (y + s m • e) ≤ dist x y + dist y (y + s m • e) := dist_triangle _ _ _
          _ ≤ δ := by rw [hd]; linarith
      · have h1 : inner ℝ (y + s m • e) e = inner ℝ y e + s m := by
          rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he]; simp
        have h2 : inner ℝ x e = inner ℝ y e + inner ℝ (x - y) e := by
          rw [← inner_add_left]; simp
        have h3 : inner ℝ (x - y) e ≤ ‖x - y‖ := by
          calc inner ℝ (x - y) e ≤ ‖x - y‖ * ‖e‖ := real_inner_le_norm _ _
            _ = ‖x - y‖ := by rw [he, mul_one]
        have h4 : ‖x - y‖ < s m / 2 := by rwa [← dist_eq_norm]
        have h5 := hy.2
        show inner ℝ x e ≤ -(s m / 2)
        linarith
    have hts : tsupport (mollify (φ m) fun y => v (y + s m • e)) ⊆ C :=
      closure_minimal hsub hCclosed
    refine ⟨hsm, ?_, ?_⟩
    · exact IsCompact.of_isClosed_subset hK₀.cthickening (isClosed_tsupport _)
        (hts.trans Set.inter_subset_left)
    · intro x hx
      have hxC := hts hx
      have h2 : inner ℝ x e ≤ -(s m / 2) := hxC.2
      have hsm_pos := hs_pos m
      exact ⟨show inner ℝ x e < 0 by linarith, hδW hxC.1⟩
  · exact tendsto_mollify_translate e hv s hs_tend φ hφ_tend
  · intro u g hg
    have hfd : ∀ m, (fun y => fderiv ℝ (mollify (φ m) (fun y => v (y + s m • e))) y u) =
        mollify (φ m) (fun y => g (y + s m • e)) := by
      intro m
      funext x
      exact ((lem_18_23_8 _ (memLp_translate hv _)).1 (φ m)).2.2.2.1 u _
        (hg.comp_add_right _) x
    simp only [hfd]
    exact tendsto_mollify_translate e hg.memLp_right s hs_tend φ hφ_tend

end CConvexGromov.Paper
