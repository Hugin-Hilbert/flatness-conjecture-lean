-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.RealStructure
import CConvexGromov.Standard.HormanderExhaustion.RegularLevel
import CConvexGromov.Standard.HormanderExhaustion.Mollify
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Smoothly bounded pseudoconvex sublevel sets of a continuous plurisubharmonic exhaustion

Bridge for Hörmander's smooth pseudoconvex exhaustion between the general facts
(`RegularLevel.lean`, `Mollify.lean`) and the project's definitions `IsContinuousPSH`,
`IsPseudoconvex`, `HasSmoothBoundary`.

Let `u` be a continuous plurisubharmonic exhaustion of a bounded open set `D ⊂ ℂⁿ` and `c ∈ ℝ`.

1. `trunc D u M` (`M = c + 2`) is the continuous function on `ℂⁿ` equal to `min u M` on `D` and to
 `M` outside; it equals `u` on `{u < M}`.
2. `w = mollify μ φ (trunc D u M)` (`μ` a Haar measure) is smooth, within `1/8` of the truncation, and
 plurisubharmonic on discs whose `φ.rOut`-translates stay in `{u < M}`.
3. `exists_regular_level` gives a real linear form `ℓ`, `|ℓ| ≤ 1/8` on `D`, and a level
 `t ∈ (c + 1/2, c + 1)` such that `ρ = w - ℓ - t` has nonvanishing differential on `{ρ = 0}`.
 Real linear forms are pluriharmonic (`circleAverage_realLinear`), so `ρ` is plurisubharmonic
 (`exists_regularized_defining_function`).
4. `U = {u < M, ρ < 0}` is open, has the smooth defining function `ρ`, and `-1/ρ` is a continuous
 plurisubharmonic exhaustion of `U` (`isPseudoconvex_hasSmoothBoundary_of_defining`).
-/

namespace CConvexGromov.Standard.HormanderExhaustion

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

variable {n : ℕ}

/-! ## Real linear forms are pluriharmonic -/

/-- The mean of a real linear form over the circle `θ ↦ a + e^{iθ} b` is its value at `a`. -/
theorem circleAverage_realLinear (ℓ : Cn n →L[ℝ] ℝ) (a b : Cn n) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ℓ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) = ℓ a := by
  have hpt : ∀ θ : ℝ, ℓ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) =
      ℓ a + (Real.cos θ * ℓ b + Real.sin θ * ℓ (Complex.I • b)) := by
    intro θ
    have h1 : Complex.exp ((θ : ℂ) * Complex.I) • b =
        Real.cos θ • b + Real.sin θ • (Complex.I • b) := by
      rw [Complex.exp_mul_I, add_smul, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_smul,
        Complex.coe_smul, Complex.coe_smul]
    rw [h1]
    simp [map_add, map_smul]
  simp_rw [hpt]
  have hc1 : Continuous fun θ : ℝ => Real.cos θ * ℓ b := Real.continuous_cos.mul continuous_const
  have hc2 : Continuous fun θ : ℝ => Real.sin θ * ℓ (Complex.I • b) :=
    Real.continuous_sin.mul continuous_const
  have hi0 : IntervalIntegrable (fun _ : ℝ => ℓ a) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun θ : ℝ => Real.cos θ * ℓ b) volume 0 (2 * Real.pi) :=
    hc1.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => Real.sin θ * ℓ (Complex.I • b)) volume 0
      (2 * Real.pi) := hc2.intervalIntegrable _ _
  have hi12 : IntervalIntegrable
      (fun θ : ℝ => Real.cos θ * ℓ b + Real.sin θ * ℓ (Complex.I • b)) volume 0 (2 * Real.pi) :=
    (hc1.add hc2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi0 hi12, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, integral_cos,
    integral_sin, intervalIntegral.integral_const]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  simp only [Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero, sub_zero, sub_self,
    zero_mul, add_zero, smul_eq_mul]
  field_simp

/-- A real linear form is continuous plurisubharmonic (indeed pluriharmonic) on every set. -/
theorem isContinuousPSH_realLinear (D : Set (Cn n)) (ℓ : Cn n →L[ℝ] ℝ) :
    IsContinuousPSH D (fun z => ℓ z) :=
  ⟨ℓ.continuous.continuousOn, fun a b _ => (circleAverage_realLinear ℓ a b).ge⟩

/-! ## Truncation of an exhaustion -/

open Classical in
/-- `min u M` on `D`, extended by the constant `M` outside `D`. -/
noncomputable def trunc (D : Set (Cn n)) (u : Cn n → ℝ) (M : ℝ) (z : Cn n) : ℝ :=
  if z ∈ D then min (u z) M else M

variable {D : Set (Cn n)} {u : Cn n → ℝ} {M : ℝ} {z : Cn n}

theorem trunc_lt_iff : trunc D u M z < M ↔ z ∈ D ∧ u z < M := by
  unfold trunc
  split_ifs with h <;> simp [h]

theorem trunc_eq_of_lt (h : trunc D u M z < M) : trunc D u M z = u z := by
  obtain ⟨hD, hlt⟩ := trunc_lt_iff.mp h
  simp [trunc, hD, hlt.le]

theorem trunc_eq_of_notMem_sublevel (h : z ∉ {z | z ∈ D ∧ u z ≤ M}) : trunc D u M z = M := by
  unfold trunc
  split_ifs with hD
  · have hlt : M < u z := by
      by_contra h'
      exact h ⟨hD, not_lt.mp h'⟩
    exact min_eq_right hlt.le
  · rfl

theorem continuous_trunc (hD : IsOpen D) (hu : ContinuousOn u D)
    (hK : IsCompact {z | z ∈ D ∧ u z ≤ M}) : Continuous (trunc D u M) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ D
  · have h1 : ContinuousAt (fun y => min (u y) M) z :=
      (hu.continuousAt (hD.mem_nhds hz)).min continuousAt_const
    refine h1.congr ?_
    filter_upwards [hD.mem_nhds hz] with y hy
    simp [trunc, hy]
  · have hopen : IsOpen ({z | z ∈ D ∧ u z ≤ M}ᶜ) := hK.isClosed.isOpen_compl
    have hzc : z ∈ {z | z ∈ D ∧ u z ≤ M}ᶜ := fun h => hz h.1
    refine (continuousAt_const (y := M)).congr ?_
    filter_upwards [hopen.mem_nhds hzc] with y hy
    exact (trunc_eq_of_notMem_sublevel hy).symm

theorem uniformContinuous_trunc (hD : IsOpen D) (hu : ContinuousOn u D)
    (hK : IsCompact {z | z ∈ D ∧ u z ≤ M}) : UniformContinuous (trunc D u M) := by
  have hc : Continuous (trunc D u M) := continuous_trunc hD hu hK
  have hcs : HasCompactSupport (fun z => trunc D u M z - M) := by
    refine HasCompactSupport.intro hK fun z hz => ?_
    rw [trunc_eq_of_notMem_sublevel hz, sub_self]
  have huc : UniformContinuous (fun z => trunc D u M z - M) :=
    hcs.uniformContinuous_of_continuous (hc.sub continuous_const)
  have h := huc.add (uniformContinuous_const : UniformContinuous fun _ : Cn n => M)
  simpa using h

/-! ## From a regular plurisubharmonic defining function to a smoothly bounded pseudoconvex set -/

private theorem convexOn_inv_neg : ConvexOn ℝ (Iio (0 : ℝ)) (fun s => (-s)⁻¹) := by
  have h := (convexOn_zpow (-1)).comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hset : (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
    ext x
    simp
  rw [hset] at h
  refine h.congr fun x _ => ?_
  simp

/-- If `ρ` is smooth, plurisubharmonic on `U = {z ∈ D | u z < M, ρ z < 0}`, has nonvanishing
differential on its zero set in `{u ≤ M}`, and `ρ ≤ 0` forces `u ≤ M' < M` on `{u < M}`, then `U`
is pseudoconvex with smooth boundary and `closure U ⊆ {u ≤ M'}`. -/
theorem isPseudoconvex_hasSmoothBoundary_of_defining (hD : IsOpen D) (hu : ContinuousOn u D)
    (hc : ∀ c : ℝ, IsCompact {z | z ∈ D ∧ u z ≤ c}) {M' : ℝ} (hM : M' < M)
    {ρ : Cn n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (h2 : ∀ z ∈ D, u z < M → ρ z ≤ 0 → u z ≤ M')
    (h3 : ∀ z ∈ D, u z ≤ M → ρ z = 0 → fderiv ℝ ρ z ≠ 0)
    (h4 : IsContinuousPSH {z | z ∈ D ∧ u z < M ∧ ρ z < 0} ρ) :
    IsPseudoconvex {z | z ∈ D ∧ u z < M ∧ ρ z < 0} ∧
      HasSmoothBoundary {z | z ∈ D ∧ u z < M ∧ ρ z < 0} ∧
      closure {z | z ∈ D ∧ u z < M ∧ ρ z < 0} ⊆ {z | z ∈ D ∧ u z ≤ M'} := by
  set U : Set (Cn n) := {z | z ∈ D ∧ u z < M ∧ ρ z < 0} with hUdef
  have hρc : Continuous ρ := hρ.continuous
  have hWo : IsOpen {z | z ∈ D ∧ u z < M} := hu.isOpen_inter_preimage hD isOpen_Iio
  have hUo : IsOpen U := by
    have : U = {z | z ∈ D ∧ u z < M} ∩ ρ ⁻¹' Iio 0 := by
      ext z
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, h3⟩
    rw [this]
    exact hWo.inter (isOpen_Iio.preimage hρc)
  set T : Set (Cn n) := {z | z ∈ D ∧ u z ≤ M'} ∩ {z | ρ z ≤ 0} with hTdef
  have hTc : IsClosed T := (hc M').isClosed.inter (isClosed_le hρc continuous_const)
  have hUT : U ⊆ T := fun z hz => ⟨⟨hz.1, h2 z hz.1 hz.2.1 hz.2.2.le⟩, hz.2.2.le⟩
  have hclT : closure U ⊆ T := closure_minimal hUT hTc
  refine ⟨⟨hUo, fun z => (-ρ z)⁻¹, ?_, ?_⟩, ?_, hclT.trans inter_subset_left⟩
  · -- plurisubharmonicity of the exhaustion `-1/ρ`
    refine h4.convex_mono_comp (s := Iio 0) (χ := fun s => (-s)⁻¹) (convex_Iio 0)
      (fun z hz => hz.2.2) ?_ convexOn_inv_neg ?_
    · exact (continuousOn_id.neg).inv₀ fun s hs => neg_ne_zero.mpr (ne_of_lt hs)
    · intro x hx y hy hxy
      exact inv_anti₀ (neg_pos.mpr hy) (neg_le_neg hxy)
  · -- compact sublevel sets
    intro r
    by_cases hr : r ≤ 0
    · have hempty : {z | z ∈ U ∧ (-ρ z)⁻¹ ≤ r} = ∅ := by
        ext z
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro hz
        exact hr.trans_lt (inv_pos.mpr (neg_pos.mpr hz.2.2))
      rw [hempty]
      exact isCompact_empty
    · push Not at hr
      have heq : {z | z ∈ U ∧ (-ρ z)⁻¹ ≤ r} = T ∩ {z | ρ z ≤ -r⁻¹} := by
        ext z
        constructor
        · rintro ⟨hz, hle⟩
          refine ⟨hUT hz, ?_⟩
          have h1 : r⁻¹ ≤ -ρ z := (inv_le_comm₀ (neg_pos.mpr hz.2.2) hr).mp hle
          show ρ z ≤ -r⁻¹
          linarith
        · rintro ⟨⟨⟨hzD, hzu⟩, -⟩, hzr⟩
          have hzr' : ρ z ≤ -r⁻¹ := hzr
          have hneg : ρ z < 0 := by linarith [inv_pos.mpr hr]
          refine ⟨⟨hzD, lt_of_le_of_lt hzu hM, hneg⟩, ?_⟩
          exact (inv_le_comm₀ (neg_pos.mpr hneg) hr).mpr (by linarith)
      rw [heq]
      exact (hc M').of_isClosed_subset (hTc.inter (isClosed_le hρc continuous_const))
        (inter_subset_left.trans inter_subset_left)
  · -- smooth boundary: `ρ` is a defining function at every boundary point
    intro p hp
    have hpcl : p ∈ closure U := hp.1
    have hpU : p ∉ U := by
      have h := hp.2
      rwa [hUo.interior_eq] at h
    obtain ⟨⟨hpD, hpu⟩, hpρ⟩ := hclT hpcl
    have hpρ' : ρ p ≤ 0 := hpρ
    have hpM : u p < M := lt_of_le_of_lt hpu hM
    have hρ0 : ρ p = 0 := by
      refine le_antisymm hpρ' (not_lt.mp fun hlt => hpU ⟨hpD, hpM, hlt⟩)
    refine ⟨ρ, {z | z ∈ D ∧ u z < M}, hWo.mem_nhds ⟨hpD, hpM⟩, hρ.contDiffOn, fun x hx => ?_,
      h3 p hpD hpM.le hρ0⟩
    exact ⟨fun h => h.2.2, fun h => ⟨hx.1, hx.2, h⟩⟩

/-! ## Construction of the regularized defining function -/

/-- For a continuous plurisubharmonic exhaustion `u` of a bounded open set `D` and `c ∈ ℝ` there is
a smooth function `ρ`, negative on `{u ≤ c}`, with `ρ ≤ 0 ⇒ u ≤ c + 3/2` on `{u < c + 2}`, with
nonvanishing differential on `{ρ = 0} ∩ {u ≤ c + 2}`, and plurisubharmonic on
`{u < c + 2, ρ < 0}`. -/
theorem exists_regularized_defining_function (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hu : IsContinuousPSH D u) (hc : ∀ c : ℝ, IsCompact {z | z ∈ D ∧ u z ≤ c}) (c : ℝ) :
    ∃ ρ : Cn n → ℝ, ContDiff ℝ ∞ ρ ∧
      (∀ z ∈ D, u z ≤ c → ρ z < 0) ∧
      (∀ z ∈ D, u z < c + 2 → ρ z ≤ 0 → u z ≤ c + 3 / 2) ∧
      (∀ z ∈ D, u z ≤ c + 2 → ρ z = 0 → fderiv ℝ ρ z ≠ 0) ∧
      IsContinuousPSH {z | z ∈ D ∧ u z < c + 2 ∧ ρ z < 0} ρ := by
  set M : ℝ := c + 2 with hMdef
  set v : Cn n → ℝ := trunc D u M with hvdef
  have hvc : Continuous v := continuous_trunc hD hu.1 (hc M)
  have hvu : UniformContinuous v := uniformContinuous_trunc hD hu.1 (hc M)
  obtain ⟨δ, hδ, hδv⟩ := Metric.uniformContinuous_iff.mp hvu (1 / 8) (by norm_num)
  let φ : ContDiffBump (0 : Cn n) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let μ : Measure (Cn n) := Measure.addHaar
  set w : Cn n → ℝ := mollify μ φ v with hwdef
  have hw : ContDiff ℝ ∞ w := contDiff_mollify hvc
  have hwv : ∀ x, |w x - v x| ≤ 1 / 8 := fun x => by
    have h := dist_mollify_le (μ := μ) (φ := φ) hvc (η := 1 / 8)
      (fun x y hxy => (hδv hxy).le) x
    rwa [Real.dist_eq] at h
  have hvD : ∀ z ∈ D, u z < M → v z = u z := fun z hz hlt =>
    trunc_eq_of_lt (trunc_lt_iff.mpr ⟨hz, hlt⟩)
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Cn n)
  set R' : ℝ := max R 0 + 1 with hR'def
  have hR'pos : 0 < R' := by positivity
  obtain ⟨ℓ, hℓ, t, ht, hreg⟩ := exists_regular_level
    (hw.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) (hc M)
    (s := c + 1 / 2) (t := c + 1) (by linarith) (ε := 1 / (8 * R')) (by positivity)
  have hℓD : ∀ z ∈ D, |ℓ z| ≤ 1 / 8 := by
    intro z hz
    have hzR : ‖z‖ ≤ R' := by
      have h := hR hz
      rw [mem_closedBall_zero_iff] at h
      exact h.trans ((le_max_left R 0).trans (by linarith))
    calc |ℓ z| = ‖ℓ z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖z‖ := ℓ.le_opNorm z
      _ ≤ 1 / (8 * R') * R' := mul_le_mul hℓ.le hzR (norm_nonneg _) (by positivity)
      _ = 1 / 8 := by field_simp
  have hkey : ∀ z ∈ D, u z < M → w z - ℓ z - t ≤ 0 → u z ≤ c + 3 / 2 := by
    intro z hz huz hρz
    have h1 := abs_le.mp (hwv z)
    have h2 := abs_le.mp (hℓD z hz)
    rw [hvD z hz huz] at h1
    linarith [ht.2]
  refine ⟨fun z => w z - ℓ z - t, ?_, ?_, hkey, ?_, ?_⟩
  · exact (hw.sub ℓ.contDiff).sub contDiff_const
  · intro z hz huz
    have h1 := abs_le.mp (hwv z)
    have h2 := abs_le.mp (hℓD z hz)
    rw [hvD z hz (by linarith)] at h1
    show w z - ℓ z - t < 0
    linarith [ht.1]
  · intro z hz huz hρz hd
    have h1 : HasFDerivAt w (fderiv ℝ w z) z := (hw.differentiable (by simp) z).hasFDerivAt
    have hfd : fderiv ℝ (fun z => w z - ℓ z - t) z = fderiv ℝ w z - ℓ :=
      ((h1.sub ℓ.hasFDerivAt).sub_const t).fderiv
    rw [hfd, sub_eq_zero] at hd
    have hρz' : w z - ℓ z - t = 0 := hρz
    exact hreg z ⟨hz, huz⟩ (by linarith) hd
  · set U : Set (Cn n) := {z | z ∈ D ∧ u z < c + 2 ∧ w z - ℓ z - t < 0} with hUdef
    have hvW : IsContinuousPSH {z | z ∈ D ∧ u z < M} v :=
      (hu.mono fun z hz => hz.1).congr fun z hz => (hvD z hz.1 hz.2).symm
    have hwpsh : IsContinuousPSH U w := by
      refine ⟨hw.continuous.continuousOn, fun a b hdisc => ?_⟩
      refine mollify_le_integral hvc (continuous_circleDiscMap a b) (by positivity) ?_
      intro y hy
      have hy' : ‖y‖ < δ := hy
      have hdisc' : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → (a - y) + ζ • b ∈ {z | z ∈ D ∧ u z < M} := by
        intro ζ hζ
        obtain ⟨hpD, hpu, hpρ⟩ := hdisc ζ hζ
        have hup : u (a + ζ • b) ≤ c + 3 / 2 := hkey _ hpD hpu hpρ.le
        have hvp : v (a + ζ • b) = u (a + ζ • b) := hvD _ hpD hpu
        have hdist : dist ((a - y) + ζ • b) (a + ζ • b) < δ := by
          rw [dist_eq_norm]
          have : a - y + ζ • b - (a + ζ • b) = -y := by abel
          rw [this, norm_neg]
          exact hy'
        have h := hδv hdist
        rw [Real.dist_eq, abs_lt] at h
        have hlt : v ((a - y) + ζ • b) < M := by linarith [h.2]
        exact trunc_lt_iff.mp hlt
      have h := hvW.2 (a - y) b hdisc'
      have hpt : ∀ θ : ℝ, a + Complex.exp ((θ : ℂ) * Complex.I) • b - y =
          a - y + Complex.exp ((θ : ℂ) * Complex.I) • b := fun θ => by abel
      simp_rw [hpt]
      exact h
    have hsum := ((hwpsh.add (isContinuousPSH_realLinear U (-ℓ))).add_const (-t))
    refine hsum.congr fun z _ => ?_
    simp only [neg_apply]
    ring

/-- **Smoothly bounded pseudoconvex set between two sublevel sets.** For a continuous
plurisubharmonic exhaustion `u` of a bounded open set `D ⊂ ℂⁿ` and every `c ∈ ℝ` there is a
pseudoconvex open set `U` with smooth boundary such that `{u ≤ c} ⊆ U` and
`closure U ⊆ {u ≤ c + 2}`. -/
theorem exists_smooth_pseudoconvex_sublevel (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hu : IsContinuousPSH D u) (hc : ∀ c : ℝ, IsCompact {z | z ∈ D ∧ u z ≤ c}) (c : ℝ) :
    ∃ U : Set (Cn n), IsPseudoconvex U ∧ HasSmoothBoundary U ∧
      {z | z ∈ D ∧ u z ≤ c} ⊆ U ∧ closure U ⊆ {z | z ∈ D ∧ u z ≤ c + 2} := by
  obtain ⟨ρ, hρ, h1, h2, h3, h4⟩ := exists_regularized_defining_function hD hb hu hc c
  obtain ⟨hpc, hsb, hcl⟩ := isPseudoconvex_hasSmoothBoundary_of_defining hD hu.1 hc
    (M := c + 2) (M' := c + 3 / 2) (by linarith) hρ h2 h3 h4
  refine ⟨_, hpc, hsb, fun z hz => ⟨hz.1, by linarith [hz.2], h1 z hz.1 hz.2⟩, hcl.trans ?_⟩
  intro z hz
  exact ⟨hz.1, by linarith [hz.2]⟩

end CConvexGromov.Standard.HormanderExhaustion
