-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Foundations.Pluripotential
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convex.Slope

/-!
# API and sanity lemmas for `Pluripotential.lean`

Proved API for `IsContinuousPSH`, `IsPseudoconvex`, `ddbarTest`, `formCoeffExt`, `hessPairing`,
`HessGeOn`, `essOsc`, `dFormReal`, `leviFormVec`, `leviFormForm`, and `dPhiContract`, together
with sanity theorems for `z ↦ ‖z‖ ^ 2` and `Metric.ball (0 : Cn n) 1`.
-/

namespace CConvexGromov

open MeasureTheory Filter Set
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {n : ℕ}

/-! ## 1. Continuous plurisubharmonic functions (`IsContinuousPSH`) -/

lemma circleDiscMap_mem {D : Set (Cn n)} {a b : Cn n}
    (hdisc : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ D) (θ : ℝ) :
    a + Complex.exp ((θ : ℂ) * Complex.I) • b ∈ D :=
  hdisc _ (by rw [Complex.norm_exp_ofReal_mul_I])

lemma continuous_circleDiscMap (a b : Cn n) :
    Continuous (fun θ : ℝ => a + Complex.exp ((θ : ℂ) * Complex.I) • b) := by
  fun_prop

lemma IsContinuousPSH.continuousOn {D : Set (Cn n)} {u : Cn n → ℝ}
    (hu : IsContinuousPSH D u) : ContinuousOn u D :=
  hu.1

/-- On every closed complex disc inside `D`, the boundary circle pullback of a `ContinuousOn u D`
function is continuous on `ℝ`, hence `IntervalIntegrable` on `[0, 2π]` (no Bochner junk). -/
lemma continuous_comp_circleDiscMap {D : Set (Cn n)} {u : Cn n → ℝ}
    (hu : ContinuousOn u D) {a b : Cn n} (hdisc : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ D) :
    Continuous (fun θ : ℝ => u (a + Complex.exp ((θ : ℂ) * Complex.I) • b)) :=
  hu.comp_continuous (continuous_circleDiscMap a b) (circleDiscMap_mem hdisc)

lemma intervalIntegrable_comp_circleDiscMap {D : Set (Cn n)} {u : Cn n → ℝ}
    (hu : ContinuousOn u D) {a b : Cn n} (hdisc : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ D) :
    IntervalIntegrable (fun θ : ℝ => u (a + Complex.exp ((θ : ℂ) * Complex.I) • b))
      volume (0 : ℝ) (2 * Real.pi) :=
  (continuous_comp_circleDiscMap hu hdisc).intervalIntegrable _ _

@[simp]
lemma isContinuousPSH_empty (u : Cn n → ℝ) : IsContinuousPSH (∅ : Set (Cn n)) u := by
  refine ⟨continuousOn_empty u, fun a b hdisc => ?_⟩
  exact False.elim (hdisc 0 (by simp))

lemma isContinuousPSH_const (D : Set (Cn n)) (c : ℝ) : IsContinuousPSH D (fun _ => c) := by
  refine ⟨continuousOn_const, fun a b _ => ?_⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]

lemma IsContinuousPSH.mono {D₁ D₂ : Set (Cn n)} {u : Cn n → ℝ}
    (hsub : D₁ ⊆ D₂) (hu : IsContinuousPSH D₂ u) : IsContinuousPSH D₁ u :=
  ⟨hu.1.mono hsub, fun a b hdisc => hu.2 a b fun ζ hζ => hsub (hdisc ζ hζ)⟩

lemma IsContinuousPSH.congr {D : Set (Cn n)} {u₁ u₂ : Cn n → ℝ}
    (hu : IsContinuousPSH D u₁) (heq : Set.EqOn u₁ u₂ D) : IsContinuousPSH D u₂ := by
  refine ⟨hu.1.congr heq.symm, fun a b hdisc => ?_⟩
  have ha : a ∈ D := by simpa using hdisc 0 (by simp)
  rw [← heq ha]
  refine (hu.2 a b hdisc).trans_eq ?_
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  exact heq (circleDiscMap_mem hdisc θ)

lemma IsContinuousPSH.add {D : Set (Cn n)} {u v : Cn n → ℝ}
    (hu : IsContinuousPSH D u) (hv : IsContinuousPSH D v) :
    IsContinuousPSH D (fun z => u z + v z) := by
  refine ⟨hu.1.add hv.1, fun a b hdisc => ?_⟩
  have hiu := intervalIntegrable_comp_circleDiscMap hu.1 hdisc
  have hiv := intervalIntegrable_comp_circleDiscMap hv.1 hdisc
  rw [intervalIntegral.integral_add hiu hiv, mul_add]
  exact add_le_add (hu.2 a b hdisc) (hv.2 a b hdisc)

lemma IsContinuousPSH.add_const {D : Set (Cn n)} {u : Cn n → ℝ}
    (hu : IsContinuousPSH D u) (c : ℝ) : IsContinuousPSH D (fun z => u z + c) :=
  hu.add (isContinuousPSH_const D c)

lemma IsContinuousPSH.const_add {D : Set (Cn n)} {u : Cn n → ℝ}
    (c : ℝ) (hu : IsContinuousPSH D u) : IsContinuousPSH D (fun z => c + u z) :=
  (isContinuousPSH_const D c).add hu

lemma IsContinuousPSH.const_mul_of_nonneg {D : Set (Cn n)} {u : Cn n → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hu : IsContinuousPSH D u) :
    IsContinuousPSH D (fun z => c * u z) := by
  refine ⟨continuousOn_const.mul hu.1, fun a b hdisc => ?_⟩
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ c, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.2 a b hdisc) hc

lemma IsContinuousPSH.max {D : Set (Cn n)} {u v : Cn n → ℝ}
    (hu : IsContinuousPSH D u) (hv : IsContinuousPSH D v) :
    IsContinuousPSH D (fun z => max (u z) (v z)) := by
  refine ⟨hu.1.sup hv.1, fun a b hdisc => ?_⟩
  have himax := intervalIntegrable_comp_circleDiscMap (hu.1.sup hv.1) hdisc
  refine max_le ?_ ?_
  · refine (hu.2 a b hdisc).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact intervalIntegral.integral_mono_on (by positivity)
      (intervalIntegrable_comp_circleDiscMap hu.1 hdisc) himax fun θ _ => le_max_left _ _
  · refine (hv.2 a b hdisc).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact intervalIntegral.integral_mono_on (by positivity)
      (intervalIntegrable_comp_circleDiscMap hv.1 hdisc) himax fun θ _ => le_max_right _ _

/-- Supporting-line lemma for a convex function `χ : ℝ → ℝ` at an interior point `m < x₀ < M`
of `s`. -/
private lemma exists_supporting_line_of_convexOn {s : Set ℝ} {χ : ℝ → ℝ} (hχ : ConvexOn ℝ s χ)
    {m x₀ M : ℝ} (hm : m ∈ s) (hM : M ∈ s) (hmx : m < x₀) (hxM : x₀ < M) :
    ∃ c : ℝ, ∀ y ∈ s, χ x₀ + c * (y - x₀) ≤ χ y := by
  let S : Set ℝ := {r : ℝ | ∃ u ∈ s, u < x₀ ∧ r = (χ x₀ - χ u) / (x₀ - u)}
  have hS_ne : S.Nonempty := ⟨(χ x₀ - χ m) / (x₀ - m), m, hm, hmx, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(χ M - χ x₀) / (M - x₀), ?_⟩
    rintro r ⟨u, hu, hux, rfl⟩
    exact hχ.slope_mono_adjacent hu hM hux hxM
  refine ⟨sSup S, fun y hy => ?_⟩
  rcases lt_trichotomy y x₀ with hyx | rfl | hxy
  · have h_le : (χ x₀ - χ y) / (x₀ - y) ≤ sSup S :=
      le_csSup hS_bdd ⟨y, hy, hyx, rfl⟩
    have hpos : 0 < x₀ - y := sub_pos.mpr hyx
    have hmul := (div_le_iff₀ hpos).mp h_le
    linarith
  · simp
  · have h_le : sSup S ≤ (χ y - χ x₀) / (y - x₀) := by
      refine csSup_le hS_ne ?_
      rintro r ⟨u, hu, hux, rfl⟩
      exact hχ.slope_mono_adjacent hu hy hux hxy
    have hpos : 0 < y - x₀ := sub_pos.mpr hxy
    have hmul := (le_div_iff₀ hpos).mp h_le
    linarith

/-- Composition of a continuous PSH function with a continuous convex nondecreasing function on a
convex set `s ⊆ ℝ` containing `u '' D` is continuous PSH. -/
theorem IsContinuousPSH.convex_mono_comp {D : Set (Cn n)} {u : Cn n → ℝ} {s : Set ℝ} {χ : ℝ → ℝ}
    (hu : IsContinuousPSH D u) (hs : Convex ℝ s) (hu_mem : MapsTo u D s)
    (hχ_cont : ContinuousOn χ s) (hχ_conv : ConvexOn ℝ s χ) (hχ_mono : MonotoneOn χ s) :
    IsContinuousPSH D (fun z => χ (u z)) := by
  refine ⟨hχ_cont.comp hu.1 hu_mem, fun a b hdisc => ?_⟩
  let f : ℝ → ℝ := fun θ => u (a + Complex.exp ((θ : ℂ) * Complex.I) • b)
  have hf_cont : Continuous f := continuous_comp_circleDiscMap hu.1 hdisc
  have hgf_cont : Continuous (fun θ => χ (f θ)) :=
    hχ_cont.comp_continuous hf_cont fun θ => hu_mem (circleDiscMap_mem hdisc θ)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let x₀ : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ
  let K : Set ℝ := f '' Set.Icc 0 (2 * Real.pi)
  have hK_ne : K.Nonempty := ⟨f 0, 0, ⟨le_rfl, hpi_pos.le⟩, rfl⟩
  have hK_comp : IsCompact K := isCompact_Icc.image hf_cont
  have hK_sub : K ⊆ s := by
    rintro _ ⟨θ, _, rfl⟩
    exact hu_mem (circleDiscMap_mem hdisc θ)
  obtain ⟨m, hmK, hm_le⟩ := hK_comp.exists_isLeast hK_ne
  obtain ⟨M, hMK, hM_ge⟩ := hK_comp.exists_isGreatest hK_ne
  have hm_s : m ∈ s := hK_sub hmK
  have hM_s : M ∈ s := hK_sub hMK
  have hf_Icc : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), m ≤ f θ ∧ f θ ≤ M := fun θ hθ =>
    ⟨hm_le ⟨θ, hθ, rfl⟩, hM_ge ⟨θ, hθ, rfl⟩⟩
  have hx₀_ge : m ≤ x₀ := by
    have h_int : ∫ _ in (0 : ℝ)..(2 * Real.pi), m ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ :=
      intervalIntegral.integral_mono_on hpi_pos.le intervalIntegrable_const
        (hf_cont.intervalIntegrable _ _) fun θ hθ => (hf_Icc θ hθ).1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_int
    have hmul := mul_le_mul_of_nonneg_left h_int (inv_nonneg.mpr hpi_pos.le)
    rwa [inv_mul_cancel_left₀ hpi_pos.ne'] at hmul
  have hx₀_le : x₀ ≤ M := by
    have h_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), M :=
      intervalIntegral.integral_mono_on hpi_pos.le (hf_cont.intervalIntegrable _ _)
        intervalIntegrable_const fun θ hθ => (hf_Icc θ hθ).2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_int
    have hmul := mul_le_mul_of_nonneg_left h_int (inv_nonneg.mpr hpi_pos.le)
    rwa [inv_mul_cancel_left₀ hpi_pos.ne'] at hmul
  have hx₀_s : x₀ ∈ s := hs.ordConnected.out hm_s hM_s ⟨hx₀_ge, hx₀_le⟩
  have hua_s : u a ∈ s := hu_mem (by simpa using hdisc 0 (by simp))
  have h_step1 : χ (u a) ≤ χ x₀ := hχ_mono hua_s hx₀_s (hu.2 a b hdisc)
  refine h_step1.trans ?_
  rcases eq_or_lt_of_le hx₀_ge with rfl | hmx
  · -- `x₀ = m`: monotonicity gives `χ x₀ ≤ χ (f θ)` pointwise on `[0, 2π]`.
    have h_int : ∫ _ in (0 : ℝ)..(2 * Real.pi), χ x₀ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), χ (f θ) :=
      intervalIntegral.integral_mono_on hpi_pos.le intervalIntegrable_const
        (hgf_cont.intervalIntegrable _ _) fun θ hθ =>
          hχ_mono hx₀_s (hu_mem (circleDiscMap_mem hdisc θ)) (hf_Icc θ hθ).1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_int
    have hmul := mul_le_mul_of_nonneg_left h_int (inv_nonneg.mpr hpi_pos.le)
    rwa [inv_mul_cancel_left₀ hpi_pos.ne'] at hmul
  rcases eq_or_lt_of_le hx₀_le with rfl | hxM
  · -- `x₀ = M`: `M - f = 0` a.e. on `(0, 2π]`, hence `χ (f θ) = χ x₀` a.e. there.
    have h_diff_zero : ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (x₀ - f θ) = 0 := by
      rw [← intervalIntegral.integral_of_le hpi_pos.le,
        intervalIntegral.integral_sub intervalIntegrable_const (hf_cont.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hf_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 2 * Real.pi * x₀ := by
        dsimp [x₀]
        field_simp [hpi_pos.ne']
      linarith
    have h_ae_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))]
        fun θ => x₀ - f θ :=
      (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ =>
        sub_nonneg.mpr (hf_Icc θ (Ioc_subset_Icc_self hθ)).2
    have h_ae_eq : (fun θ => x₀ - f θ) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae h_ae_nonneg
        (continuous_const.sub hf_cont).integrableOn_Ioc).mp h_diff_zero
    have h_gf_ae : (fun θ => χ (f θ)) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))]
        fun _ => χ x₀ := by
      filter_upwards [h_ae_eq] with θ hθ
      have hθ0 : x₀ - f θ = 0 := hθ
      have hfeq : f θ = x₀ := by linarith
      simp [hfeq]
    rw [intervalIntegral.integral_of_le hpi_pos.le, integral_congr_ae h_gf_ae,
      ← intervalIntegral.integral_of_le hpi_pos.le, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, inv_mul_cancel_left₀ hpi_pos.ne']
  · -- `m < x₀ < M`: apply supporting line at `x₀`.
    obtain ⟨c, hc⟩ := exists_supporting_line_of_convexOn hχ_conv hm_s hM_s hmx hxM
    have hlin_int : IntervalIntegrable (fun θ => χ x₀ + c * (f θ - x₀)) volume 0 (2 * Real.pi) :=
      (continuous_const.add (continuous_const.mul (hf_cont.sub continuous_const))).intervalIntegrable _ _
    have h_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (χ x₀ + c * (f θ - x₀)) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), χ (f θ) :=
      intervalIntegral.integral_mono_on hpi_pos.le hlin_int (hgf_cont.intervalIntegrable _ _)
        fun θ _ => hc (f θ) (hu_mem (circleDiscMap_mem hdisc θ))
    have h_lhs : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (χ x₀ + c * (f θ - x₀)) = χ x₀ := by
      have hi1 : IntervalIntegrable (fun _ : ℝ => χ x₀) volume 0 (2 * Real.pi) := intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun θ => c * (f θ - x₀)) volume 0 (2 * Real.pi) :=
        ((hf_cont.sub continuous_const).const_mul c).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, smul_eq_mul]
      have hf_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 2 * Real.pi * x₀ := by
        dsimp [x₀]
        field_simp [hpi_pos.ne']
      rw [hf_eq]
      field_simp [hpi_pos.ne']
      ring
    calc χ x₀ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (χ x₀ + c * (f θ - x₀)) := h_lhs.symm
      _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), χ (f θ) :=
        mul_le_mul_of_nonneg_left h_int (by positivity)

/-! ## 2. Pseudoconvex open sets (`IsPseudoconvex`) -/

lemma IsPseudoconvex.isOpen {D : Set (Cn n)} (hD : IsPseudoconvex D) : IsOpen D :=
  hD.1

@[simp]
lemma isPseudoconvex_empty : IsPseudoconvex (∅ : Set (Cn n)) :=
  ⟨isOpen_empty, fun _ => 0, isContinuousPSH_empty _, fun _ => by simp⟩

/-- For a continuous function `u` on `D`, compactness of `{z ∈ D | u z ≤ c}` is equivalent to
boundedness together with `closure {z ∈ D | u z ≤ c} ⊆ D` (relative compactness in `D`). -/
lemma isCompact_sublevel_iff {D : Set (Cn n)} {u : Cn n → ℝ} (hu : ContinuousOn u D) (c : ℝ) :
    IsCompact {z | z ∈ D ∧ u z ≤ c} ↔
      Bornology.IsBounded {z | z ∈ D ∧ u z ≤ c} ∧ closure {z | z ∈ D ∧ u z ≤ c} ⊆ D := by
  let S := {z : Cn n | z ∈ D ∧ u z ≤ c}
  refine ⟨fun hK => ⟨hK.isBounded, ?_⟩, fun ⟨hbdd, hcl⟩ => ?_⟩
  · rw [hK.isClosed.closure_eq]
    exact fun _ hz => hz.1
  · have hclosed : IsClosed S := by
      rw [← closure_subset_iff_isClosed]
      intro z hz
      have hzD : z ∈ D := hcl hz
      refine ⟨hzD, ?_⟩
      obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hz
      have hu_tend : Tendsto (u ∘ seq) atTop (𝓝 (u z)) :=
        (hu z hzD).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hseq_tend, Eventually.of_forall fun k => (hseq_mem k).1⟩)
      exact le_of_tendsto hu_tend (Eventually.of_forall fun k => (hseq_mem k).2)
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

lemma IsPseudoconvex.inter {D₁ D₂ : Set (Cn n)}
    (h₁ : IsPseudoconvex D₁) (h₂ : IsPseudoconvex D₂) :
    IsPseudoconvex (D₁ ∩ D₂) := by
  rcases h₁ with ⟨ho₁, u₁, hu₁, hc₁⟩
  rcases h₂ with ⟨ho₂, u₂, hu₂, hc₂⟩
  refine ⟨ho₁.inter ho₂, fun z => max (u₁ z) (u₂ z),
    (hu₁.mono inter_subset_left).max (hu₂.mono inter_subset_right), fun c => ?_⟩
  have h_eq : {z | z ∈ D₁ ∩ D₂ ∧ max (u₁ z) (u₂ z) ≤ c} =
      {z | z ∈ D₁ ∧ u₁ z ≤ c} ∩ {z | z ∈ D₂ ∧ u₂ z ≤ c} := by
    ext z
    simp
    tauto
  rw [h_eq]
  exact (hc₁ c).inter (hc₂ c)

/-! ## 3. Antisymmetric form extension (`formCoeffExt`, `wedgeSign`) -/

lemma norm_wedgeSign (J : Finset (Fin n)) (j : Fin n) : ‖wedgeSign J j‖ = 1 := by
  simp [wedgeSign]

lemma formCoeffExt_of_mem {q : ℕ} (η : MultiIdx n (q + 1) → ℂ) {j : Fin n}
    {K : MultiIdx n q} (hj : j ∈ K.1) : formCoeffExt η j K = 0 := by
  simp [formCoeffExt, hj]

lemma formCoeffExt_of_notMem {q : ℕ} (η : MultiIdx n (q + 1) → ℂ) {j : Fin n}
    {K : MultiIdx n q} (hj : j ∉ K.1) :
    formCoeffExt η j K =
      wedgeSign K.1 j * η ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩ := by
  simp [formCoeffExt, hj]

lemma norm_formCoeffExt {q : ℕ} (η : MultiIdx n (q + 1) → ℂ) (j : Fin n) (K : MultiIdx n q) :
    ‖formCoeffExt η j K‖ =
      if h : j ∈ K.1 then 0
      else ‖η ⟨insert j K.1, by rw [Finset.card_insert_of_notMem h, K.2]⟩‖ := by
  unfold formCoeffExt
  split_ifs with h
  · simp
  · rw [norm_mul, norm_wedgeSign, one_mul]

/-- Paper (7.3): `∑'_{|K|=q} ∑_{j=1}^n |η_{jK}|² = (q + 1) ∑'_{|I|=q+1} |η_I|²`. -/
theorem sum_norm_sq_formCoeffExt {q : ℕ} (η : MultiIdx n (q + 1) → ℂ) :
    (∑ K : MultiIdx n q, ∑ j : Fin n, ‖formCoeffExt η j K‖ ^ 2) =
      ((q : ℝ) + 1) * ∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2 := by
  let P := {p : MultiIdx n q × Fin n // p.2 ∉ p.1.1}
  let S := {s : MultiIdx n (q + 1) × Fin n // s.2 ∈ s.1.1}
  let e : P ≃ S :=
    { toFun := fun ⟨⟨K, j⟩, hj⟩ =>
        ⟨(⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩, j),
          Finset.mem_insert_self j K.1⟩
      invFun := fun ⟨⟨I, j⟩, hj⟩ =>
        ⟨(I.erase j hj, j), Finset.notMem_erase j I.1⟩
      left_inv := by
        rintro ⟨⟨⟨K, hK⟩, j⟩, hj⟩
        ext <;> simp [MultiIdx.erase, Finset.erase_insert hj]
      right_inv := by
        rintro ⟨⟨⟨I, hI⟩, j⟩, hj⟩
        ext <;> simp [MultiIdx.erase, Finset.insert_erase hj] }
  have h_split_P := (Fintype.sum_subtype_add_sum_subtype
    (fun p : MultiIdx n q × Fin n => p.2 ∈ p.1.1)
    (fun p => ‖formCoeffExt η p.2 p.1‖ ^ 2)).symm
  have h_mem_zero : (∑ p : {p : MultiIdx n q × Fin n // p.2 ∈ p.1.1},
      ‖formCoeffExt η p.1.2 p.1.1‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [formCoeffExt_of_mem η p.2, norm_zero, sq, mul_zero]
  have h_split_S := (Fintype.sum_subtype_add_sum_subtype
    (fun s : MultiIdx n (q + 1) × Fin n => s.2 ∈ s.1.1)
    (fun s => if s.2 ∈ s.1.1 then ‖η s.1‖ ^ 2 else (0 : ℝ))).symm
  have h_notMem_zero : (∑ s : {s : MultiIdx n (q + 1) × Fin n // ¬ s.2 ∈ s.1.1},
      (if s.1.2 ∈ s.1.1.1 then ‖η s.1.1‖ ^ 2 else (0 : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [s.2]
  calc (∑ K : MultiIdx n q, ∑ j : Fin n, ‖formCoeffExt η j K‖ ^ 2)
      = ∑ p : MultiIdx n q × Fin n, ‖formCoeffExt η p.2 p.1‖ ^ 2 :=
        (Fintype.sum_prod_type (fun p : MultiIdx n q × Fin n => ‖formCoeffExt η p.2 p.1‖ ^ 2)).symm
    _ = ∑ p : P, ‖formCoeffExt η p.1.2 p.1.1‖ ^ 2 := by
        rw [h_split_P, h_mem_zero, zero_add]
    _ = ∑ p : P, ‖η (e p).1.1‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ⟨⟨K, j⟩, hj⟩ _ => ?_
        simp [e, norm_formCoeffExt, hj]
    _ = ∑ s : S, ‖η s.1.1‖ ^ 2 := e.sum_comp (fun s : S => ‖η s.1.1‖ ^ 2)
    _ = ∑ s : S, (if s.1.2 ∈ s.1.1.1 then ‖η s.1.1‖ ^ 2 else 0) :=
        Finset.sum_congr rfl fun s _ => by simp [s.2]
    _ = ∑ s : MultiIdx n (q + 1) × Fin n, (if s.2 ∈ s.1.1 then ‖η s.1‖ ^ 2 else 0) := by
        rw [h_split_S, h_notMem_zero, add_zero]
    _ = ∑ I : MultiIdx n (q + 1), ∑ j : Fin n, (if j ∈ I.1 then ‖η I‖ ^ 2 else 0) :=
        Fintype.sum_prod_type _
    _ = ∑ I : MultiIdx n (q + 1), ((q : ℝ) + 1) * ‖η I‖ ^ 2 := by
        refine Finset.sum_congr rfl fun I _ => ?_
        have hfilt : Finset.univ.filter (fun j : Fin n => j ∈ I.1) = I.1 := by
          ext j; simp
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, I.2, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
    _ = ((q : ℝ) + 1) * ∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2 := by
        rw [Finset.mul_sum]

/-! ## 4. Differential operators, integration by parts, and `HessGeOn` -/

lemma fderiv_ofReal_comp (φ : Cn n → ℝ) (x : Cn n) :
    fderiv ℝ (fun y => (φ y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ φ x) := by
  by_cases h : DifferentiableAt ℝ φ x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  · have h' : ¬ DifferentiableAt ℝ (fun y => (φ y : ℂ)) x := by
      intro hc
      have hre : φ = (Complex.reCLM : ℂ →L[ℝ] ℝ) ∘ (fun y => (φ y : ℂ)) := by ext y; simp
      apply h
      rw [hre]
      exact Complex.reCLM.differentiableAt.comp x hc
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h',
      ContinuousLinearMap.comp_zero]

lemma fderiv_star_comp (h : Cn n → ℂ) (x : Cn n) :
    fderiv ℝ (fun y => star (h y)) x =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ h x) := by
  by_cases hd : DifferentiableAt ℝ h x
  · exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  · have hd' : ¬ DifferentiableAt ℝ (fun y => star (h y)) x := by
      intro hc
      have hst : h = ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ → ℂ) ∘ (fun y => star (h y)) := by
        ext y; simp
      apply hd
      rw [hst]
      exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x hc
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd',
      ContinuousLinearMap.comp_zero]

lemma star_dPartial_ofReal (φ : Cn n → ℝ) (j : Fin n) (x : Cn n) :
    star (dPartial j (fun y => (φ y : ℂ)) x) = dbarPartial j (fun y => (φ y : ℂ)) x := by
  unfold dPartial dbarPartial
  rw [fderiv_ofReal_comp]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.star_def, map_mul,
    map_sub, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma dbarPartial_dPartial_ofReal_eq_star_ddbarTest (φ : Cn n → ℝ) (j k : Fin n) (x : Cn n) :
    dbarPartial k (dPartial j (fun y => (φ y : ℂ))) x = star (ddbarTest φ k j x) := by
  let f : Cn n → ℂ := dPartial j (fun y => (φ y : ℂ))
  have hfun : dbarPartial j (fun y => (φ y : ℂ)) = fun y => star (f y) := by
    ext y
    exact (star_dPartial_ofReal φ j y).symm
  change dbarPartial k f x = star (dPartial k (dbarPartial j (fun y => (φ y : ℂ))) x)
  rw [hfun]
  unfold dbarPartial dPartial
  rw [fderiv_star_comp]
  let A : ℂ := fderiv ℝ f x (EuclideanSpace.single k 1)
  let B : ℂ := fderiv ℝ f x (EuclideanSpace.single k Complex.I)
  change (1 / 2 : ℂ) * (A + Complex.I * B) =
    (starRingEnd ℂ) ((1 / 2 : ℂ) * ((starRingEnd ℂ) A - Complex.I * (starRingEnd ℂ) B))
  have hAA : (starRingEnd ℂ) ((starRingEnd ℂ) A) = A := RCLike.conj_conj A
  have hBB : (starRingEnd ℂ) ((starRingEnd ℂ) B) = B := RCLike.conj_conj B
  simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I, hAA, hBB]
  ring

@[simp]
lemma dPartial_const (j : Fin n) (c : ℂ) (x : Cn n) : dPartial j (fun _ => c) x = 0 := by
  simp [dPartial]

@[simp]
lemma dbarPartial_const (j : Fin n) (c : ℂ) (x : Cn n) : dbarPartial j (fun _ => c) x = 0 := by
  simp [dbarPartial]

@[simp]
lemma ddbarTest_const (c : ℝ) (j k : Fin n) (x : Cn n) : ddbarTest (fun _ => c) j k x = 0 := by
  unfold ddbarTest
  have h0 : dbarPartial k (fun _ : Cn n => (c : ℂ)) = fun _ => 0 := by ext y; simp
  rw [h0, dPartial_const]

@[simp]
lemma dFormReal_const (c : ℝ) (z v : Cn n) : dFormReal (fun _ => c) z v = 0 := by
  simp [dFormReal]

@[simp]
lemma leviFormVec_const (c : ℝ) (z v : Cn n) : leviFormVec (fun _ => c) z v = 0 := by
  simp [leviFormVec]

/-- Pointwise induced Hessian `leviFormForm` as a sum over `|K| = q` of vector Levi forms. -/
lemma leviFormForm_eq_sum_leviFormVec {q : ℕ} (φ : Cn n → ℝ) (u : L2Form n (q + 1)) (x : Cn n) :
    leviFormForm φ u x =
      ∑ K : MultiIdx n q, leviFormVec φ x
        (WithLp.toLp 2 (fun j =>
          formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K)) := by
  rfl

private lemma contDiff_fderiv_apply_smooth {g : Cn n → ℂ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (v : Cn n) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => fderiv ℝ g x v) :=
  (hg.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma tsupport_fderiv_apply_subset (g : Cn n → ℂ) (v : Cn n) :
    tsupport (fun x => fderiv ℝ g x v) ⊆ tsupport g := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport g)
  by_contra hnot
  have hzero : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  apply hx
  dsimp only
  rw [hzero.fderiv_eq]
  simp

private lemma contDiff_dPartial_smooth {g : Cn n → ℂ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (j : Fin n) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (dPartial j g) := by
  unfold dPartial
  exact contDiff_const.mul ((contDiff_fderiv_apply_smooth hg _).sub
    (contDiff_const.mul (contDiff_fderiv_apply_smooth hg _)))

private lemma contDiff_dbarPartial_smooth {g : Cn n → ℂ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (j : Fin n) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (dbarPartial j g) := by
  unfold dbarPartial
  exact contDiff_const.mul ((contDiff_fderiv_apply_smooth hg _).add
    (contDiff_const.mul (contDiff_fderiv_apply_smooth hg _)))

private lemma tsupport_dPartial_subset (g : Cn n → ℂ) (j : Fin n) :
    tsupport (dPartial j g) ⊆ tsupport g := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport g)
  by_contra hnot
  have hzero : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  apply hx
  unfold dPartial
  rw [hzero.fderiv_eq]
  simp

private lemma tsupport_dbarPartial_subset (g : Cn n → ℂ) (j : Fin n) :
    tsupport (dbarPartial j g) ⊆ tsupport g := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport g)
  by_contra hnot
  have hzero : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  apply hx
  unfold dbarPartial
  rw [hzero.fderiv_eq]
  simp

private lemma integrable_mul_of_continuousOn_compactSupport {𝕜 : Type*} [RCLike 𝕜]
    {U : Set (Cn n)} (hU : IsOpen U) {F G : Cn n → 𝕜}
    (hF : ContinuousOn F U) (hG : Continuous G) (hG_supp : HasCompactSupport G)
    (hG_tsupp : tsupport G ⊆ U) :
    Integrable (fun x => F x * G x) := by
  have hcont : Continuous (fun x => F x * G x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact (hF.continuousAt (hU.mem_nhds hx)).mul hG.continuousAt
    · have hx_not : x ∉ tsupport G := fun hmem => hx (hG_tsupp hmem)
      have hG0 : G =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_not
      have hFG0 : (fun y => F y * G y) =ᶠ[𝓝 x] 0 :=
        hG0.mono fun y hy => by simp [hy]
      exact continuousAt_const.congr hFG0.symm
  exact hcont.integrable_of_hasCompactSupport hG_supp.mul_left

private lemma contDiffOn_fderiv_apply_of_isOpen {U : Set (Cn n)} (hU : IsOpen U)
    {k : ℕ} {f : Cn n → ℂ} (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f U) (v : Cn n) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => fderiv ℝ f x v) U := by
  have h_within : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => fderivWithin ℝ f U x v) U :=
    (hf.fderivWithin hU.uniqueDiffOn (m := (k : WithTop ℕ∞))
      (by norm_cast)).clm_apply contDiffOn_const
  refine h_within.congr fun x hx => ?_
  rw [fderivWithin_of_isOpen hU hx]

private lemma ibp_fderiv_on {U : Set (Cn n)} (hU : IsOpen U) {f g : Cn n → ℂ}
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hg_supp : HasCompactSupport g) (hg_tsupp : tsupport g ⊆ U) (v : Cn n) :
    (∫ x, f x * fderiv ℝ g x v) = - ∫ x, fderiv ℝ f x v * g x := by
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have hf'_cont : ContinuousOn (fun x => fderiv ℝ f x v) U :=
    (contDiffOn_fderiv_apply_of_isOpen hU (k := 0) (by simpa using hf) v).continuousOn
  have hg'_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => fderiv ℝ g x v) :=
    contDiff_fderiv_apply_smooth hg v
  have hg'_tsupp : tsupport (fun x => fderiv ℝ g x v) ⊆ U :=
    (tsupport_fderiv_apply_subset g v).trans hg_tsupp
  have hg'_supp : HasCompactSupport (fun x => fderiv ℝ g x v) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp
      (subset_tsupport (fun x => fderiv ℝ g x v) |>.trans (tsupport_fderiv_apply_subset g v))
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_mul_of_continuousOn_compactSupport hU hf'_cont hg.continuous hg_supp hg_tsupp)
    (integrable_mul_of_continuousOn_compactSupport hU hf_cont hg'_smooth.continuous hg'_supp hg'_tsupp)
    (integrable_mul_of_continuousOn_compactSupport hU hf_cont hg.continuous hg_supp hg_tsupp)
    (fun x hx => ((hf.contDiffAt (hU.mem_nhds (hg_tsupp hx))).differentiableAt one_ne_zero))
    (fun x _ => (hg.contDiffAt.differentiableAt (by simp)))

private lemma integral_mul_dPartial_on {U : Set (Cn n)} (hU : IsOpen U) {f g : Cn n → ℂ}
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hg_supp : HasCompactSupport g) (hg_tsupp : tsupport g ⊆ U) (j : Fin n) :
    (∫ x, f x * dPartial j g x) = - ∫ x, dPartial j f x * g x := by
  let e₁ : Cn n := EuclideanSpace.single j 1
  let e₂ : Cn n := EuclideanSpace.single j Complex.I
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have hf'₁_cont : ContinuousOn (fun x => fderiv ℝ f x e₁) U :=
    (contDiffOn_fderiv_apply_of_isOpen hU (k := 0) (by simpa using hf) e₁).continuousOn
  have hf'₂_cont : ContinuousOn (fun x => fderiv ℝ f x e₂) U :=
    (contDiffOn_fderiv_apply_of_isOpen hU (k := 0) (by simpa using hf) e₂).continuousOn
  have hg'₁_smooth := contDiff_fderiv_apply_smooth hg e₁
  have hg'₂_smooth := contDiff_fderiv_apply_smooth hg e₂
  have hg'₁_supp : HasCompactSupport (fun x => fderiv ℝ g x e₁) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp
      ((subset_tsupport _).trans (tsupport_fderiv_apply_subset g e₁))
  have hg'₂_supp : HasCompactSupport (fun x => fderiv ℝ g x e₂) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp
      ((subset_tsupport _).trans (tsupport_fderiv_apply_subset g e₂))
  have hi_l1 := integrable_mul_of_continuousOn_compactSupport hU hf_cont hg'₁_smooth.continuous
    hg'₁_supp ((tsupport_fderiv_apply_subset g e₁).trans hg_tsupp)
  have hi_l2 := (integrable_mul_of_continuousOn_compactSupport hU hf_cont hg'₂_smooth.continuous
    hg'₂_supp ((tsupport_fderiv_apply_subset g e₂).trans hg_tsupp)).const_mul Complex.I
  have hi_r1 := integrable_mul_of_continuousOn_compactSupport hU hf'₁_cont hg.continuous
    hg_supp hg_tsupp
  have hi_r2 := (integrable_mul_of_continuousOn_compactSupport hU hf'₂_cont hg.continuous
    hg_supp hg_tsupp).const_mul Complex.I
  have hl_eq : (fun x => f x * dPartial j g x) =
      fun x => (1 / 2 : ℂ) * (f x * fderiv ℝ g x e₁ - Complex.I * (f x * fderiv ℝ g x e₂)) := by
    ext x; unfold dPartial; ring
  have hr_eq : (fun x => dPartial j f x * g x) =
      fun x => (1 / 2 : ℂ) * (fderiv ℝ f x e₁ * g x - Complex.I * (fderiv ℝ f x e₂ * g x)) := by
    ext x; unfold dPartial; ring
  rw [hl_eq, hr_eq, integral_const_mul, integral_const_mul, integral_sub hi_l1 hi_l2,
    integral_sub hi_r1 hi_r2, integral_const_mul, integral_const_mul,
    ibp_fderiv_on hU hf hg hg_supp hg_tsupp e₁,
    ibp_fderiv_on hU hf hg hg_supp hg_tsupp e₂]
  ring

private lemma integral_mul_dbarPartial_on {U : Set (Cn n)} (hU : IsOpen U) {f g : Cn n → ℂ}
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hg_supp : HasCompactSupport g) (hg_tsupp : tsupport g ⊆ U) (j : Fin n) :
    (∫ x, f x * dbarPartial j g x) = - ∫ x, dbarPartial j f x * g x := by
  let e₁ : Cn n := EuclideanSpace.single j 1
  let e₂ : Cn n := EuclideanSpace.single j Complex.I
  have hf_cont : ContinuousOn f U := hf.continuousOn
  have hf'₁_cont : ContinuousOn (fun x => fderiv ℝ f x e₁) U :=
    (contDiffOn_fderiv_apply_of_isOpen hU (k := 0) (by simpa using hf) e₁).continuousOn
  have hf'₂_cont : ContinuousOn (fun x => fderiv ℝ f x e₂) U :=
    (contDiffOn_fderiv_apply_of_isOpen hU (k := 0) (by simpa using hf) e₂).continuousOn
  have hg'₁_smooth := contDiff_fderiv_apply_smooth hg e₁
  have hg'₂_smooth := contDiff_fderiv_apply_smooth hg e₂
  have hg'₁_supp : HasCompactSupport (fun x => fderiv ℝ g x e₁) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp
      ((subset_tsupport _).trans (tsupport_fderiv_apply_subset g e₁))
  have hg'₂_supp : HasCompactSupport (fun x => fderiv ℝ g x e₂) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp
      ((subset_tsupport _).trans (tsupport_fderiv_apply_subset g e₂))
  have hi_l1 := integrable_mul_of_continuousOn_compactSupport hU hf_cont hg'₁_smooth.continuous
    hg'₁_supp ((tsupport_fderiv_apply_subset g e₁).trans hg_tsupp)
  have hi_l2 := (integrable_mul_of_continuousOn_compactSupport hU hf_cont hg'₂_smooth.continuous
    hg'₂_supp ((tsupport_fderiv_apply_subset g e₂).trans hg_tsupp)).const_mul Complex.I
  have hi_r1 := integrable_mul_of_continuousOn_compactSupport hU hf'₁_cont hg.continuous
    hg_supp hg_tsupp
  have hi_r2 := (integrable_mul_of_continuousOn_compactSupport hU hf'₂_cont hg.continuous
    hg_supp hg_tsupp).const_mul Complex.I
  have hl_eq : (fun x => f x * dbarPartial j g x) =
      fun x => (1 / 2 : ℂ) * (f x * fderiv ℝ g x e₁ + Complex.I * (f x * fderiv ℝ g x e₂)) := by
    ext x; unfold dbarPartial; ring
  have hr_eq : (fun x => dbarPartial j f x * g x) =
      fun x => (1 / 2 : ℂ) * (fderiv ℝ f x e₁ * g x + Complex.I * (fderiv ℝ f x e₂ * g x)) := by
    ext x; unfold dbarPartial; ring
  rw [hl_eq, hr_eq, integral_const_mul, integral_const_mul, integral_add hi_l1 hi_l2,
    integral_add hi_r1 hi_r2, integral_const_mul, integral_const_mul,
    ibp_fderiv_on hU hf hg hg_supp hg_tsupp e₁,
    ibp_fderiv_on hU hf hg hg_supp hg_tsupp e₂]
  ring

/-- Twofold integration by parts for `ddbarTest`: for real `φ ∈ C²(U)` and `χ ∈ C_c^∞(U)`,
`∫ φ ∂_j ∂̄_k χ = ∫ star(∂_k ∂̄_j φ) χ`. -/
lemma integral_mul_ddbarTest_of_contDiffOn {U : Set (Cn n)} (hU : IsOpen U) {φ : Cn n → ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) {χ : Cn n → ℝ} (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hsupp : HasCompactSupport χ) (htsupp : tsupport χ ⊆ U) (j k : Fin n) :
    (∫ x, (φ x : ℂ) * ddbarTest χ j k x) = ∫ x, star (ddbarTest φ k j x) * (χ x : ℂ) := by
  let φc : Cn n → ℂ := fun y => (φ y : ℂ)
  let χc : Cn n → ℂ := fun y => (χ y : ℂ)
  have hφc : ContDiffOn ℝ 2 φc U := hφ.continuousLinearMap_comp Complex.ofRealCLM
  have hφc_1 : ContDiffOn ℝ 1 φc U := hφc.of_le one_le_two
  have hχc : ContDiff ℝ (∞ : WithTop ℕ∞) χc :=
    (Complex.ofRealCLM.contDiff (n := (∞ : WithTop ℕ∞))).comp hχ
  have hχc_tsupp : tsupport χc = tsupport χ := by
    unfold tsupport
    congr 1
    ext x
    simp [χc]
  have hχc_supp : HasCompactSupport χc :=
    HasCompactSupport.of_support_subset_isCompact hsupp
      (Subset.trans (subset_tsupport χc) hχc_tsupp.le)
  have hdbar_χ : ContDiff ℝ (∞ : WithTop ℕ∞) (dbarPartial k χc) :=
    contDiff_dbarPartial_smooth hχc k
  have hdbar_tsupp : tsupport (dbarPartial k χc) ⊆ U :=
    Subset.trans (tsupport_dbarPartial_subset χc k) (hχc_tsupp.symm ▸ htsupp)
  have hdbar_supp : HasCompactSupport (dbarPartial k χc) :=
    HasCompactSupport.of_support_subset_isCompact hχc_supp
      (Subset.trans (subset_tsupport _) (tsupport_dbarPartial_subset χc k))
  have hd_φc : ContDiffOn ℝ 1 (dPartial j φc) U := by
    unfold dPartial
    exact contDiffOn_const.mul ((contDiffOn_fderiv_apply_of_isOpen hU (k := 1) hφc _).sub
      (contDiffOn_const.mul (contDiffOn_fderiv_apply_of_isOpen hU (k := 1) hφc _)))
  calc (∫ x, (φ x : ℂ) * ddbarTest χ j k x)
      = ∫ x, φc x * dPartial j (dbarPartial k χc) x := rfl
    _ = - ∫ x, dPartial j φc x * dbarPartial k χc x :=
      integral_mul_dPartial_on hU hφc_1 hdbar_χ hdbar_supp hdbar_tsupp j
    _ = - (- ∫ x, dbarPartial k (dPartial j φc) x * χc x) := by
      rw [integral_mul_dbarPartial_on hU hd_φc hχc hχc_supp (hχc_tsupp.symm ▸ htsupp) k]
    _ = ∫ x, star (ddbarTest φ k j x) * (χ x : ℂ) := by
      rw [neg_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [φc, χc]
      rw [dbarPartial_dPartial_ofReal_eq_star_ddbarTest]

/-- For `φ ∈ C²(U)` (`U` open) and `χ ∈ C_c^∞(U)`, the distributional pairing `hessPairing φ χ η`
equals the classical integral of `χ` against the induced complex Hessian of `φ`. -/
theorem hessPairing_eq_of_contDiffOn {U : Set (Cn n)} (hU : IsOpen U) {φ : Cn n → ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) {χ : Cn n → ℝ} (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hsupp : HasCompactSupport χ) (htsupp : tsupport χ ⊆ U)
    {q : ℕ} (η : MultiIdx n (q + 1) → ℂ) :
    hessPairing (q := q) φ χ η =
      ∫ x, χ x * (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
        ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re := by
  let φc : Cn n → ℂ := fun y => (φ y : ℂ)
  let χc : Cn n → ℂ := fun y => (χ y : ℂ)
  have hφc : ContDiffOn ℝ 2 φc U := hφ.continuousLinearMap_comp Complex.ofRealCLM
  have hχc : ContDiff ℝ (∞ : WithTop ℕ∞) χc :=
    (Complex.ofRealCLM.contDiff (n := (∞ : WithTop ℕ∞))).comp hχ
  have hχc_tsupp : tsupport χc = tsupport χ := by
    unfold tsupport; congr 1; ext x; simp [χc]
  have hχc_supp : HasCompactSupport χc :=
    HasCompactSupport.of_support_subset_isCompact hsupp
      (Subset.trans (subset_tsupport χc) hχc_tsupp.le)
  -- Integrability of each `(K, j, k)` term on both sides
  have hint_lhs : ∀ (K : MultiIdx n q) (j k : Fin n),
      Integrable (fun x : Cn n => φ x * (ddbarTest χ j k x * formCoeffExt η j K *
        star (formCoeffExt η k K)).re) volume := by
    intro K j k
    have hdd_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (ddbarTest χ j k) :=
      contDiff_dPartial_smooth (contDiff_dbarPartial_smooth hχc k) j
    have hdd_tsupp : tsupport (ddbarTest χ j k) ⊆ tsupport χ :=
      Subset.trans (tsupport_dPartial_subset _ j)
        (Subset.trans (tsupport_dbarPartial_subset χc k) hχc_tsupp.le)
    have hdd_supp : HasCompactSupport (ddbarTest χ j k) :=
      HasCompactSupport.of_support_subset_isCompact hsupp (Subset.trans (subset_tsupport _) hdd_tsupp)
    let G : Cn n → ℝ := fun x =>
      (ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re
    have hG_cont : Continuous G :=
      Complex.continuous_re.comp ((hdd_smooth.continuous.mul continuous_const).mul continuous_const)
    have hG_tsupp : tsupport G ⊆ tsupport (ddbarTest χ j k) := by
      refine closure_minimal (fun x hx => subset_tsupport _ fun h0 => hx ?_) (isClosed_tsupport _)
      simp [G, h0]
    have hG_supp : HasCompactSupport G :=
      HasCompactSupport.of_support_subset_isCompact hdd_supp (Subset.trans (subset_tsupport _) hG_tsupp)
    exact integrable_mul_of_continuousOn_compactSupport hU hφ.continuousOn hG_cont hG_supp
      (Subset.trans hG_tsupp (Subset.trans hdd_tsupp htsupp))
  have hdd_φ_cont : ∀ j k : Fin n, ContinuousOn (ddbarTest φ j k) U := by
    intro j k
    have hdbar_φ : ContDiffOn ℝ 1 (dbarPartial k φc) U := by
      unfold dbarPartial
      exact contDiffOn_const.mul ((contDiffOn_fderiv_apply_of_isOpen hU (k := 1) hφc _).add
        (contDiffOn_const.mul (contDiffOn_fderiv_apply_of_isOpen hU (k := 1) hφc _)))
    unfold ddbarTest dPartial
    exact (contDiffOn_const.mul ((contDiffOn_fderiv_apply_of_isOpen hU (k := 0)
      (by simpa using hdbar_φ) _).sub (contDiffOn_const.mul
        (contDiffOn_fderiv_apply_of_isOpen hU (k := 0) (by simpa using hdbar_φ) _)))).continuousOn
  have hint_rhs : ∀ (K : MultiIdx n q) (j k : Fin n),
      Integrable (fun x : Cn n => (ddbarTest φ j k x * formCoeffExt η j K *
        star (formCoeffExt η k K)).re * χ x) volume := by
    intro K j k
    have hF_cont : ContinuousOn (fun x =>
        (ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) U :=
      Complex.continuous_re.comp_continuousOn
        (((hdd_φ_cont j k).mul continuousOn_const).mul continuousOn_const)
    exact integrable_mul_of_continuousOn_compactSupport hU hF_cont hχ.continuous hsupp htsupp
  have hterm : ∀ (K : MultiIdx n q) (j k : Fin n),
      (∫ x, φ x * (ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) =
        ∫ x, χ x * (ddbarTest φ k j x * formCoeffExt η k K * star (formCoeffExt η j K)).re := by
    intro K j k
    let c : ℂ := formCoeffExt η j K * star (formCoeffExt η k K)
    have h_ibp := integral_mul_ddbarTest_of_contDiffOn hU hφ hχ hsupp htsupp j k
    have hc_mul := congr_arg (· * c) h_ibp
    rw [← integral_mul_const, ← integral_mul_const] at hc_mul
    have hre := congr_arg RCLike.re hc_mul
    have hdd_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (ddbarTest χ j k) :=
      contDiff_dPartial_smooth (contDiff_dbarPartial_smooth hχc k) j
    have hdd_tsupp : tsupport (ddbarTest χ j k) ⊆ tsupport χ :=
      Subset.trans (tsupport_dPartial_subset _ j)
        (Subset.trans (tsupport_dbarPartial_subset χc k) hχc_tsupp.le)
    have hdd_supp : HasCompactSupport (ddbarTest χ j k) :=
      HasCompactSupport.of_support_subset_isCompact hsupp (Subset.trans (subset_tsupport _) hdd_tsupp)
    have hint_c_lhs : Integrable (fun x : Cn n => ((φ x : ℂ) * ddbarTest χ j k x) * c) volume :=
      (integrable_mul_of_continuousOn_compactSupport hU hφc.continuousOn hdd_smooth.continuous
        hdd_supp (Subset.trans hdd_tsupp htsupp)).mul_const c
    have hint_c_rhs : Integrable (fun x : Cn n => (star (ddbarTest φ k j x) * (χ x : ℂ)) * c) volume :=
      ((integrable_mul_of_continuousOn_compactSupport hU
        (continuous_star.comp_continuousOn (hdd_φ_cont k j))
        hχc.continuous hχc_supp (hχc_tsupp.symm ▸ htsupp))).mul_const c
    have ofReal_mul_re : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re :=
      fun r z => by simp [Complex.mul_re]
    rw [← integral_re hint_c_lhs, ← integral_re hint_c_rhs] at hre
    change (∫ x, (((φ x : ℂ) * ddbarTest χ j k x) * c).re) =
      ∫ x, ((star (ddbarTest φ k j x) * (χ x : ℂ)) * c).re at hre
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans
      (hre.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)))
    · simp only [c, mul_assoc, ofReal_mul_re]
    · dsimp only
      have hstar : (((star (ddbarTest φ k j x) * (χ x : ℂ)) * c)).re =
          (star ((star (ddbarTest φ k j x) * (χ x : ℂ)) * c)).re := by simp
      rw [hstar]
      have hchi_star : star (χ x : ℂ) = (χ x : ℂ) := by simp
      simp only [c, star_mul, star_star, hchi_star]
      have hcomm :
          (formCoeffExt η k K * star (formCoeffExt η j K)) * ((χ x : ℂ) * ddbarTest φ k j x) =
            (χ x : ℂ) * (ddbarTest φ k j x * formCoeffExt η k K * star (formCoeffExt η j K)) := by
        ring
      rw [hcomm, ofReal_mul_re]
  unfold hessPairing
  have hlhs_sum : (fun x => φ x * (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) =
      fun x => ∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
        φ x * (ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re := by
    ext x
    simp only [Complex.re_sum, Finset.mul_sum]
  have hrhs_sum : (fun x => χ x * (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) =
      fun x => ∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
        χ x * (ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re := by
    ext x
    simp only [Complex.re_sum, Finset.mul_sum]
  rw [hlhs_sum, hrhs_sum]
  rw [integral_finsetSum _ fun K _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => hint_lhs K j k]
  rw [integral_finsetSum _ fun K _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => by simpa [mul_comm] using hint_rhs K j k]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint_lhs K j k]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    by simpa [mul_comm] using hint_rhs K j k]
  calc ∑ j : Fin n, ∫ x, ∑ k : Fin n,
        φ x * (ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re
      = ∑ j : Fin n, ∑ k : Fin n,
          ∫ x, φ x * (ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact integral_finsetSum _ fun k _ => hint_lhs K j k
    _ = ∑ j : Fin n, ∑ k : Fin n,
          ∫ x, χ x * (ddbarTest φ k j x * formCoeffExt η k K * star (formCoeffExt η j K)).re := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hterm K j k
    _ = ∑ k : Fin n, ∑ j : Fin n,
          ∫ x, χ x * (ddbarTest φ k j x * formCoeffExt η k K * star (formCoeffExt η j K)).re :=
        Finset.sum_comm
    _ = ∑ j : Fin n, ∫ x, ∑ k : Fin n,
          χ x * (ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (integral_finsetSum _ fun k _ => by simpa [mul_comm] using hint_rhs K j k).symm

/-- `hessPairing` against a constant function `c` vanishes for every test function `χ ∈ C_c^∞`. -/
lemma hessPairing_const (c : ℝ) {χ : Cn n → ℝ} (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hsupp : HasCompactSupport χ) {q : ℕ} (η : MultiIdx n (q + 1) → ℂ) :
    hessPairing (q := q) (fun _ => c) χ η = 0 := by
  rw [hessPairing_eq_of_contDiffOn isOpen_univ contDiffOn_const hχ hsupp (subset_univ _) η]
  simp

/-- Pointwise lower bound on the `C²` induced complex Hessian implies distributional `HessGeOn`. -/
theorem hessGeOn_of_contDiffOn {q : ℕ} {U : Set (Cn n)} (hU : IsOpen U) {φ a : Cn n → ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) (ha : ContinuousOn a U)
    (hbound : ∀ x ∈ U, ∀ η : MultiIdx n (q + 1) → ℂ,
      a x * (∑ I, ‖η I‖ ^ 2) ≤
        (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
          ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) :
    HessGeOn (q := q) U φ a := by
  intro η χ hχ hsupp htsupp hχ_nonneg
  rw [hessPairing_eq_of_contDiffOn hU hφ hχ hsupp htsupp η]
  have hint_l : Integrable (fun x => a x * χ x * (∑ I, ‖η I‖ ^ 2)) := by
    have h_eq : (fun x => a x * χ x * (∑ I, ‖η I‖ ^ 2)) =
        fun x => a x * (χ x * (∑ I, ‖η I‖ ^ 2)) := by ext x; ring
    rw [h_eq]
    have hG_supp : HasCompactSupport (fun x => χ x * (∑ I, ‖η I‖ ^ 2)) := hsupp.mul_right
    have hG_tsupp : tsupport (fun x => χ x * (∑ I, ‖η I‖ ^ 2)) ⊆ U :=
      Subset.trans tsupport_mul_subset_left htsupp
    exact integrable_mul_of_continuousOn_compactSupport hU ha
      (hχ.continuous.mul continuous_const) hG_supp hG_tsupp
  have φc_c2 : ContDiffOn ℝ 2 (fun y => (φ y : ℂ)) U :=
    hφ.continuousLinearMap_comp Complex.ofRealCLM
  have hdd_cont : ∀ j k : Fin n, ContinuousOn (ddbarTest φ j k) U := by
    intro j k
    have hdbar_φ : ContDiffOn ℝ 1 (dbarPartial k (fun y => (φ y : ℂ))) U := by
      unfold dbarPartial
      exact contDiffOn_const.mul ((contDiffOn_fderiv_apply_of_isOpen hU (k := 1) φc_c2 _).add
        (contDiffOn_const.mul (contDiffOn_fderiv_apply_of_isOpen hU (k := 1) φc_c2 _)))
    unfold ddbarTest dPartial
    exact (contDiffOn_const.mul ((contDiffOn_fderiv_apply_of_isOpen hU (k := 0)
      (by simpa using hdbar_φ) _).sub (contDiffOn_const.mul
        (contDiffOn_fderiv_apply_of_isOpen hU (k := 0) (by simpa using hdbar_φ) _)))).continuousOn
  have hF_cont : ContinuousOn (fun x => (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) U :=
    Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum _ fun K _ =>
      continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ =>
        ((hdd_cont j k).mul continuousOn_const).mul continuousOn_const)
  have hint_r : Integrable (fun x => χ x * (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) := by
    simpa [mul_comm] using
      integrable_mul_of_continuousOn_compactSupport hU hF_cont hχ.continuous hsupp htsupp
  refine integral_mono hint_l hint_r fun x => ?_
  by_cases hx : x ∈ tsupport χ
  · have hxU : x ∈ U := htsupp hx
    have hle := mul_le_mul_of_nonneg_left (hbound x hxU η) (hχ_nonneg x)
    linarith
  · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hχ0]

/-- A directional Levi lower bound `leviFormVec φ x v ≥ a x * ‖v‖²` for `φ ∈ C²(U)` implies
`HessGeOn (q := q) U φ (fun x => ((q : ℝ) + 1) * a x)`. -/
theorem hessGeOn_of_leviFormVec_ge {q : ℕ} {U : Set (Cn n)} (hU : IsOpen U) {φ a : Cn n → ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) (ha : ContinuousOn a U)
    (hlevi : ∀ x ∈ U, ∀ v : Cn n, a x * ‖v‖ ^ 2 ≤ leviFormVec φ x v) :
    HessGeOn (q := q) U φ (fun x => ((q : ℝ) + 1) * a x) := by
  refine hessGeOn_of_contDiffOn hU hφ (continuousOn_const.mul ha) fun x hx η => ?_
  have hsum : (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re =
      ∑ K : MultiIdx n q, leviFormVec φ x (WithLp.toLp 2 (fun j => formCoeffExt η j K)) := by
    simp only [Complex.re_sum, leviFormVec]
  rw [hsum]
  calc ((q : ℝ) + 1) * a x * ∑ I, ‖η I‖ ^ 2
      = a x * (((q : ℝ) + 1) * ∑ I, ‖η I‖ ^ 2) := by ring
    _ = a x * ∑ K : MultiIdx n q, ∑ j : Fin n, ‖formCoeffExt η j K‖ ^ 2 := by
        rw [sum_norm_sq_formCoeffExt]
    _ = ∑ K : MultiIdx n q, a x * ‖(WithLp.toLp 2 (fun j => formCoeffExt η j K) : Cn n)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [EuclideanSpace.norm_sq_eq]
    _ ≤ ∑ K : MultiIdx n q, leviFormVec φ x (WithLp.toLp 2 (fun j => formCoeffExt η j K)) :=
        Finset.sum_le_sum fun K _ => hlevi x hx _

@[simp]
lemma hessGeOn_empty {q : ℕ} (lam a : Cn n → ℝ) : HessGeOn (q := q) (∅ : Set (Cn n)) lam a := by
  intro η χ _ _ htsupp _
  have hχ0 : ∀ x, χ x = 0 := fun x =>
    image_eq_zero_of_notMem_tsupport fun hx => (htsupp hx).elim
  have hχ_eq : χ = fun _ => 0 := funext hχ0
  subst hχ_eq
  simp [hessPairing, ddbarTest_const]

lemma HessGeOn.mono_set {q : ℕ} {U₁ U₂ : Set (Cn n)} {lam a : Cn n → ℝ}
    (hsub : U₁ ⊆ U₂) (h : HessGeOn (q := q) U₂ lam a) : HessGeOn (q := q) U₁ lam a :=
  fun η χ hχ hsupp htsupp hnonneg => h η χ hχ hsupp (Subset.trans htsupp hsub) hnonneg

lemma HessGeOn.const_mul_of_nonneg {q : ℕ} {U : Set (Cn n)} {lam a : Cn n → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h : HessGeOn (q := q) U lam a) :
    HessGeOn (q := q) U (fun x => c * lam x) (fun x => c * a x) := by
  intro η χ hχ hsupp htsupp hnonneg
  unfold hessPairing
  have hl : (fun x => c * a x * χ x * ∑ I, ‖η I‖ ^ 2) =
      fun x => c * (a x * χ x * ∑ I, ‖η I‖ ^ 2) := by ext x; ring
  have hr : (fun x => c * lam x * (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) =
      fun x => c * (lam x * (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) := by ext x; ring
  rw [hl, hr, integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h η χ hχ hsupp htsupp hnonneg) hc

private lemma integrable_mul_compact_of_locallyIntegrableOn {U : Set (Cn n)} {f G : Cn n → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hG : Continuous G) (hG_supp : HasCompactSupport G)
    (hG_tsupp : tsupport G ⊆ U) :
    Integrable (fun x => f x * G x) volume :=
  (integrableOn_iff_integrable_of_support_subset
    (Subset.trans (Function.support_mul_subset_right f G) (subset_tsupport G))).mp
    ((hf.integrableOn_compact_subset hG_tsupp hG_supp).mul_continuousOn hG.continuousOn hG_supp)

/-- Any `L^∞(U)` function on a measurable set `U ⊆ ℂⁿ` is locally integrable on `U`. -/
lemma locallyIntegrableOn_of_memLp_top {U : Set (Cn n)} (_hU : MeasurableSet U) {lam : Cn n → ℝ}
    (hlam : MemLp lam ⊤ (volume.restrict U)) : LocallyIntegrableOn lam U volume := by
  intro x _
  let B : Set (Cn n) := Metric.closedBall x 1
  have hB_comp : IsCompact B := isCompact_closedBall x 1
  have hBU_fin : volume (B ∩ U) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt hB_comp.measure_lt_top
  have : IsFiniteMeasure ((volume.restrict U).restrict B) := by
    rw [Measure.restrict_restrict hB_comp.measurableSet]
    exact ⟨by simpa [Measure.restrict_apply_univ] using hBU_fin⟩
  have h_int_B : Integrable lam ((volume.restrict U).restrict B) :=
    (hlam.restrict B).integrable le_top
  refine ⟨B ∩ U, (by rw [Set.inter_comm]; exact inter_mem_nhdsWithin U (Metric.closedBall_mem_nhds x zero_lt_one)), ?_⟩
  rwa [IntegrableOn, ← Measure.restrict_restrict hB_comp.measurableSet]

/-- Lower-bound monotonicity of `HessGeOn` under local integrability of the lower bounds. -/
lemma HessGeOn.mono_rhs {q : ℕ} {U : Set (Cn n)} {lam a₁ a₂ : Cn n → ℝ}
    (ha₁ : LocallyIntegrableOn a₁ U volume) (ha₂ : LocallyIntegrableOn a₂ U volume)
    (hle : ∀ x ∈ U, a₁ x ≤ a₂ x) (h : HessGeOn (q := q) U lam a₂) :
    HessGeOn (q := q) U lam a₁ := by
  intro η χ hχ hsupp htsupp hnonneg
  refine le_trans ?_ (h η χ hχ hsupp htsupp hnonneg)
  have hG_cont : Continuous (fun x => χ x * ∑ I, ‖η I‖ ^ 2) :=
    hχ.continuous.mul continuous_const
  have hG_tsupp : tsupport (fun x => χ x * ∑ I, ‖η I‖ ^ 2) ⊆ U :=
    Subset.trans tsupport_mul_subset_left htsupp
  have hG_supp : HasCompactSupport (fun x => χ x * ∑ I, ‖η I‖ ^ 2) := hsupp.mul_right
  have hi₁ : Integrable (fun x => a₁ x * χ x * ∑ I, ‖η I‖ ^ 2) volume := by
    simpa [mul_assoc] using
      integrable_mul_compact_of_locallyIntegrableOn ha₁ hG_cont hG_supp hG_tsupp
  have hi₂ : Integrable (fun x => a₂ x * χ x * ∑ I, ‖η I‖ ^ 2) volume := by
    simpa [mul_assoc] using
      integrable_mul_compact_of_locallyIntegrableOn ha₂ hG_cont hG_supp hG_tsupp
  refine integral_mono hi₁ hi₂ fun x => ?_
  by_cases hx : x ∈ tsupport χ
  · have h_eta : 0 ≤ ∑ I, ‖η I‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hle x (htsupp hx)) (hnonneg x)) h_eta
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma locallyIntegrableOn_const (U : Set (Cn n)) (c : ℝ) :
    LocallyIntegrableOn (fun _ => c) U volume := by
  intro x _
  refine ⟨Metric.closedBall x 1,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x zero_lt_one), ?_⟩
  exact continuousOn_const.integrableOn_compact (isCompact_closedBall x 1)

private lemma tsupport_hessKernel_subset {q : ℕ} (χ : Cn n → ℝ) (η : MultiIdx n (q + 1) → ℂ) :
    tsupport (fun x => (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) ⊆ tsupport χ := by
  have hχc_tsupp : tsupport (fun y => (χ y : ℂ)) = tsupport χ := by
    unfold tsupport; congr 1; ext x; simp
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport χ)
  by_contra hnot
  have hdd0 : ∀ j k : Fin n, ddbarTest χ j k x = 0 := fun j k =>
    image_eq_zero_of_notMem_tsupport fun hmem => hnot <|
      hχc_tsupp ▸ tsupport_dbarPartial_subset _ k (tsupport_dPartial_subset _ j hmem)
  apply hx
  simp [hdd0]

/-- `HessGeOn` depends only on the values of `lam` and `a` a.e. on measurable `U`. -/
lemma HessGeOn.congr_ae {q : ℕ} {U : Set (Cn n)} (hU : MeasurableSet U)
    {lam₁ lam₂ a₁ a₂ : Cn n → ℝ}
    (hlam : lam₁ =ᵐ[volume.restrict U] lam₂) (ha : a₁ =ᵐ[volume.restrict U] a₂)
    (h : HessGeOn (q := q) U lam₁ a₁) :
    HessGeOn (q := q) U lam₂ a₂ := by
  intro η χ hχ hsupp htsupp hnonneg
  have hl_eq : ∫ x, a₂ x * χ x * (∑ I, ‖η I‖ ^ 2) = ∫ x, a₁ x * χ x * (∑ I, ‖η I‖ ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hU).mp ha] with x hx
    by_cases hmem : x ∈ tsupport χ
    · rw [hx (htsupp hmem)]
    · simp [image_eq_zero_of_notMem_tsupport hmem]
  have hr_eq : hessPairing (q := q) lam₂ χ η = hessPairing (q := q) lam₁ χ η := by
    unfold hessPairing
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hU).mp hlam] with x hx
    by_cases hmem : x ∈ tsupport χ
    · rw [hx (htsupp hmem)]
    · have hH0 := image_eq_zero_of_notMem_tsupport
        (fun hH => hmem (tsupport_hessKernel_subset χ η hH))
      rw [hH0, mul_zero, mul_zero]
  rw [hl_eq, hr_eq]
  exact h η χ hχ hsupp htsupp hnonneg

/-- Additivity of `hessPairing` for weights locally integrable on `U` when `tsupport χ ⊆ U`. -/
lemma hessPairing_add {q : ℕ} {U : Set (Cn n)} {lam₁ lam₂ : Cn n → ℝ}
    (hlam₁ : LocallyIntegrableOn lam₁ U volume) (hlam₂ : LocallyIntegrableOn lam₂ U volume)
    {χ : Cn n → ℝ} (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hsupp : HasCompactSupport χ) (htsupp : tsupport χ ⊆ U)
    (η : MultiIdx n (q + 1) → ℂ) :
    hessPairing (q := q) (fun x => lam₁ x + lam₂ x) χ η =
      hessPairing (q := q) lam₁ χ η + hessPairing (q := q) lam₂ χ η := by
  let H : Cn n → ℝ := fun x =>
    (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re
  have hχc : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => (χ y : ℂ)) :=
    (Complex.ofRealCLM.contDiff (n := (∞ : WithTop ℕ∞))).comp hχ
  have hH_cont : Continuous H :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun K _ =>
      continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        (((contDiff_dPartial_smooth (contDiff_dbarPartial_smooth hχc k) j).continuous.mul
          continuous_const).mul continuous_const))
  have hH_tsupp : tsupport H ⊆ tsupport χ := tsupport_hessKernel_subset χ η
  have hH_supp : HasCompactSupport H :=
    HasCompactSupport.of_support_subset_isCompact hsupp (Subset.trans (subset_tsupport H) hH_tsupp)
  have hil₁ : Integrable (fun x => lam₁ x * H x) volume :=
    integrable_mul_compact_of_locallyIntegrableOn hlam₁ hH_cont hH_supp (Subset.trans hH_tsupp htsupp)
  have hil₂ : Integrable (fun x => lam₂ x * H x) volume :=
    integrable_mul_compact_of_locallyIntegrableOn hlam₂ hH_cont hH_supp (Subset.trans hH_tsupp htsupp)
  unfold hessPairing
  change (∫ x, (lam₁ x + lam₂ x) * H x) = (∫ x, lam₁ x * H x) + ∫ x, lam₂ x * H x
  have h_eq : (fun x => (lam₁ x + lam₂ x) * H x) = fun x => lam₁ x * H x + lam₂ x * H x := by
    ext x; ring
  rw [h_eq, integral_add hil₁ hil₂]

/-- Additivity of `HessGeOn` under local integrability of weights and lower bounds. -/
lemma HessGeOn.add {q : ℕ} {U : Set (Cn n)} {lam₁ lam₂ a₁ a₂ : Cn n → ℝ}
    (hlam₁ : LocallyIntegrableOn lam₁ U volume) (hlam₂ : LocallyIntegrableOn lam₂ U volume)
    (ha₁ : LocallyIntegrableOn a₁ U volume) (ha₂ : LocallyIntegrableOn a₂ U volume)
    (h₁ : HessGeOn (q := q) U lam₁ a₁) (h₂ : HessGeOn (q := q) U lam₂ a₂) :
    HessGeOn (q := q) U (fun x => lam₁ x + lam₂ x) (fun x => a₁ x + a₂ x) := by
  intro η χ hχ hsupp htsupp hnonneg
  have hG_cont : Continuous (fun x => χ x * ∑ I, ‖η I‖ ^ 2) :=
    hχ.continuous.mul continuous_const
  have hG_tsupp : tsupport (fun x => χ x * ∑ I, ‖η I‖ ^ 2) ⊆ U :=
    Subset.trans tsupport_mul_subset_left htsupp
  have hG_supp : HasCompactSupport (fun x => χ x * ∑ I, ‖η I‖ ^ 2) := hsupp.mul_right
  have hia₁ : Integrable (fun x => a₁ x * χ x * ∑ I, ‖η I‖ ^ 2) volume := by
    simpa [mul_assoc] using
      integrable_mul_compact_of_locallyIntegrableOn ha₁ hG_cont hG_supp hG_tsupp
  have hia₂ : Integrable (fun x => a₂ x * χ x * ∑ I, ‖η I‖ ^ 2) volume := by
    simpa [mul_assoc] using
      integrable_mul_compact_of_locallyIntegrableOn ha₂ hG_cont hG_supp hG_tsupp
  have hl_eq : (fun x => (a₁ x + a₂ x) * χ x * ∑ I, ‖η I‖ ^ 2) =
      fun x => a₁ x * χ x * ∑ I, ‖η I‖ ^ 2 + a₂ x * χ x * ∑ I, ‖η I‖ ^ 2 := by ext x; ring
  rw [hl_eq, integral_add hia₁ hia₂, hessPairing_add hlam₁ hlam₂ hχ hsupp htsupp η]
  exact add_le_add (h₁ η χ hχ hsupp htsupp hnonneg) (h₂ η χ hχ hsupp htsupp hnonneg)

/-- Adding a constant `c` to a locally integrable weight `lam` leaves `hessPairing` unchanged. -/
lemma hessPairing_add_const {q : ℕ} {U : Set (Cn n)} {lam : Cn n → ℝ}
    (hlam : LocallyIntegrableOn lam U volume) (c : ℝ) {χ : Cn n → ℝ}
    (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (hsupp : HasCompactSupport χ)
    (htsupp : tsupport χ ⊆ U) (η : MultiIdx n (q + 1) → ℂ) :
    hessPairing (q := q) (fun x => lam x + c) χ η = hessPairing (q := q) lam χ η := by
  rw [hessPairing_add hlam (locallyIntegrableOn_const U c) hχ hsupp htsupp η,
    hessPairing_const c hχ hsupp η, add_zero]

/-- Adding a constant `c` to a locally integrable weight `lam` leaves `HessGeOn` unchanged
(used in Theorem 9.1 when subtracting `essInf`). -/
lemma HessGeOn.add_const {q : ℕ} {U : Set (Cn n)} {lam a : Cn n → ℝ}
    (hlam : LocallyIntegrableOn lam U volume) (c : ℝ) (h : HessGeOn (q := q) U lam a) :
    HessGeOn (q := q) U (fun x => lam x + c) a := by
  intro η χ hχ hsupp htsupp hnonneg
  rw [hessPairing_add_const hlam c hχ hsupp htsupp η]
  exact h η χ hχ hsupp htsupp hnonneg

/-! ## 5. Essential oscillation (`essOsc`) -/

lemma essOsc_congr_ae {D : Set (Cn n)} {lam₁ lam₂ : Cn n → ℝ}
    (h : lam₁ =ᵐ[volume.restrict D] lam₂) :
    essOsc D lam₁ = essOsc D lam₂ := by
  unfold essOsc
  rw [essSup_congr_ae h, essInf_congr_ae h]

lemma essOsc_of_measure_zero {D : Set (Cn n)} (hD : volume.restrict D = 0) (lam : Cn n → ℝ) :
    essOsc D lam = 0 := by
  have hsup : essSup lam (0 : Measure (Cn n)) = 0 := by
    simp [essSup, Filter.limsup_eq]
  have hinf : essInf lam (0 : Measure (Cn n)) = 0 := by
    simp [essInf, Filter.liminf_eq]
  simp [essOsc, hD, hsup, hinf]

@[simp]
lemma essOsc_empty (lam : Cn n → ℝ) : essOsc (∅ : Set (Cn n)) lam = 0 :=
  essOsc_of_measure_zero Measure.restrict_empty lam

@[simp]
lemma essOsc_const (D : Set (Cn n)) (c : ℝ) : essOsc D (fun _ => c) = 0 := by
  by_cases hμ : volume.restrict D = 0
  · exact essOsc_of_measure_zero hμ _
  · simp [essOsc, essSup_const c hμ, essInf_const c hμ]

private lemma isBoundedUnder_of_memLp_top {μ : Measure (Cn n)} {lam : Cn n → ℝ}
    (hlam : MemLp lam ⊤ μ) :
    IsBoundedUnder (· ≤ ·) (ae μ) lam ∧ IsBoundedUnder (· ≥ ·) (ae μ) lam := by
  have hlt : eLpNormEssSup lam μ < ⊤ := by
    simpa only [eLpNorm_exponent_top] using hlam.eLpNorm_lt_top
  let M : ℝ := (eLpNormEssSup lam μ).toReal
  have hae : ∀ᵐ x ∂μ, |lam x| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := lam) (μ := μ)] with x hx
    have h1 : (‖lam x‖₊ : ℝ≥0∞) ≤ eLpNormEssSup lam μ := by simpa [enorm] using hx
    have h2 : (‖lam x‖₊ : ℝ) ≤ M := ENNReal.toReal_mono hlt.ne h1
    simpa [Real.norm_eq_abs] using h2
  exact ⟨⟨M, hae.mono fun _ hx => (abs_le.mp hx).2⟩,
    ⟨-M, hae.mono fun _ hx => (abs_le.mp hx).1⟩⟩

lemma essInf_le_ae_and_ae_le_essSup {μ : Measure (Cn n)} {lam : Cn n → ℝ}
    (hlam : MemLp lam ⊤ μ) :
    ∀ᵐ x ∂μ, essInf lam μ ≤ lam x ∧ lam x ≤ essSup lam μ := by
  rcases isBoundedUnder_of_memLp_top hlam with ⟨hbdd_up, hbdd_low⟩
  exact (ae_essInf_le hbdd_low).and (ae_le_essSup hbdd_up)

theorem essOsc_nonneg {D : Set (Cn n)} {lam : Cn n → ℝ}
    (hlam : MemLp lam ⊤ (volume.restrict D)) : 0 ≤ essOsc D lam := by
  by_cases hμ : volume.restrict D = 0
  · rw [essOsc_of_measure_zero hμ]
  · have : (ae (volume.restrict D)).NeBot := ae_neBot.mpr hμ
    obtain ⟨x, h1, h2⟩ := (essInf_le_ae_and_ae_le_essSup hlam).exists
    unfold essOsc
    linarith

theorem essOsc_le_of_ae_Icc {D : Set (Cn n)} {lam : Cn n → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h_ae : ∀ᵐ x ∂volume.restrict D, a ≤ lam x ∧ lam x ≤ b) :
    essOsc D lam ≤ b - a := by
  by_cases hμ : volume.restrict D = 0
  · rw [essOsc_of_measure_zero hμ]
    exact sub_nonneg.mpr hab
  · have : (ae (volume.restrict D)).NeBot := ae_neBot.mpr hμ
    have hbdd_up : IsBoundedUnder (· ≤ ·) (ae (volume.restrict D)) lam :=
      ⟨b, h_ae.mono fun _ hx => hx.2⟩
    have hbdd_low : IsBoundedUnder (· ≥ ·) (ae (volume.restrict D)) lam :=
      ⟨a, h_ae.mono fun _ hx => hx.1⟩
    have hsup : essSup lam (volume.restrict D) ≤ b :=
      essSup_le_of_ae_le b (h_ae.mono fun _ hx => hx.2) hbdd_low.isCobounded_le
    have hinf : a ≤ essInf lam (volume.restrict D) :=
      le_essInf_of_ae_le a (h_ae.mono fun _ hx => hx.1) hbdd_up.isCobounded_ge
    unfold essOsc
    linarith

theorem essOsc_add_const {D : Set (Cn n)} {lam : Cn n → ℝ}
    (hlam : MemLp lam ⊤ (volume.restrict D)) (c : ℝ) :
    essOsc D (fun x => lam x + c) = essOsc D lam := by
  let μ := volume.restrict D
  by_cases hμ : μ = 0
  · rw [essOsc_of_measure_zero hμ, essOsc_of_measure_zero hμ]
  have : (ae μ).NeBot := ae_neBot.mpr hμ
  have hlam_c : MemLp (fun x => lam x + c) ⊤ μ := hlam.add (memLp_top_const c)
  rcases isBoundedUnder_of_memLp_top hlam with ⟨hbdd_up, hbdd_low⟩
  rcases isBoundedUnder_of_memLp_top hlam_c with ⟨hbdd_up_c, hbdd_low_c⟩
  have hae := essInf_le_ae_and_ae_le_essSup hlam
  have hae_c := essInf_le_ae_and_ae_le_essSup hlam_c
  have hsup : essSup (fun x => lam x + c) μ = essSup lam μ + c := by
    apply le_antisymm
    · exact essSup_le_of_ae_le _ (hae.mono fun _ hx => by linarith [hx.2])
        hbdd_low_c.isCobounded_le
    · have hle : essSup lam μ ≤ essSup (fun x => lam x + c) μ - c :=
        essSup_le_of_ae_le _ (hae_c.mono fun _ hx => by linarith [hx.2])
          hbdd_low.isCobounded_le
      linarith
  have hinf : essInf (fun x => lam x + c) μ = essInf lam μ + c := by
    apply le_antisymm
    · have hle : essInf (fun x => lam x + c) μ - c ≤ essInf lam μ :=
        le_essInf_of_ae_le _ (hae_c.mono fun _ hx => by linarith [hx.1])
          hbdd_up.isCobounded_ge
      linarith
    · exact le_essInf_of_ae_le _ (hae.mono fun _ hx => by linarith [hx.1])
        hbdd_up_c.isCobounded_ge
  unfold essOsc
  change essSup (fun x => lam x + c) μ - essInf (fun x => lam x + c) μ =
    essSup lam μ - essInf lam μ
  linarith

theorem essOsc_const_mul_of_nonneg {D : Set (Cn n)} {lam : Cn n → ℝ}
    (hlam : MemLp lam ⊤ (volume.restrict D)) {c : ℝ} (hc : 0 ≤ c) :
    essOsc D (fun x => c * lam x) = c * essOsc D lam := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [essOsc_const]
  let μ := volume.restrict D
  by_cases hμ : μ = 0
  · rw [essOsc_of_measure_zero hμ, essOsc_of_measure_zero hμ, mul_zero]
  have : (ae μ).NeBot := ae_neBot.mpr hμ
  have hlam_c : MemLp (fun x => c * lam x) ⊤ μ := hlam.const_mul c
  rcases isBoundedUnder_of_memLp_top hlam with ⟨hbdd_up, hbdd_low⟩
  rcases isBoundedUnder_of_memLp_top hlam_c with ⟨hbdd_up_c, hbdd_low_c⟩
  have hae := essInf_le_ae_and_ae_le_essSup hlam
  have hae_c := essInf_le_ae_and_ae_le_essSup hlam_c
  have hsup : essSup (fun x => c * lam x) μ = c * essSup lam μ := by
    apply le_antisymm
    · exact essSup_le_of_ae_le _ (hae.mono fun _ hx => mul_le_mul_of_nonneg_left hx.2 hc)
        hbdd_low_c.isCobounded_le
    · have hle : essSup lam μ ≤ c⁻¹ * essSup (fun x => c * lam x) μ :=
        essSup_le_of_ae_le _ (hae_c.mono fun x hx => by
          have := mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hc)
          rwa [inv_mul_cancel_left₀ hc_pos.ne'] at this) hbdd_low.isCobounded_le
      have := mul_le_mul_of_nonneg_left hle hc
      rwa [mul_inv_cancel_left₀ hc_pos.ne'] at this
  have hinf : essInf (fun x => c * lam x) μ = c * essInf lam μ := by
    apply le_antisymm
    · have hle : c⁻¹ * essInf (fun x => c * lam x) μ ≤ essInf lam μ :=
        le_essInf_of_ae_le _ (hae_c.mono fun x hx => by
          have := mul_le_mul_of_nonneg_left hx.1 (inv_nonneg.mpr hc)
          rwa [inv_mul_cancel_left₀ hc_pos.ne'] at this) hbdd_up.isCobounded_ge
      have := mul_le_mul_of_nonneg_left hle hc
      rwa [mul_inv_cancel_left₀ hc_pos.ne'] at this
    · exact le_essInf_of_ae_le _ (hae.mono fun _ hx => mul_le_mul_of_nonneg_left hx.1 hc)
        hbdd_up_c.isCobounded_ge
  unfold essOsc
  change essSup (fun x => c * lam x) μ - essInf (fun x => c * lam x) μ =
    c * (essSup lam μ - essInf lam μ)
  linarith

/-! ## 6. Sanity examples: `z ↦ ‖z‖ ^ 2` and `Metric.ball (0 : Cn n) 1` -/

/-- Exact circle average of `‖a + e^{iθ} b‖²` on `[0, 2π]`: equals `‖a‖² + ‖b‖²`. -/
theorem circleAverage_norm_sq (a b : Cn n) :
    (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖a + Complex.exp ((θ : ℂ) * Complex.I) • b‖ ^ 2) =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  let w : ℂ := ⟪a, b⟫_ℂ
  have h_expand : ∀ θ : ℝ,
      ‖a + Complex.exp ((θ : ℂ) * Complex.I) • b‖ ^ 2 =
        (‖a‖ ^ 2 + ‖b‖ ^ 2) + (2 * w.re * Real.cos θ - 2 * w.im * Real.sin θ) := by
    intro θ
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hnsq := norm_add_sq_real a (ζ • b)
    have hzb : ‖ζ • b‖ ^ 2 = ‖b‖ ^ 2 := by rw [norm_smul, hζ_norm, one_mul]
    have hinner : @inner ℝ (Cn n) _ a (ζ • b) = w.re * Real.cos θ - w.im * Real.sin θ := by
      change (⟪a, ζ • b⟫_ℂ).re = _
      rw [inner_smul_right]
      have hζ_trig : ζ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I :=
        Complex.exp_ofReal_mul_I θ
      rw [hζ_trig]
      simp only [w, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    linarith
  simp_rw [h_expand]
  have hi_const : IntervalIntegrable (fun _ : ℝ => ‖a‖ ^ 2 + ‖b‖ ^ 2) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hi_cos : IntervalIntegrable (fun θ : ℝ => 2 * w.re * Real.cos θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.const_mul _).intervalIntegrable _ _
  have hi_sin : IntervalIntegrable (fun θ : ℝ => 2 * w.im * Real.sin θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.const_mul _).intervalIntegrable _ _
  have hcos_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => Real.hasDerivAt_sin θ)
      (Real.continuous_cos.intervalIntegrable _ _), Real.sin_two_pi, Real.sin_zero, sub_self]
  have hsin_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 := by
    have hneg : ∫ θ in (0 : ℝ)..(2 * Real.pi), -Real.sin θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => Real.hasDerivAt_cos θ)
        (Real.continuous_sin.neg.intervalIntegrable _ _),
        Real.cos_two_pi, Real.cos_zero, sub_self]
    rwa [intervalIntegral.integral_neg, neg_eq_zero] at hneg
  rw [intervalIntegral.integral_add hi_const (hi_cos.sub hi_sin),
    intervalIntegral.integral_sub hi_cos hi_sin,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hcos_int, hsin_int, mul_zero, mul_zero, sub_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- `z ↦ ‖z‖ ^ 2` is continuous plurisubharmonic on `ℂⁿ`. -/
theorem isContinuousPSH_norm_sq_univ : IsContinuousPSH (Set.univ : Set (Cn n)) (fun z => ‖z‖ ^ 2) := by
  refine ⟨(continuous_norm.pow 2).continuousOn, fun a b _ => ?_⟩
  rw [circleAverage_norm_sq]
  linarith [sq_nonneg ‖b‖]

/-- `z ↦ ‖z‖ ^ 2` is continuous plurisubharmonic on every subset `D ⊆ ℂⁿ`. -/
theorem isContinuousPSH_norm_sq (D : Set (Cn n)) : IsContinuousPSH D (fun z => ‖z‖ ^ 2) :=
  isContinuousPSH_norm_sq_univ.mono (subset_univ D)

lemma dPartial_norm_sq (j : Fin n) (x : Cn n) :
    dPartial j (fun y : Cn n => ((‖y‖ ^ 2 : ℝ) : ℂ)) x = star (x.ofLp j) := by
  unfold dPartial
  rw [fderiv_ofReal_comp (fun y : Cn n => ‖y‖ ^ 2) x, fderiv_norm_sq_apply x]
  simp only [ContinuousLinearMap.comp_apply, two_smul, add_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply]
  have h1 : @inner ℝ (Cn n) _ x (EuclideanSpace.single j (1 : ℂ)) = (x.ofLp j).re := by
    change (⟪x, EuclideanSpace.single j (1 : ℂ)⟫_ℂ).re = _
    simp [EuclideanSpace.inner_single_right]
  have h2 : @inner ℝ (Cn n) _ x (EuclideanSpace.single j Complex.I) = (x.ofLp j).im := by
    change (⟪x, EuclideanSpace.single j Complex.I⟫_ℂ).re = _
    simp [EuclideanSpace.inner_single_right, Complex.mul_re]
  rw [h1, h2]
  apply Complex.ext <;> simp <;> ring

lemma dbarPartial_norm_sq (k : Fin n) (x : Cn n) :
    dbarPartial k (fun y : Cn n => ((‖y‖ ^ 2 : ℝ) : ℂ)) x = x.ofLp k := by
  rw [← star_dPartial_ofReal (fun y : Cn n => ‖y‖ ^ 2) k x, dPartial_norm_sq, star_star]

/-- Complex Hessian entries of `z ↦ ‖z‖ ^ 2`: `∂²(‖z‖²)/∂z_j∂z̄_k = δ_{jk}`. -/
theorem ddbarTest_norm_sq (j k : Fin n) (x : Cn n) :
    ddbarTest (fun z : Cn n => ‖z‖ ^ 2) j k x = if j = k then 1 else 0 := by
  unfold ddbarTest
  have h_inner : dbarPartial k (fun y : Cn n => ((‖y‖ ^ 2 : ℝ) : ℂ)) = fun y => y.ofLp k := by
    ext y
    exact dbarPartial_norm_sq k y
  rw [h_inner]
  let L : Cn n →L[ℝ] ℂ := (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ
  have hL : (fun y : Cn n => y.ofLp k) = L := rfl
  unfold dPartial
  rw [hL, L.fderiv]
  have hL_apply : ∀ v : Cn n, L v = v.ofLp k := fun _ => rfl
  simp only [hL_apply, EuclideanSpace.single, PiLp.single_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Complex.I_mul_I]
    norm_num
  · have hkj : k ≠ j := Ne.symm hjk
    simp [hjk, hkj]

/-- `(1,0)`-differential of `z ↦ ‖z‖ ^ 2`: `∂(‖z‖²)(z)(v) = ⟪z, v⟫_ℂ`. -/
theorem dFormReal_norm_sq (z v : Cn n) :
    dFormReal (fun w : Cn n => ‖w‖ ^ 2) z v = ⟪z, v⟫_ℂ := by
  unfold dFormReal
  simp_rw [dPartial_norm_sq]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.inner_apply, Complex.star_def]
  ring

/-- Levi form of `z ↦ ‖z‖ ^ 2`: `ℒ^{‖·‖²}(z; v) = ‖v‖²`. -/
theorem leviFormVec_norm_sq (z v : Cn n) :
    leviFormVec (fun w : Cn n => ‖w‖ ^ 2) z v = ‖v‖ ^ 2 := by
  unfold leviFormVec
  simp_rw [ddbarTest_norm_sq]
  have hsum : (∑ j : Fin n, ∑ k : Fin n,
      ((if j = k then (1 : ℂ) else 0) * v.ofLp j * star (v.ofLp k)).re) =
      ∑ j : Fin n, ‖v.ofLp j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    · intro k _ hkj
      simp [Ne.symm hkj]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [hsum, EuclideanSpace.norm_sq_eq]

/-- Self-bounded gradient inequality for `z ↦ ‖z‖ ^ 2` (used in Lemma 8.1):
`‖∂(‖z‖²)(z)(v)‖² ≤ ‖z‖² ℒ^{‖·‖²}(z; v)`. -/
theorem norm_dFormReal_norm_sq_le (z v : Cn n) :
    ‖dFormReal (fun w : Cn n => ‖w‖ ^ 2) z v‖ ^ 2 ≤
      ‖z‖ ^ 2 * leviFormVec (fun w : Cn n => ‖w‖ ^ 2) z v := by
  rw [dFormReal_norm_sq, leviFormVec_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm z v) 2

/-- Pointwise induced Hessian of `z ↦ ‖z‖ ^ 2` on `(0, q+1)`-forms (Paper, Lemma 8.1):
`ℒ^{‖·‖²}_{q+1}(u)(x) = (q + 1) |u(x)|²`. -/
theorem leviFormForm_norm_sq {q : ℕ} (u : L2Form n (q + 1)) (x : Cn n) :
    leviFormForm (fun z : Cn n => ‖z‖ ^ 2) u x =
      ((q : ℝ) + 1) * ∑ I : MultiIdx n (q + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2 := by
  rw [leviFormForm_eq_sum_leviFormVec]
  simp_rw [leviFormVec_norm_sq]
  have hnorm : ∀ K : MultiIdx n q,
      ‖(WithLp.toLp 2 (fun j =>
        formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K) : Cn n)‖ ^ 2 =
        ∑ j : Fin n, ‖formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K‖ ^ 2 := by
    intro K
    rw [EuclideanSpace.norm_sq_eq]
  simp_rw [hnorm]
  exact sum_norm_sq_formCoeffExt _

/-- Distributional pairing of `z ↦ ‖z‖ ^ 2` against `χ ∈ C_c^∞(ℂⁿ)`. -/
theorem hessPairing_norm_sq {q : ℕ} {χ : Cn n → ℝ} (hχ : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (hsupp : HasCompactSupport χ) (η : MultiIdx n (q + 1) → ℂ) :
    hessPairing (q := q) (fun z : Cn n => ‖z‖ ^ 2) χ η =
      ∫ x, ((q : ℝ) + 1) * χ x * (∑ I, ‖η I‖ ^ 2) := by
  rw [hessPairing_eq_of_contDiffOn isOpen_univ (contDiff_norm_sq ℝ).contDiffOn hχ hsupp
    (subset_univ _) η]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hsum : (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest (fun z : Cn n => ‖z‖ ^ 2) j k x * formCoeffExt η j K *
        star (formCoeffExt η k K)).re =
      ((q : ℝ) + 1) * ∑ I, ‖η I‖ ^ 2 := by
    calc (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
          ddbarTest (fun z : Cn n => ‖z‖ ^ 2) j k x * formCoeffExt η j K *
            star (formCoeffExt η k K)).re
        = ∑ K : MultiIdx n q, leviFormVec (fun z : Cn n => ‖z‖ ^ 2) x
            (WithLp.toLp 2 (fun j => formCoeffExt η j K)) := by
          simp only [Complex.re_sum, leviFormVec]
      _ = ∑ K : MultiIdx n q, ∑ j : Fin n, ‖formCoeffExt η j K‖ ^ 2 := by
          simp_rw [leviFormVec_norm_sq, EuclideanSpace.norm_sq_eq]
      _ = ((q : ℝ) + 1) * ∑ I, ‖η I‖ ^ 2 := sum_norm_sq_formCoeffExt η
  dsimp only
  rw [hsum]
  ring

/-- `z ↦ ‖z‖ ^ 2` satisfies `H^{[q+1]}_{‖·‖²} ≥ (q + 1) · Id` in distributions on every `U ⊆ ℂⁿ`. -/
theorem hessGeOn_norm_sq {q : ℕ} (U : Set (Cn n)) :
    HessGeOn (q := q) U (fun z : Cn n => ‖z‖ ^ 2) (fun _ => (q : ℝ) + 1) := by
  refine HessGeOn.mono_set (subset_univ U) ?_
  intro η χ hχ hsupp _ _
  rw [hessPairing_norm_sq hχ hsupp η]

/-- `ℂⁿ` itself is pseudoconvex, exhausted by `z ↦ ‖z‖ ^ 2`. -/
theorem isPseudoconvex_univ (n : ℕ) : IsPseudoconvex (Set.univ : Set (Cn n)) := by
  refine ⟨isOpen_univ, fun z => ‖z‖ ^ 2, isContinuousPSH_norm_sq_univ, fun c => ?_⟩
  by_cases hc : c < 0
  · have h_empty : {z : Cn n | z ∈ Set.univ ∧ ‖z‖ ^ 2 ≤ c} = ∅ := by
      ext z
      simp only [mem_univ, true_and, Set.mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      exact hc.trans_le (sq_nonneg ‖z‖)
    rw [h_empty]
    exact isCompact_empty
  · push Not at hc
    have h_ball : {z : Cn n | z ∈ Set.univ ∧ ‖z‖ ^ 2 ≤ c} =
        Metric.closedBall (0 : Cn n) (Real.sqrt c) := by
      ext z
      simp only [mem_univ, true_and, Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun h => Real.le_sqrt_of_sq_le h, fun h => by
        calc ‖z‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) h 2
          _ = c := Real.sq_sqrt hc⟩
    rw [h_ball]
    exact isCompact_closedBall 0 (Real.sqrt c)

/-- `t ↦ (1 - t)⁻¹` is convex on `(-∞, 1)`. -/
private lemma convexOn_inv_one_sub : ConvexOn ℝ (Set.Iio (1 : ℝ)) (fun t => (1 - t)⁻¹) := by
  refine ⟨convex_Iio 1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [mem_Iio] at hx hy
  simp only [smul_eq_mul]
  let X : ℝ := 1 - x
  let Y : ℝ := 1 - y
  have hX : 0 < X := sub_pos.mpr hx
  have hY : 0 < Y := sub_pos.mpr hy
  have hcomb : 1 - (a * x + b * y) = a * X + b * Y := by
    calc 1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
      _ = a * X + b * Y := by dsimp [X, Y]; ring
  have hXY_pos : 0 < a * X + b * Y := by
    have : 0 < a ∨ 0 < b := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · right; linarith
      · left; exact ha'
    rcases this with ha' | hb'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hX) (mul_nonneg hb hY.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hX.le) (mul_pos hb' hY)
  rw [hcomb, inv_le_iff_one_le_mul₀ hXY_pos]
  have h_diff : (a * X + b * Y) * (a * X⁻¹ + b * Y⁻¹) - 1 =
      a * b * (X - Y) ^ 2 / (X * Y) := by
    have h_alg : (a * X + b * Y) * (a * Y + b * X) - (a + b) ^ 2 * (X * Y) =
        a * b * (X - Y) ^ 2 := by ring
    rw [hab, one_pow, one_mul] at h_alg
    field_simp [hX.ne', hY.ne']
    linarith
  have h_nonneg : 0 ≤ a * b * (X - Y) ^ 2 / (X * Y) :=
    div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (mul_pos hX hY).le
  linarith

/-- `z ↦ (1 - ‖z‖ ^ 2)⁻¹` is a continuous plurisubharmonic function on the unit ball `B(0, 1)`. -/
theorem isContinuousPSH_inv_one_sub_norm_sq_ball (n : ℕ) :
    IsContinuousPSH (Metric.ball (0 : Cn n) 1) (fun z => (1 - ‖z‖ ^ 2)⁻¹) := by
  refine (isContinuousPSH_norm_sq (Metric.ball (0 : Cn n) 1)).convex_mono_comp
    (convex_Iio (1 : ℝ)) ?_ ?_ convexOn_inv_one_sub ?_
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (sq_lt_one_iff₀ (norm_nonneg z)).mpr hz
  · exact (continuousOn_const.sub continuousOn_id).inv₀ fun t ht => sub_ne_zero.mpr (ne_of_gt ht)
  · intro x hx y hy hxy
    exact inv_anti₀ (sub_pos.mpr hy) (sub_le_sub_left hxy 1)

/-- **Sanity theorem**: The unit ball `Metric.ball (0 : Cn n) 1` is pseudoconvex in the sense of
`IsPseudoconvex` (for all `n : ℕ`), exhausted by `z ↦ (1 - ‖z‖ ^ 2)⁻¹`. -/
theorem ball_isPseudoconvex (n : ℕ) : IsPseudoconvex (Metric.ball (0 : Cn n) 1) := by
  refine ⟨Metric.isOpen_ball, fun z => (1 - ‖z‖ ^ 2)⁻¹,
    isContinuousPSH_inv_one_sub_norm_sq_ball n, fun c => ?_⟩
  by_cases hc : c < 1
  · have h_empty : {z : Cn n | z ∈ Metric.ball 0 1 ∧ (1 - ‖z‖ ^ 2)⁻¹ ≤ c} = ∅ := by
      ext z
      simp only [Metric.mem_ball, dist_zero_right, Set.mem_setOf_eq, mem_empty_iff_false, iff_false,
        not_and, not_le]
      intro hz
      have hsub_pos : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg z)).mpr hz)
      have hsub_le : 1 - ‖z‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖z‖]
      have hge1 : 1 ≤ (1 - ‖z‖ ^ 2)⁻¹ := one_le_inv₀ hsub_pos |>.mpr hsub_le
      exact hc.trans_le hge1
    rw [h_empty]
    exact isCompact_empty
  · push Not at hc
    have hc_pos : 0 < c := zero_lt_one.trans_le hc
    have hrad_nonneg : 0 ≤ 1 - c⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hc)
    have hrad_lt_one : Real.sqrt (1 - c⁻¹) < 1 := by
      by_contra hge
      push Not at hge
      have h1 : (1 : ℝ) ^ 2 ≤ (Real.sqrt (1 - c⁻¹)) ^ 2 :=
        pow_le_pow_left₀ zero_le_one hge 2
      rw [Real.sq_sqrt hrad_nonneg] at h1
      linarith [inv_pos.mpr hc_pos]
    have h_eq : {z : Cn n | z ∈ Metric.ball 0 1 ∧ (1 - ‖z‖ ^ 2)⁻¹ ≤ c} =
        Metric.closedBall (0 : Cn n) (Real.sqrt (1 - c⁻¹)) := by
      ext z
      simp only [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hz, hle⟩
        have hsub_pos : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg z)).mpr hz)
        have h1 : c⁻¹ ≤ 1 - ‖z‖ ^ 2 := (inv_le_comm₀ hsub_pos hc_pos).mp hle
        exact Real.le_sqrt_of_sq_le (by linarith)
      · intro hz
        have hsq : ‖z‖ ^ 2 ≤ 1 - c⁻¹ := by
          calc ‖z‖ ^ 2 ≤ (Real.sqrt (1 - c⁻¹)) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
            _ = 1 - c⁻¹ := Real.sq_sqrt hrad_nonneg
        have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt hz hrad_lt_one
        have hsub_pos : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg z)).mpr hz_lt)
        refine ⟨hz_lt, ?_⟩
        exact (inv_le_comm₀ hsub_pos hc_pos).mpr (by linarith)
    rw [h_eq]
    exact isCompact_closedBall 0 (Real.sqrt (1 - c⁻¹))

end CConvexGromov
