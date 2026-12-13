-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Port.SmoothCutoff
import CConvexGromov.Paper.S18.Lem_18_27_33

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.35 (K2.5(a),(e), `lem:K2-cutoffs`): existence and choice of cut-offs

Lemma 18.27.35. Clause (b) produces the bundle
`K2Cutoffs S p r χ` (`Nonempty`) and states the consequences of 35(b) for **every** bundle
`Ξ`, so that a node taking `(Ξ : K2Cutoffs S p r χ)` as a hypothesis can cite them for its `Ξ`.
`χ̌ = k2ChiY S χ`, `B̃ = k2BallY S p r`, `K₂ = tsupport Ξ.χ₂`.
Besides the consequences listed in 35(b), clause (b) records the ones of §2.1 that later nodes use
literally: `K₀ ⊆ K₁ ⊆ K₂`, the cut-offs are real (`star (Ξ.χᵢ y) = Ξ.χᵢ y`), and
`‖Ξ.χ₁ y‖, ‖Ξ.χ₂ y‖, ‖1 − Ξ.χ₂ y‖ ≤ 1`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg
open scoped ContDiff

variable {n : ℕ}

/-- 35(a): smooth Urysohn function between a compact set and an open set, equal to `1` on an open
neighbourhood of the compact set (two applications of `exists_compact_between`). -/
theorem k35_urysohn {K U : Set (Cn n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ θ : Cn n → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ y, 0 ≤ θ y ∧ θ y ≤ 1) ∧ ∃ V : Set (Cn n), IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, θ y = 1 := by
  obtain ⟨L₂, hL₂c, hKL₂, hL₂U⟩ := exists_compact_between hK hU hKU
  obtain ⟨L₁, hL₁c, hKL₁, hL₁L₂⟩ := exists_compact_between hK isOpen_interior hKL₂
  obtain ⟨θ, hθ, hrange, hsupp, h1⟩ := CConvexGromov.Port.smoothCutoff
    (isOpen_interior (s := L₂)) hL₁c.isClosed hL₁L₂
  have hts : tsupport θ ⊆ L₂ :=
    closure_minimal (hsupp.le.trans interior_subset) hL₂c.isClosed
  refine ⟨θ, hθ, hL₂c.of_isClosed_subset (isClosed_tsupport θ) hts, hts.trans hL₂U,
    fun y => hrange ⟨y, rfl⟩, interior L₁, isOpen_interior, hKL₁,
    fun y hy => h1 y (interior_subset hy)⟩

/-- A real-valued smooth compactly supported function, viewed as complex-valued. -/
theorem k35_ofReal {θ : Cn n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) :
    ContDiff ℝ ∞ (fun y => (θ y : ℂ)) ∧ HasCompactSupport (fun y => (θ y : ℂ)) ∧
      tsupport (fun y => (θ y : ℂ)) = tsupport θ := by
  have hsupp : Function.support (fun y => (θ y : ℂ)) = Function.support θ := by
    ext y; simp
  refine ⟨Complex.ofRealCLM.contDiff.comp hθ, hc.comp_left Complex.ofReal_zero, ?_⟩
  rw [tsupport, hsupp, tsupport]

/-- 35(b), existence of the bundle: (a) with `U = B̃`, for `K = tsupport χ̌`, then `K = tsupport χ₁`. -/
theorem k35_nonempty (S : ShearData n) (p : Cn n) (r : ℝ) (χ : Cn n → ℂ)
    (hχ : IsTestFn (Metric.ball p r) χ) : Nonempty (K2Cutoffs S p r χ) := by
  have hT : IsTestFn (k2BallY S p r) (k2ChiY S χ) := S.k2sh_isTestFn_comp_shear_symm hχ
  have hB : IsOpen (k2BallY S p r) := S.shear.isOpenMap _ Metric.isOpen_ball
  obtain ⟨θ₁, h1s, h1c, h1t, h1u, V₁, hV₁o, hV₁, h1one⟩ := k35_urysohn hT.2.1.isCompact hB hT.2.2
  obtain ⟨θ₂, h2s, h2c, h2t, h2u, V₂, hV₂o, hV₂, h2one⟩ := k35_urysohn h1c.isCompact hB h1t
  obtain ⟨h1s', h1c', h1t'⟩ := k35_ofReal h1s h1c
  obtain ⟨h2s', h2c', h2t'⟩ := k35_ofReal h2s h2c
  exact ⟨{ χ₁ := fun y => (θ₁ y : ℂ),
            χ₂ := fun y => (θ₂ y : ℂ),
            smooth₁ := h1s',
            smooth₂ := h2s',
            compact₁ := h1c',
            compact₂ := h2c',
            mem_unit₁ := fun y => ⟨θ₁ y, (h1u y).1, (h1u y).2, rfl⟩,
            mem_unit₂ := fun y => ⟨θ₂ y, (h2u y).1, (h2u y).2, rfl⟩,
            tsupport₁ := h1t' ▸ h1t,
            tsupport₂ := h2t' ▸ h2t,
            one₁ := ⟨V₁, hV₁o, hV₁, fun y hy => by simp [h1one y hy]⟩,
            one₂ := ⟨V₂, hV₂o, h1t' ▸ hV₂, fun y hy => by simp [h2one y hy]⟩ }⟩

/-- If `g = 1` on a neighbourhood of `tsupport f`, then `f g = f`. -/
theorem k35_mul_eq_of_one {f g : Cn n → ℂ} {V : Set (Cn n)} (hV : tsupport f ⊆ V)
    (hg : ∀ y ∈ V, g y = 1) (y : Cn n) : f y * g y = f y := by
  by_cases hy : f y = 0
  · rw [hy, zero_mul]
  · rw [hg y (hV (subset_tsupport f (Function.mem_support.mpr hy))), mul_one]

/-- If `g = 1` on a set containing `tsupport f`, then `tsupport f ⊆ tsupport g`. -/
theorem k35_tsupport_subset {f g : Cn n → ℂ} {V : Set (Cn n)} (hV : tsupport f ⊆ V)
    (hg : ∀ y ∈ V, g y = 1) : tsupport f ⊆ tsupport g := by
  intro y hy
  apply subset_tsupport g
  rw [Function.mem_support, hg y (hV hy)]
  exact one_ne_zero

/-- A function with values in `[0,1] ⊆ ℝ ⊆ ℂ` is real. -/
theorem k35_star_eq {f : Cn n → ℂ} (hf : ∀ y, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ f y = t) (y : Cn n) :
    star (f y) = f y := by
  obtain ⟨t, -, -, ht⟩ := hf y
  rw [ht, Complex.star_def, Complex.conj_ofReal]

/-- A value in `[0,1] ⊆ ℝ ⊆ ℂ` has `‖a‖ ≤ 1` and `‖1 − a‖ ≤ 1`. -/
theorem k35_norm_le {a : ℂ} (ha : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a = t) : ‖a‖ ≤ 1 ∧ ‖1 - a‖ ≤ 1 := by
  obtain ⟨t, h0, h1, rfl⟩ := ha
  have hsub : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, Complex.norm_of_nonneg h0, Complex.norm_of_nonneg (by linarith)]
  constructor <;> linarith

/-- Node 18.27.35: smooth Urysohn cut-offs, and the cut-off bundle `χ₁, χ₂` for `χ̌ = χ ∘ Φ⁻¹` with its
algebraic and regularity consequences. -/
theorem lem_18_27_35 {n : ℕ} (S : ShearData n) (p : Cn n) (r : ℝ) :
    -- (a)
    (∀ K U : Set (Cn n), IsCompact K → IsOpen U → K ⊆ U →
      ∃ θ : Cn n → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
        (∀ y, 0 ≤ θ y ∧ θ y ≤ 1) ∧ ∃ V : Set (Cn n), IsOpen V ∧ K ⊆ V ∧ ∀ y ∈ V, θ y = 1) ∧
    -- (b)
    (∀ χ : Cn n → ℂ, IsTestFn (Metric.ball p r) χ →
      (ContDiff ℝ ∞ (k2ChiY S χ) ∧ HasCompactSupport (k2ChiY S χ) ∧
        tsupport (k2ChiY S χ) = S.shear '' tsupport χ ∧
        tsupport (k2ChiY S χ) ⊆ k2BallY S p r) ∧
      Nonempty (K2Cutoffs S p r χ) ∧
      ∀ Ξ : K2Cutoffs S p r χ,
        (∀ y, k2ChiY S χ y * Ξ.χ₁ y = k2ChiY S χ y) ∧
        (∀ y, Ξ.χ₁ y * Ξ.χ₂ y = Ξ.χ₁ y) ∧
        (∀ y, (1 - Ξ.χ₂ y) * Ξ.χ₁ y = 0) ∧
        (∀ (k : Fin n) (y : Cn n), dbarY S k (k2ChiY S χ) y * Ξ.χ₁ y = dbarY S k (k2ChiY S χ) y) ∧
        (∀ (k : Fin n) (y : Cn n), dbarY S k Ξ.χ₁ y * Ξ.χ₂ y = dbarY S k Ξ.χ₁ y) ∧
        (IsTanCoeff S.e (k2ChiY S χ) ∧ IsTanCoeff S.e Ξ.χ₁ ∧ IsTanCoeff S.e Ξ.χ₂ ∧
          IsTanCoeff S.e (fun y => 1 - Ξ.χ₂ y) ∧
          IsTanCoeff S.e (fun y => star (k2ChiY S χ y)) ∧
          IsTanCoeff S.e (fun y => star (Ξ.χ₁ y)) ∧ IsTanCoeff S.e (fun y => star (Ξ.χ₂ y)) ∧
          IsTanCoeff S.e (fun y => star (1 - Ξ.χ₂ y))) ∧
        (∀ k : Fin n,
          IsTanCoeff S.e (dbarY S k (k2ChiY S χ)) ∧ IsTanCoeff S.e (dbarY S k Ξ.χ₁) ∧
          IsTanCoeff S.e (dbarY S k Ξ.χ₂) ∧
          IsTanCoeff S.e (fun y => star (dbarY S k (k2ChiY S χ) y)) ∧
          IsTanCoeff S.e (fun y => star (dbarY S k Ξ.χ₁ y)) ∧
          IsTanCoeff S.e (fun y => star (dbarY S k Ξ.χ₂ y))) ∧
        (IsCompact (S.shear.symm '' tsupport Ξ.χ₂) ∧
          S.shear.symm '' tsupport Ξ.χ₂ ⊆ Metric.ball p r) ∧
        (tsupport (k2ChiY S χ) ⊆ tsupport Ξ.χ₁ ∧ tsupport Ξ.χ₁ ⊆ tsupport Ξ.χ₂) ∧
        (∀ y, star (Ξ.χ₁ y) = Ξ.χ₁ y) ∧ (∀ y, star (Ξ.χ₂ y) = Ξ.χ₂ y) ∧
        (∀ y, ‖Ξ.χ₁ y‖ ≤ 1 ∧ ‖Ξ.χ₂ y‖ ≤ 1 ∧ ‖1 - Ξ.χ₂ y‖ ≤ 1)) := by
  refine ⟨fun K U hK hU hKU => k35_urysohn hK hU hKU, fun χ hχ => ?_⟩
  -- 11.2 / lib:K2Shear: `χ̌ = χ ∘ Φ⁻¹` is a test function on `B̃ = Φ '' ball p r`.
  have hT : IsTestFn (k2BallY S p r) (k2ChiY S χ) := S.k2sh_isTestFn_comp_shear_symm hχ
  refine ⟨⟨hT.1, hT.2.1, S.k2sh_tsupport_comp_shear_symm χ, hT.2.2⟩,
    k35_nonempty S p r χ hχ, fun Ξ => ?_⟩
  obtain ⟨V₁, -, hV₁, h1⟩ := Ξ.one₁
  obtain ⟨V₂, -, hV₂, h2⟩ := Ξ.one₂
  -- 33(c): `Ď_k` of the three test functions.
  have hd0 := fun k => k33_dbarY_testFn S hT.1 hT.2.1 k
  have hd1 := fun k => k33_dbarY_testFn S Ξ.smooth₁ Ξ.compact₁ k
  have hd2 := fun k => k33_dbarY_testFn S Ξ.smooth₂ Ξ.compact₂ k
  -- lib:K2Coeff (C1, C2).
  have hc0 : IsTanCoeff S.e (k2ChiY S χ) := IsTanCoeff.of_hasCompactSupport S.e hT.1 hT.2.1
  have hc1 : IsTanCoeff S.e Ξ.χ₁ := IsTanCoeff.of_hasCompactSupport S.e Ξ.smooth₁ Ξ.compact₁
  have hc2 : IsTanCoeff S.e Ξ.χ₂ := IsTanCoeff.of_hasCompactSupport S.e Ξ.smooth₂ Ξ.compact₂
  have hc3 : IsTanCoeff S.e (fun y => 1 - Ξ.χ₂ y) := (IsTanCoeff.const S.e 1).sub hc2
  have h12 : ∀ y, Ξ.χ₁ y * Ξ.χ₂ y = Ξ.χ₁ y := k35_mul_eq_of_one hV₂ h2
  refine ⟨k35_mul_eq_of_one hV₁ h1, h12,
    fun y => by rw [sub_mul, one_mul, mul_comm, h12, sub_self],
    fun k => k35_mul_eq_of_one ((hd0 k).2.2.1.trans hV₁) h1,
    fun k => k35_mul_eq_of_one ((hd1 k).2.2.1.trans hV₂) h2,
    ⟨hc0, hc1, hc2, hc3, hc0.star, hc1.star, hc2.star, hc3.star⟩,
    fun k => ⟨(hd0 k).2.2.2.1, (hd1 k).2.2.2.1, (hd2 k).2.2.2.1, (hd0 k).2.2.2.2,
      (hd1 k).2.2.2.2, (hd2 k).2.2.2.2⟩,
    ⟨Ξ.compact₂.isCompact.image S.shear.symm.continuous, ?_⟩,
    ⟨k35_tsupport_subset hV₁ h1, k35_tsupport_subset hV₂ h2⟩,
    k35_star_eq Ξ.mem_unit₁, k35_star_eq Ξ.mem_unit₂,
    fun y => ⟨(k35_norm_le (Ξ.mem_unit₁ y)).1, (k35_norm_le (Ξ.mem_unit₂ y)).1,
      (k35_norm_le (Ξ.mem_unit₂ y)).2⟩⟩
  -- `Φ⁻¹ '' K₂ ⊆ Φ⁻¹ '' (Φ '' ball p r) = ball p r`.
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨z, hz, rfl⟩ := Ξ.tsupport₂ hy
  rw [Homeomorph.symm_apply_apply]; exact hz

end CConvexGromov.Paper
