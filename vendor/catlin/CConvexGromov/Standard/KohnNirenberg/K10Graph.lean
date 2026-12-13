import CConvexGromov.Standard.KohnNirenberg.K1Defs
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Sobolev
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Smooth boundary graph from a local defining function (helper for node 18.27.10)

`k10_exists_graph`: if `ρ` is `C^∞` on an open neighbourhood `V` of `p`, cuts out `D` on `V`
(`x ∈ D ↔ ρ x < 0`), vanishes at `p`, and `dρ(p) w = ⟨w, ν⟩` for a real unit vector `ν`, then
there are `r > 0` and a `C^∞` function `h`, invariant along `ν`, vanishing for large `|x'|`,
with `h p = 0` and `x ∈ D ↔ ⟨x - p, ν⟩ < h x` on `B(p, r)`.

The proof adapts the private lemma `exists_smooth_boundary_graph` of `Paper/S04/Lem_4_6.lean`
(written there for the signed distance): inverse function theorem for
`(w, s) ↦ (w, ρ(p + w + s ν))`, strict monotonicity of `ρ` along `ν`, and a cut-off in the
tangential variable.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov Set Filter
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

/-- The upper-triangular map `(u, t) ↦ (u, L u + a t)` on `Cn n × ℝ`. -/
noncomputable def k10UpperTriFwd (L : Cn n →L[ℝ] ℝ) (a : ℝ) :
    (Cn n × ℝ) →L[ℝ] (Cn n × ℝ) :=
  ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ (Cn n) ℝ)
    (L.comp (ContinuousLinearMap.fst ℝ (Cn n) ℝ) + a • ContinuousLinearMap.snd ℝ (Cn n) ℝ)

/-- The inverse of `k10UpperTriFwd L a` for `a ≠ 0`. -/
noncomputable def k10UpperTriInv (L : Cn n →L[ℝ] ℝ) (a : ℝ) :
    (Cn n × ℝ) →L[ℝ] (Cn n × ℝ) :=
  ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ (Cn n) ℝ)
    (a⁻¹ • (ContinuousLinearMap.snd ℝ (Cn n) ℝ - L.comp (ContinuousLinearMap.fst ℝ (Cn n) ℝ)))

/-- `k10UpperTriFwd L a` as a continuous linear equivalence, for `a ≠ 0`. -/
noncomputable def k10UpperTriCLE (L : Cn n →L[ℝ] ℝ) {a : ℝ} (ha : a ≠ 0) :
    (Cn n × ℝ) ≃L[ℝ] (Cn n × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (k10UpperTriFwd L a) (k10UpperTriInv L a)
    (fun ⟨u, t⟩ => by
      ext <;> simp [k10UpperTriFwd, k10UpperTriInv, add_sub_cancel_left,
        inv_mul_cancel_left₀ ha])
    (fun ⟨u, y⟩ => by
      ext <;> simp [k10UpperTriFwd, k10UpperTriInv, mul_inv_cancel_left₀ ha])

/-- Smooth graph description of `D` near `p` from a normalised local defining function. -/
theorem k10_exists_graph {D : Set (Cn n)} {ρ : Cn n → ℝ} {V : Set (Cn n)} {p ν : Cn n}
    (hV : IsOpen V) (hpV : p ∈ V) (hcd : ContDiffOn ℝ ∞ ρ V)
    (hiff : ∀ x ∈ V, x ∈ D ↔ ρ x < 0) (hρp : ρ p = 0) (hν_norm : ‖ν‖ = 1)
    (hL : ∀ w, fderiv ℝ ρ p w = inner ℝ w ν) :
    ∃ (h : Cn n → ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ h ∧ h p = 0 ∧
      (∀ (x : Cn n) (t : ℝ), h (x + t • ν) = h x) ∧
      (∃ R : ℝ, ∀ x, R ≤ ‖tanPart ν x‖ → h x = 0) ∧
      ∀ x ∈ Metric.ball p r, x ∈ D ↔ inner ℝ (x - p) ν < h x := by
  let L₀ : Cn n →L[ℝ] ℝ := fderiv ℝ ρ p
  have hL₀_eq : ∀ w : Cn n, L₀ w = inner ℝ w ν := hL
  have hL₀_ν : L₀ ν = 1 := by
    rw [hL₀_eq, real_inner_self_eq_norm_sq, hν_norm]
    norm_num
  let P_tan : Cn n →L[ℝ] Cn n := ContinuousLinearMap.id ℝ (Cn n) - L₀.smulRight ν
  have hP_tan_ν : P_tan ν = 0 := by
    simp [P_tan, hL₀_ν]
  have hP_tan_eq : ∀ u : Cn n, P_tan u = tanPart ν u := by
    intro u
    simp only [P_tan, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, tanPart, hL₀_eq]
  let w_tan : Cn n → Cn n := fun x => P_tan (x - p)
  have hw_tan_cd : ContDiff ℝ ∞ w_tan :=
    P_tan.contDiff.comp (contDiff_id.sub contDiff_const)
  have hw_tan_p : w_tan p = 0 := by simp [w_tan]
  have hw_tan_inv : ∀ (x : Cn n) (t : ℝ), w_tan (x + t • ν) = w_tan x := by
    intro x t
    dsimp [w_tan]
    rw [add_sub_right_comm, map_add, map_smul, hP_tan_ν, smul_zero, add_zero]
  have hx_decomp : ∀ x : Cn n, p + w_tan x + (L₀ (x - p)) • ν = x := by
    intro x
    simp only [w_tan, P_tan, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply]
    abel
  have hL₀_le_norm : ∀ u : Cn n, |L₀ u| ≤ ‖u‖ := by
    intro u
    rw [hL₀_eq]
    have h1 := abs_real_inner_le_norm u ν
    rwa [hν_norm, mul_one] at h1
  have hw_tan_norm : ∀ x : Cn n, ‖w_tan x‖ ≤ 2 * ‖x - p‖ := by
    intro x
    simp only [w_tan, P_tan, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply]
    calc ‖(x - p) - (L₀ (x - p)) • ν‖
        ≤ ‖x - p‖ + ‖(L₀ (x - p)) • ν‖ := norm_sub_le _ _
      _ = ‖x - p‖ + |L₀ (x - p)| := by rw [norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
      _ ≤ ‖x - p‖ + ‖x - p‖ := add_le_add_right (hL₀_le_norm (x - p)) _
      _ = 2 * ‖x - p‖ := by ring
  -- Affine parameterization `aff (w, s) = p + w + s • ν` and map `Φ (w, s) = (w, ρ (aff (w, s)))`.
  let A_lin : (Cn n × ℝ) →L[ℝ] Cn n :=
    ContinuousLinearMap.fst ℝ (Cn n) ℝ + (ContinuousLinearMap.snd ℝ (Cn n) ℝ).smulRight ν
  let aff : Cn n × ℝ → Cn n := fun ws => p + A_lin ws
  have haff_eq : ∀ ws : Cn n × ℝ, aff ws = p + ws.1 + ws.2 • ν := by
    intro ws
    simp [aff, A_lin, add_assoc]
  have haff_cd : ContDiff ℝ ∞ aff := contDiff_const.add A_lin.contDiff
  have haff_fderiv : ∀ ws : Cn n × ℝ, HasFDerivAt aff A_lin ws := fun ws =>
    (A_lin.hasFDerivAt (x := ws)).const_add p
  let Φ : Cn n × ℝ → Cn n × ℝ := fun ws => (ws.1, ρ (aff ws))
  let U_Φ : Set (Cn n × ℝ) := aff ⁻¹' V
  have hU_Φ_open : IsOpen U_Φ := hV.preimage haff_cd.continuous
  have h00_U : ((0 : Cn n), (0 : ℝ)) ∈ U_Φ := by
    show aff (0, 0) ∈ V
    simpa [aff, A_lin] using hpV
  have hcd_Φ : ContDiffOn ℝ ∞ Φ U_Φ :=
    (ContinuousLinearMap.fst ℝ (Cn n) ℝ).contDiff.contDiffOn.prodMk
      (hcd.comp haff_cd.contDiffOn (fun _ h => h))
  have hΦ_fderiv : ∀ ws ∈ U_Φ,
      HasFDerivAt Φ
        (k10UpperTriFwd (fderiv ℝ ρ (aff ws)) (fderiv ℝ ρ (aff ws) ν)) ws := by
    intro ws hws
    have hd_at : DifferentiableAt ℝ ρ (aff ws) :=
      (hcd.contDiffAt (hV.mem_nhds hws)).differentiableAt (by simp)
    have h2 : HasFDerivAt (fun x : Cn n × ℝ => ρ (aff x))
        ((fderiv ℝ ρ (aff ws)).comp A_lin) ws :=
      hd_at.hasFDerivAt.comp ws (haff_fderiv ws)
    have hprod : HasFDerivAt Φ
        ((ContinuousLinearMap.fst ℝ (Cn n) ℝ).prod
          ((fderiv ℝ ρ (aff ws)).comp A_lin)) ws :=
      ((ContinuousLinearMap.fst ℝ (Cn n) ℝ).hasFDerivAt (x := ws)).prodMk h2
    have heq_clm : (ContinuousLinearMap.fst ℝ (Cn n) ℝ).prod
        ((fderiv ℝ ρ (aff ws)).comp A_lin) =
        k10UpperTriFwd (fderiv ℝ ρ (aff ws)) (fderiv ℝ ρ (aff ws) ν) := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, t⟩
      refine Prod.ext ?_ ?_
      · simp [k10UpperTriFwd]
      · simp [k10UpperTriFwd, A_lin]
        ring
    rwa [heq_clm] at hprod
  have haff_00 : aff (0, 0) = p := by simp [aff, A_lin]
  have hΦ_00 : Φ (0, 0) = (0, 0) := by
    simp [Φ, haff_00, hρp]
  have hf_strict : HasStrictFDerivAt Φ
      (k10UpperTriCLE L₀ one_ne_zero : (Cn n × ℝ) →L[ℝ] (Cn n × ℝ)) (0, 0) := by
    have hf0 := hΦ_fderiv (0, 0) h00_U
    rw [haff_00] at hf0
    have heq_clm : k10UpperTriFwd L₀ (L₀ ν) =
        (k10UpperTriCLE L₀ one_ne_zero : (Cn n × ℝ) →L[ℝ] (Cn n × ℝ)) := by
      rw [hL₀_ν]
      rfl
    rw [heq_clm] at hf0
    exact (hcd_Φ.contDiffAt (hU_Φ_open.mem_nhds h00_U)).hasStrictFDerivAt' hf0 (by simp)
  let ψ : OpenPartialHomeomorph (Cn n × ℝ) (Cn n × ℝ) := hf_strict.toOpenPartialHomeomorph Φ
  have hψ_coe : (ψ : Cn n × ℝ → Cn n × ℝ) = Φ := hf_strict.toOpenPartialHomeomorph_coe
  have h00_src : ((0 : Cn n), (0 : ℝ)) ∈ ψ.source := hf_strict.mem_toOpenPartialHomeomorph_source
  have h00_tgt : ((0 : Cn n), (0 : ℝ)) ∈ ψ.target := by
    rw [← hΦ_00]
    exact hf_strict.image_mem_toOpenPartialHomeomorph_target
  have hψ_symm_00 : ψ.symm (0, 0) = (0, 0) := by
    have h := hf_strict.localInverse_apply_image
    rwa [hf_strict.localInverse_def, hΦ_00] at h
  -- Radius `ρ₁ > 0` where `x ∈ V` and `1/2 < dρ(x) ν`.
  have hcont_ν_dir : ContinuousAt (fun x : Cn n => fderiv ℝ ρ x ν) p := by
    have hc : ContinuousOn (fderiv ℝ ρ) V := hcd.continuousOn_fderiv_of_isOpen hV (by simp)
    exact (hc.continuousAt (hV.mem_nhds hpV)).clm_apply continuousAt_const
  have hnhds_p : V ∩ {x : Cn n | 1 / 2 < fderiv ℝ ρ x ν} ∈ 𝓝 p := by
    refine Filter.inter_mem (hV.mem_nhds hpV) ?_
    refine hcont_ν_dir.preimage_mem_nhds (isOpen_Ioi.mem_nhds ?_)
    change (1 : ℝ) / 2 < L₀ ν
    rw [hL₀_ν]
    norm_num
  obtain ⟨ρ₁, hρ₁_pos, hball_ρ₁⟩ := Metric.mem_nhds_iff.mp hnhds_p
  let δ₀ : ℝ := ρ₁ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hρ₁_pos
  have hbox_ρ₁ : ∀ w : Cn n, ∀ s : ℝ, ‖w‖ < δ₀ → |s| < δ₀ →
      aff (w, s) ∈ V ∧ 1 / 2 < fderiv ℝ ρ (aff (w, s)) ν := by
    intro w s hw hs
    apply hball_ρ₁
    rw [Metric.mem_ball, dist_eq_norm, haff_eq]
    have hsub : p + w + s • ν - p = w + s • ν := by abel
    rw [hsub]
    calc ‖w + s • ν‖ ≤ ‖w‖ + ‖s • ν‖ := norm_add_le _ _
      _ = ‖w‖ + |s| * ‖ν‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖w‖ + |s| := by rw [hν_norm, mul_one]
      _ < δ₀ + δ₀ := add_lt_add hw hs
      _ = ρ₁ := add_halves ρ₁
  -- Choose `δ₁ ∈ (0, δ₀]` so `w ∈ ball 0 δ₁` maps via `(w, 0)` into `ψ.target` and the `δ₀`-box.
  let S_good : Set (Cn n × ℝ) := ψ.source ∩ {ws : Cn n × ℝ | ‖ws.1‖ < δ₀ ∧ |ws.2| < δ₀}
  have hS_good_open : IsOpen S_good :=
    ψ.open_source.inter
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
  have h00_S_good : ((0 : Cn n), (0 : ℝ)) ∈ S_good :=
    ⟨h00_src, by simp [hδ₀_pos]⟩
  have hcontAt_symm : ContinuousAt ψ.symm (0, 0) := by
    have h := hf_strict.localInverse_continuousAt
    rwa [hf_strict.localInverse_def, hΦ_00] at h
  have hW_nhds : (fun w : Cn n => (w, (0 : ℝ))) ⁻¹' (ψ.target ∩ ψ.symm ⁻¹' S_good) ∈ 𝓝 0 := by
    refine (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds ?_
    change ψ.target ∩ ψ.symm ⁻¹' S_good ∈ 𝓝 (0, 0)
    refine Filter.inter_mem (ψ.open_target.mem_nhds h00_tgt) ?_
    exact hcontAt_symm.preimage_mem_nhds (hS_good_open.mem_nhds (by rwa [hψ_symm_00]))
  obtain ⟨δ₁_raw, hδ₁_raw_pos, hball_W⟩ := Metric.mem_nhds_iff.mp hW_nhds
  let δ₁ : ℝ := min δ₁_raw δ₀
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₁_raw_pos hδ₀_pos
  have hδ₁_le_δ₀ : δ₁ ≤ δ₀ := min_le_right _ _
  let s_loc : Cn n → ℝ := fun w => (ψ.symm (w, 0)).2
  have hs_loc_0 : s_loc 0 = 0 := by simp [s_loc, hψ_symm_00]
  have hs_loc_props : ∀ w ∈ Metric.ball (0 : Cn n) δ₁,
      (w, (0 : ℝ)) ∈ ψ.target ∧ (ψ.symm (w, 0)).1 = w ∧ |s_loc w| < δ₀ ∧
      ρ (p + w + (s_loc w) • ν) = 0 := by
    intro w hw
    have hw_raw : w ∈ Metric.ball (0 : Cn n) δ₁_raw :=
      Metric.ball_subset_ball (min_le_left _ _) hw
    rcases hball_W hw_raw with ⟨hw_tgt, _, _, hw2_lt⟩
    have hrinv : Φ (ψ.symm (w, 0)) = (w, 0) := by
      rw [← hψ_coe]
      exact ψ.right_inv hw_tgt
    have h1 : (ψ.symm (w, 0)).1 = w := congrArg Prod.fst hrinv
    have h2 : ρ (aff (ψ.symm (w, 0))) = 0 := congrArg Prod.snd hrinv
    rw [haff_eq, h1] at h2
    exact ⟨hw_tgt, h1, hw2_lt, h2⟩
  have hcd_s_loc : ContDiffOn ℝ ∞ s_loc (Metric.ball 0 δ₁) := by
    intro w hw
    rcases hs_loc_props w hw with ⟨hw_tgt, h1, hs_lt, _⟩
    have hw_δ₀ : ‖w‖ < δ₀ := (by simpa [dist_zero_right] using hw : ‖w‖ < δ₁).trans_le hδ₁_le_δ₀
    let ws : Cn n × ℝ := ψ.symm (w, 0)
    have hws_box := hbox_ρ₁ ws.1 ws.2 (by simpa [ws, h1] using hw_δ₀) hs_lt
    have ha_ne : fderiv ℝ ρ (aff ws) ν ≠ 0 := by linarith [hws_box.2]
    have hf_ws : HasFDerivAt ψ
        (k10UpperTriCLE (fderiv ℝ ρ (aff ws)) ha_ne : (Cn n × ℝ) →L[ℝ] (Cn n × ℝ)) ws := by
      rw [hψ_coe]
      exact hΦ_fderiv ws hws_box.1
    have hcd_ws : ContDiffAt ℝ ∞ ψ ws := by
      rw [hψ_coe]
      exact hcd_Φ.contDiffAt (hU_Φ_open.mem_nhds hws_box.1)
    have hsymm_cd : ContDiffAt ℝ ∞ ψ.symm (w, 0) :=
      ψ.contDiffAt_symm hw_tgt hf_ws hcd_ws
    have hcomp_cd : ContDiffAt ℝ ∞ s_loc w := by
      change ContDiffAt ℝ ∞ ((ContinuousLinearMap.snd ℝ (Cn n) ℝ) ∘ ψ.symm ∘
        fun u : Cn n => (u, (0 : ℝ))) w
      exact (ContinuousLinearMap.snd ℝ (Cn n) ℝ).contDiff.contDiffAt.comp w
        (hsymm_cd.comp w (contDiff_id.prodMk contDiff_const).contDiffAt)
    exact hcomp_cd.contDiffWithinAt
  -- Strict monotonicity of `s ↦ ρ (p + w + s • ν)` on `(-δ₀, δ₀)`.
  have hmono_ray : ∀ w : Cn n, ‖w‖ < δ₀ → ∀ s₁ s₂ : ℝ, |s₁| < δ₀ → |s₂| < δ₀ → s₁ < s₂ →
      ρ (p + w + s₁ • ν) < ρ (p + w + s₂ • ν) := by
    intro w hw s₁ s₂ hs₁ hs₂ hlt
    let φ : ℝ → ℝ := fun s => ρ (p + w + s • ν)
    let φ' : ℝ → ℝ := fun s => fderiv ℝ ρ (p + w + s • ν) ν
    have hderiv_on : ∀ s ∈ Icc s₁ s₂, HasDerivAt φ (φ' s) s ∧ 1 / 2 < φ' s := by
      intro s hs
      have hs_abs : |s| < δ₀ := abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hs₁).1 hs.1,
        lt_of_le_of_lt hs.2 (abs_lt.mp hs₂).2⟩
      have hbox := hbox_ρ₁ w s hw hs_abs
      rw [haff_eq] at hbox
      have hd_at : DifferentiableAt ℝ ρ (p + w + s • ν) :=
        (hcd.contDiffAt (hV.mem_nhds hbox.1)).differentiableAt (by simp)
      have hray_d : HasDerivAt (fun t : ℝ => p + w + t • ν) ν s := by
        have hsmul_d : HasDerivAt (fun t : ℝ => t • ν) ν s := by
          simpa using (hasDerivAt_id s).smul_const ν
        exact hsmul_d.const_add (p + w)
      have hcomp_d : HasDerivAt φ (φ' s) s :=
        hd_at.hasFDerivAt.comp_hasDerivAt_of_eq s hray_d rfl
      exact ⟨hcomp_d, hbox.2⟩
    have hcont_on : ContinuousOn φ (Icc s₁ s₂) :=
      fun s hs => (hderiv_on s hs).1.continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont_on
      (fun s hs => (hderiv_on s ⟨hs.1.le, hs.2.le⟩).1)
    have hc_pos : 0 < φ' c := by linarith [(hderiv_on c ⟨hc_mem.1.le, hc_mem.2.le⟩).2]
    have hsub_pos : 0 < s₂ - s₁ := sub_pos.mpr hlt
    have hprod_pos : 0 < φ' c * (s₂ - s₁) := mul_pos hc_pos hsub_pos
    have hdiff_eq : φ s₂ - φ s₁ = φ' c * (s₂ - s₁) := ((eq_div_iff hsub_pos.ne').mp hc_eq).symm
    dsimp [φ] at hdiff_eq
    linarith
  -- Smooth cutoff `χ` equal to `1` on `closedBall 0 (δ₁ / 2)` and `0` outside `ball 0 (3 δ₁ / 4)`.
  let χ : Cn n → ℝ := fun w => Real.smoothTransition (2 - 4 * ‖w‖ ^ 2 / δ₁ ^ 2)
  have hχ_cd : ContDiff ℝ ∞ χ := by
    have harg : ContDiff ℝ ∞ (fun w : Cn n => 2 - 4 * ‖w‖ ^ 2 / δ₁ ^ 2) :=
      contDiff_const.sub ((contDiff_const.mul (contDiff_norm_sq ℂ)).div_const (δ₁ ^ 2))
    exact (Real.smoothTransition.contDiff (n := ⊤)).comp harg
  have hχ_one : ∀ w : Cn n, ‖w‖ ≤ δ₁ / 2 → χ w = 1 := by
    intro w hw
    apply Real.smoothTransition.one_of_one_le
    have hsq : 4 * ‖w‖ ^ 2 ≤ δ₁ ^ 2 := by nlinarith [norm_nonneg w]
    have hdiv : 4 * ‖w‖ ^ 2 / δ₁ ^ 2 ≤ 1 :=
      (div_le_one (pow_pos hδ₁_pos 2)).mpr hsq
    linarith
  have hχ_zero : ∀ w : Cn n, 3 * δ₁ / 4 ≤ ‖w‖ → χ w = 0 := by
    intro w hw
    apply Real.smoothTransition.zero_of_nonpos
    have hsq : 2 * δ₁ ^ 2 ≤ 4 * ‖w‖ ^ 2 := by nlinarith [hδ₁_pos]
    have hdiv : 2 ≤ 4 * ‖w‖ ^ 2 / δ₁ ^ 2 :=
      (le_div_iff₀ (pow_pos hδ₁_pos 2)).mpr hsq
    linarith
  let g_tan : Cn n → ℝ := fun w => χ w * s_loc w
  have hg_tan_cd : ContDiff ℝ ∞ g_tan := by
    let U₁ : Set (Cn n) := Metric.ball 0 δ₁
    let U₂ : Set (Cn n) := (Metric.closedBall (0 : Cn n) (3 * δ₁ / 4))ᶜ
    have hcd₁ : ContDiffOn ℝ ∞ g_tan U₁ := hχ_cd.contDiffOn.mul hcd_s_loc
    have hcd₂ : ContDiffOn ℝ ∞ g_tan U₂ := by
      refine (contDiffOn_const (c := (0 : ℝ))).congr fun w hw => ?_
      have hw_gt : 3 * δ₁ / 4 < ‖w‖ := by
        simpa [U₂, Metric.mem_closedBall, dist_zero_right] using hw
      simp [g_tan, hχ_zero w hw_gt.le]
    have huniv : U₁ ∪ U₂ = Set.univ := by
      ext w
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_cases hw : ‖w‖ < δ₁
      · left
        simpa [U₁, Metric.mem_ball, dist_zero_right] using hw
      · right
        simp only [U₂, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        linarith [not_lt.mp hw]
    exact contDiff_of_contDiffOn_union_of_isOpen hcd₁ hcd₂ huniv
      Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
  let g : Cn n → ℝ := fun x => g_tan (w_tan x)
  let r_chart : ℝ := δ₁ / 4
  have hr_chart_pos : 0 < r_chart := by positivity
  have hg_cd : ContDiff ℝ ∞ g := hg_tan_cd.comp hw_tan_cd
  have hg_p : g p = 0 := by simp [g, g_tan, hw_tan_p, hs_loc_0]
  have hg_inv : ∀ (x : Cn n) (t : ℝ), g (x + t • ν) = g x := fun x t => by
    dsimp [g]
    exact congrArg g_tan (hw_tan_inv x t)
  have hg_supp : ∃ R : ℝ, ∀ x, R ≤ ‖tanPart ν x‖ → g x = 0 := by
    refine ⟨3 * δ₁ / 4 + ‖tanPart ν p‖, fun x hx => ?_⟩
    have hw_eq : w_tan x = tanPart ν x - tanPart ν p := by
      show P_tan (x - p) = _
      rw [← hP_tan_eq, ← hP_tan_eq, ← map_sub]
    have hle : 3 * δ₁ / 4 ≤ ‖w_tan x‖ := by
      rw [hw_eq]
      have := norm_sub_norm_le (tanPart ν x) (tanPart ν p)
      linarith
    simp [g, g_tan, hχ_zero (w_tan x) hle]
  have hg_eq_on_ball : ∀ x ∈ Metric.ball p r_chart, g x = s_loc (w_tan x) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hw_le : ‖w_tan x‖ ≤ δ₁ / 2 := by
      have := hw_tan_norm x
      dsimp [r_chart] at hx
      linarith
    simp [g, g_tan, hχ_one (w_tan x) hw_le]
  refine ⟨g, r_chart, hr_chart_pos, hg_cd, hg_p, hg_inv, hg_supp, ?_⟩
  intro x hx
  have hx_norm : ‖x - p‖ < δ₁ / 4 := by simpa [Metric.mem_ball, dist_eq_norm, r_chart] using hx
  have hw_lt_δ₁ : ‖w_tan x‖ < δ₁ := by linarith [hw_tan_norm x]
  have hw_lt_δ₀ : ‖w_tan x‖ < δ₀ := hw_lt_δ₁.trans_le hδ₁_le_δ₀
  have hw_ball : w_tan x ∈ Metric.ball (0 : Cn n) δ₁ := by
    simpa [Metric.mem_ball, dist_zero_right] using hw_lt_δ₁
  rcases hs_loc_props (w_tan x) hw_ball with ⟨_, _, hs_lt_δ₀, hd_zero⟩
  let s : ℝ := L₀ (x - p)
  have hs_abs : |s| < δ₀ :=
    (hL₀_le_norm (x - p)).trans_lt (by linarith)
  have hx_eq : p + w_tan x + s • ν = x := hx_decomp x
  have hxV : x ∈ V := by
    have := (hbox_ρ₁ (w_tan x) s hw_lt_δ₀ hs_abs).1
    rwa [haff_eq, hx_eq] at this
  have hd_eq_s : ρ x = ρ (p + w_tan x + s • ν) :=
    congrArg ρ hx_eq.symm
  have hs_re : inner ℝ (x - p) ν = s := (hL₀_eq (x - p)).symm
  rw [hiff x hxV, hd_eq_s, hs_re, hg_eq_on_ball x hx]
  constructor
  · intro hd_neg
    by_contra hnot
    have hle : s_loc (w_tan x) ≤ s := not_lt.mp hnot
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hd_zero] at hd_neg
      exact lt_irrefl 0 hd_neg
    · have hgt := hmono_ray (w_tan x) hw_lt_δ₀ (s_loc (w_tan x)) s hs_lt_δ₀ hs_abs hlt
      rw [hd_zero] at hgt
      exact asymm hd_neg hgt
  · intro hlt
    have hlt_d := hmono_ray (w_tan x) hw_lt_δ₀ s (s_loc (w_tan x)) hs_abs hs_lt_δ₀ hlt
    rwa [hd_zero] at hlt_d

end CConvexGromov.Standard.KohnNirenberg
