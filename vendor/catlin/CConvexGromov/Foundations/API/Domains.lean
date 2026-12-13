import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Domains
import Mathlib.Analysis.Convex.Contractible

/-!
# Foundational API for `CConvex.lean` and `Domains.lean`

Proved API lemmas for `IsCConvex`, `IsComplexSupport`, `HasComplexSupports`, `DirPowerBound`,
`IsMCConvex`, `HasNoAffineDiscInBoundary`, `dirIndex`, `IsAdmissibleFrame`,
`IsLocalDefiningFunction`, `HasCkBoundary`, `HasSmoothBoundary`, `IsLipschitzBoundaryChart`,
`HasLipschitzBoundary`, `signedDist`, `tubularNbhd`, `realLinearToVec`, `realGrad`,
`outwardUnitNormal`, `normalCollarPt`, and `normalCollarMap`.
-/

namespace CConvexGromov

open scoped ContDiff InnerProductSpace Topology NNReal

variable {n : ℕ}

/-! ### Complex affine slices and `ℂ`-convexity -/

@[simp]
lemma mem_lineSlice (Ω : Set (Cn n)) (a v : Cn n) (ζ : ℂ) :
    ζ ∈ lineSlice Ω a v ↔ a + ζ • v ∈ Ω :=
  Iff.rfl

private lemma isOpen_lineSlice {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (a v : Cn n) :
    IsOpen (lineSlice Ω a v) :=
  hΩ.preimage (continuous_const.add (continuous_id.smul continuous_const))

/-- Any complex affine line slice of a real-convex set in `ℂⁿ` is convex in `ℂ`. -/
lemma lineSlice_convex {Ω : Set (Cn n)} (hΩ : Convex ℝ Ω) (a v : Cn n) :
    Convex ℝ (lineSlice Ω a v) := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ t₁ t₂ ht₁ ht₂ ht
  show a + (t₁ • ζ₁ + t₂ • ζ₂) • v ∈ Ω
  have h_aff : a + (t₁ • ζ₁ + t₂ • ζ₂) • v = t₁ • (a + ζ₁ • v) + t₂ • (a + ζ₂ • v) := by
    calc a + (t₁ • ζ₁ + t₂ • ζ₂) • v
        = (t₁ + t₂) • a + (t₁ • (ζ₁ • v) + t₂ • (ζ₂ • v)) := by
          rw [ht, one_smul, add_smul, smul_assoc, smul_assoc]
      _ = t₁ • (a + ζ₁ • v) + t₂ • (a + ζ₂ • v) := by
          rw [add_smul, smul_add, smul_add]
          abel
  rw [h_aff]
  exact hΩ hζ₁ hζ₂ ht₁ ht₂ ht

lemma IsCConvex.isDomain {Ω : Set (Cn n)} (h : IsCConvex Ω) : IsDomain Ω :=
  h.1

lemma IsCConvex.isOpen {Ω : Set (Cn n)} (h : IsCConvex Ω) : IsOpen Ω :=
  h.1.1

lemma IsCConvex.isConnected {Ω : Set (Cn n)} (h : IsCConvex Ω) : IsConnected Ω :=
  h.1.2

lemma IsCConvex.nonempty {Ω : Set (Cn n)} (h : IsCConvex Ω) : Ω.Nonempty :=
  h.1.2.nonempty

lemma IsCConvex.slice_connected_and_simplyConnected {Ω : Set (Cn n)} (h : IsCConvex Ω)
    {a v : Cn n} (hv : v ≠ 0) (hne : (lineSlice Ω a v).Nonempty) :
    IsConnected (lineSlice Ω a v) ∧ SimplyConnectedSpace (lineSlice Ω a v) := by
  rcases h.2 a v hv with hemp | hconn
  · exact False.elim (hne.ne_empty hemp)
  · exact hconn

/-- Every nonempty convex open set in `ℂⁿ` is `ℂ`-convex. -/
theorem IsCConvex.of_convex {Ω : Set (Cn n)} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hconv : Convex ℝ Ω) : IsCConvex Ω := by
  refine ⟨⟨hopen, hconv.isConnected hne⟩, fun a v _ => ?_⟩
  by_cases hs : (lineSlice Ω a v).Nonempty
  · right
    have hsc : Convex ℝ (lineSlice Ω a v) := lineSlice_convex hconv a v
    have : ContractibleSpace (lineSlice Ω a v) := hsc.contractibleSpace hs
    exact ⟨hsc.isConnected hs, inferInstance⟩
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hs

/-- Every convex domain (in particular every convex open bounded nonempty set) is `ℂ`-convex. -/
theorem IsDomain.isCConvex_of_convex {Ω : Set (Cn n)} (hD : IsDomain Ω) (hconv : Convex ℝ Ω) :
    IsCConvex Ω :=
  IsCConvex.of_convex hD.1 hD.2.nonempty hconv

/-- Explicit specialization to convex open bounded nonempty sets. -/
theorem isCConvex_of_convex_open_bounded {Ω : Set (Cn n)} (hopen : IsOpen Ω)
    (_hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω) :
    IsCConvex Ω :=
  IsCConvex.of_convex hopen hne hconv

/-- Every open Euclidean ball of positive radius in `ℂⁿ` is `ℂ`-convex. -/
theorem isCConvex_ball (c : Cn n) {r : ℝ} (hr : 0 < r) :
    IsCConvex (Metric.ball c r) :=
  IsCConvex.of_convex Metric.isOpen_ball (Metric.nonempty_ball.mpr hr) (convex_ball c r)

/-! ### Complex supports, affine boundary discs, and admissible frames -/

lemma IsComplexSupport.ne_zero {Ω : Set (Cn n)} {ℓ : Cn n →L[ℂ] ℂ} {c : ℂ}
    (h : IsComplexSupport Ω ℓ c) : ℓ ≠ 0 :=
  h.1

lemma IsComplexSupport.apply_ne_of_mem {Ω : Set (Cn n)} {ℓ : Cn n →L[ℂ] ℂ} {c : ℂ}
    (h : IsComplexSupport Ω ℓ c) {z : Cn n} (hz : z ∈ Ω) : ℓ z ≠ c :=
  h.2.1 z hz

lemma IsComplexSupport.disjoint {Ω : Set (Cn n)} {ℓ : Cn n →L[ℂ] ℂ} {c : ℂ}
    (h : IsComplexSupport Ω ℓ c) : Disjoint Ω {z : Cn n | ℓ z = c} :=
  Set.disjoint_left.mpr fun _ hz hℓ => h.apply_ne_of_mem hz hℓ

lemma IsComplexSupport.exists_mem_frontier {Ω : Set (Cn n)} {ℓ : Cn n →L[ℂ] ℂ} {c : ℂ}
    (h : IsComplexSupport Ω ℓ c) : ∃ p ∈ frontier Ω, ℓ p = c :=
  h.2.2

lemma IsComplexSupport.of_mem_frontier {Ω : Set (Cn n)} {ℓ : Cn n →L[ℂ] ℂ} {p : Cn n}
    (hℓ : ℓ ≠ 0) (hdisj : ∀ z ∈ Ω, ℓ z ≠ ℓ p) (hp : p ∈ frontier Ω) :
    IsComplexSupport Ω ℓ (ℓ p) :=
  ⟨hℓ, hdisj, ⟨p, hp, rfl⟩⟩

lemma HasComplexSupports.exists_at {Ω : Set (Cn n)} (h : HasComplexSupports Ω)
    {p : Cn n} (hp : p ∈ frontier Ω) :
    ∃ ℓ : Cn n →L[ℂ] ℂ, IsComplexSupport Ω ℓ (ℓ p) := by
  rcases h p hp with ⟨ℓ, c, hsupp, rfl⟩
  exact ⟨ℓ, hsupp⟩

lemma HasNoAffineDiscInBoundary.exists_not_mem_frontier {D : Set (Cn n)}
    (h : HasNoAffineDiscInBoundary D) (a : Cn n) {v : Cn n} (hv : v ≠ 0) :
    ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ a + ζ • v ∉ frontier D := by
  have hnot := h a v hv
  push Not at hnot
  exact hnot

lemma IsAdmissibleFrame.mem_frontier {Ω : Set (Cn n)} {r_chart : ℝ} {K : ℝ≥0} {p e : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r_chart K p e ℓ v) :
    p ∈ frontier Ω :=
  h.1

lemma IsAdmissibleFrame.lipschitzBoundaryChart {Ω : Set (Cn n)} {r_chart : ℝ} {K : ℝ≥0}
    {p e : Cn n} {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r_chart K p e ℓ v) :
    IsLipschitzBoundaryChart Ω p e r_chart K :=
  h.2.1

lemma IsAdmissibleFrame.r_chart_pos {Ω : Set (Cn n)} {r_chart : ℝ} {K : ℝ≥0} {p e : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r_chart K p e ℓ v) :
    0 < r_chart :=
  h.2.1.1

lemma IsAdmissibleFrame.norm_e {Ω : Set (Cn n)} {r_chart : ℝ} {K : ℝ≥0} {p e : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r_chart K p e ℓ v) :
    ‖e‖ = 1 :=
  h.2.1.2.1

lemma IsAdmissibleFrame.complexSupport {Ω : Set (Cn n)} {r_chart : ℝ} {K : ℝ≥0} {p e : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r_chart K p e ℓ v) :
    IsComplexSupport Ω ℓ (ℓ p) :=
  h.2.2.1

lemma IsAdmissibleFrame.norm_v {Ω : Set (Cn n)} {r_chart : ℝ} {K : ℝ≥0} {p e : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r_chart K p e ℓ v) :
    ‖v‖ = 1 :=
  h.2.2.2.1

lemma IsAdmissibleFrame.apply_v {Ω : Set (Cn n)} {r_chart : ℝ} {K : ℝ≥0} {p e : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r_chart K p e ℓ v) :
    ℓ v = 0 :=
  h.2.2.2.2

/-- If `p + ξ • e ∈ Ω` for an admissible frame `(p, e, ℓ, v)`, then `e` is transverse to the
complex support hyperplane `ker ℓ` (`ℓ e ≠ 0`; paper §5.1). -/
lemma IsAdmissibleFrame.apply_e_ne_zero {Ω : Set (Cn n)} {r_chart : ℝ} {K : ℝ≥0} {p e : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r_chart K p e ℓ v) {ξ : ℂ}
    (hξ : p + ξ • e ∈ Ω) :
    ℓ e ≠ 0 := by
  intro he0
  apply h.complexSupport.apply_ne_of_mem hξ
  simp [map_add, map_smul, he0]

/-- When `ℓ e ≠ 0`, the complex affine two-plane map `(ξ, ζ) ↦ p + ξ • e + ζ • v` of an
admissible frame is injective (paper §5.1). -/
lemma IsAdmissibleFrame.embedding_injective {Ω : Set (Cn n)} {r_chart : ℝ} {K : ℝ≥0} {p e : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r_chart K p e ℓ v) (he : ℓ e ≠ 0) :
    Function.Injective (fun w : ℂ × ℂ => p + w.1 • e + w.2 • v) := by
  intro ⟨ξ₁, ζ₁⟩ ⟨ξ₂, ζ₂⟩ heq
  dsimp at heq
  have hℓ := congrArg ℓ heq
  simp only [map_add, map_smul, h.apply_v, smul_eq_mul, mul_zero, add_zero,
    add_right_inj] at hℓ
  have hξ : ξ₁ = ξ₂ := mul_right_cancel₀ he hℓ
  subst hξ
  have hv_eq : ζ₁ • v = ζ₂ • v := add_left_cancel heq
  have hv_ne : v ≠ 0 := by
    intro hv0
    have := h.norm_v
    simp [hv0] at this
  exact Prod.ext rfl (smul_left_injective ℂ hv_ne hv_eq)

/-! ### Directional power bounds, `m`-`ℂ`-convexity, and directional index -/

private lemma bdist_nonneg (D : Set (Cn n)) (z : Cn n) : 0 ≤ bdist D z :=
  Metric.infDist_nonneg

lemma nontrivial_cn (hn : 1 ≤ n) : Nontrivial (Cn n) := by
  refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
  intro h
  have : ‖(EuclideanSpace.single ⟨0, by omega⟩ 1 : Cn n)‖ = 0 := by simp [← h]
  simp at this

/-- Every line segment from `z ∈ D` to `w ∉ D` meets `frontier D`. -/
lemma exists_mem_frontier_segment {D : Set (Cn n)} {z w : Cn n} (hz : z ∈ D) (hw : w ∉ D) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • z + t • w ∈ frontier D := by
  by_cases hz_int : z ∈ interior D
  · by_cases hw_cl : w ∈ closure D
    · refine ⟨1, Set.right_mem_Icc.mpr zero_le_one, ?_⟩
      have heq : (1 - (1 : ℝ)) • z + (1 : ℝ) • w = w := by simp
      rw [heq]
      exact ⟨hw_cl, fun hwi => hw (interior_subset hwi)⟩
    · set seg := (fun t : ℝ => (1 - t) • z + t • w) '' Set.Icc (0 : ℝ) 1
      have hseg_conn : IsPreconnected seg :=
        (convex_Icc (0 : ℝ) 1).isPreconnected.image _
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)).continuousOn
      by_contra hno
      push Not at hno
      have hsub : seg ⊆ interior D ∪ (closure D)ᶜ := by
        rintro x ⟨t, ht, rfl⟩
        by_cases hxcl : (1 - t) • z + t • w ∈ closure D
        · left
          by_contra hxni
          exact hno t ht ⟨hxcl, hxni⟩
        · exact Or.inr hxcl
      have h1 : (seg ∩ interior D).Nonempty :=
        ⟨z, ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩, hz_int⟩
      have h2 : (seg ∩ (closure D)ᶜ).Nonempty :=
        ⟨w, ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simp⟩, hw_cl⟩
      obtain ⟨x, _, hxi, hxnc⟩ :=
        hseg_conn (interior D) (closure D)ᶜ isOpen_interior isClosed_closure.isOpen_compl
          hsub h1 h2
      exact hxnc (interior_subset_closure hxi)
  · refine ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
    have heq : (1 - (0 : ℝ)) • z + (0 : ℝ) • w = z := by simp
    rw [heq]
    exact ⟨subset_closure hz, hz_int⟩

lemma frontier_nonempty_of_bounded_nonempty (hn : 1 ≤ n) {D : Set (Cn n)}
    (hb : Bornology.IsBounded D) (hne : D.Nonempty) : (frontier D).Nonempty := by
  rcases hne with ⟨z₀, hz₀⟩
  let e₀ : Cn n := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let w₀ : Cn n := z₀ + ((Metric.diam D + 1 : ℝ) : ℂ) • e₀
  have hw₀ : w₀ ∉ D := by
    intro hmem
    have hdist : dist z₀ w₀ ≤ Metric.diam D := Metric.dist_le_diam_of_mem hb hz₀ hmem
    have hd_pos : 0 < Metric.diam D + 1 := by linarith [Metric.diam_nonneg (s := D)]
    have hnorm : dist z₀ w₀ = Metric.diam D + 1 := by
      simp only [w₀, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hd_pos.le, he₀, mul_one]
    linarith
  obtain ⟨t, _, hfr⟩ := exists_mem_frontier_segment hz₀ hw₀
  exact ⟨_, hfr⟩

/-- For any set `D`, the open ball of radius `bdist D z` around `z ∈ D` lies in `D`. -/
lemma ball_bdist_subset {D : Set (Cn n)} {z : Cn n} (hz : z ∈ D) :
    Metric.ball z (bdist D z) ⊆ D := by
  intro w hw
  rw [Metric.mem_ball, dist_comm] at hw
  by_contra hwD
  obtain ⟨t, ht, hq_fr⟩ := exists_mem_frontier_segment hz hwD
  have hdist_le : bdist D z ≤ dist z ((1 - t) • z + t • w) :=
    Metric.infDist_le_dist_of_mem hq_fr
  have hdist_seg : dist z ((1 - t) • z + t • w) ≤ dist z w := by
    have heq : z - ((1 - t) • z + t • w) = t • (z - w) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
    exact mul_le_of_le_one_left dist_nonneg ht.2
  linarith

private lemma bddAbove_dirRadius_set {D : Set (Cn n)} (hb : Bornology.IsBounded D)
    {z : Cn n} (hz : z ∈ D) {v : Cn n} (hv : v ≠ 0) :
    BddAbove {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ D} := by
  refine ⟨Metric.diam D, fun r hr => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs_gt, hs_lt⟩ := exists_between hlt
  have hs_pos : 0 < s := lt_of_le_of_lt Metric.diam_nonneg hs_gt
  have hζ : ‖(s : ℂ)‖ < r := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  have hw : z + ((s : ℂ) / (‖v‖ : ℂ)) • v ∈ D := hr.2 (s : ℂ) hζ
  have hdist := Metric.dist_le_diam_of_mem hb hz hw
  have hnorm : dist z (z + ((s : ℂ) / (‖v‖ : ℂ)) • v) = s := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_div, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hs_pos.le, Real.norm_of_nonneg (norm_nonneg v),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
  linarith

/-- On a bounded set `D`, the directional radius at `z ∈ D` in direction `v ≠ 0` is at most
`Metric.diam D`. -/
lemma dirRadius_le_diam_of_bounded {D : Set (Cn n)} (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D)
    {v : Cn n} (hv : v ≠ 0) : dirRadius D z v ≤ Metric.diam D := by
  unfold dirRadius
  set S := {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ D}
  by_cases hS : S.Nonempty
  · exact csSup_le hS fun r hr => (bddAbove_dirRadius_set hb hz hv) |> fun _ => by
      by_contra hlt
      push Not at hlt
      obtain ⟨s, hs_gt, hs_lt⟩ := exists_between hlt
      have hs_pos : 0 < s := lt_of_le_of_lt Metric.diam_nonneg hs_gt
      have hζ : ‖(s : ℂ)‖ < r := by
        rwa [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      have hw : z + ((s : ℂ) / (‖v‖ : ℂ)) • v ∈ D := hr.2 (s : ℂ) hζ
      have hdist := Metric.dist_le_diam_of_mem hb hz hw
      have hnorm : dist z (z + ((s : ℂ) / (‖v‖ : ℂ)) • v) = s := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_div, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hs_pos.le, Real.norm_of_nonneg (norm_nonneg v),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
      linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    exact Metric.diam_nonneg

/-- On a bounded open set `D`, `bdist D z ≤ dirRadius D z v` for `z ∈ D` and `v ≠ 0`. -/
lemma bdist_le_dirRadius_of_bounded {D : Set (Cn n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {z : Cn n} (hz : z ∈ D) {v : Cn n} (hv : v ≠ 0) :
    bdist D z ≤ dirRadius D z v := by
  have hbdd := bddAbove_dirRadius_set hb hz hv
  by_cases hb0 : bdist D z ≤ 0
  · refine hb0.trans ?_
    unfold dirRadius
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hD z hz
    refine hr₀.le.trans (le_csSup hbdd ⟨hr₀, fun ζ hζ => hball ?_⟩)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    exact hζ
  · push Not at hb0
    unfold dirRadius
    refine le_csSup hbdd ⟨hb0, fun ζ hζ => ball_bdist_subset hz ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    exact hζ

/-- On a bounded set `D`, the near-boundary power bound `DirPowerBound m D` (`m > 0`) is equivalent
to the global power bound on all of `D` (paper, §1.2, p. 3 and Definition 16.1). -/
theorem dirPowerBound_iff_global {D : Set (Cn n)} (hb : Bornology.IsBounded D) {m : ℝ}
    (hm : 0 < m) :
    DirPowerBound m D ↔
      ∃ C : ℝ, 0 < C ∧ ∀ z ∈ D, ∀ v : Cn n, v ≠ 0 →
        dirRadius D z v ≤ C * bdist D z ^ (1 / m) := by
  constructor
  · rintro ⟨C₀, t₀, hC₀, ht₀, hpow⟩
    have ht₀_rpow : 0 < t₀ ^ (1 / m) := Real.rpow_pos_of_pos ht₀ (1 / m)
    refine ⟨max C₀ ((Metric.diam D + 1) / t₀ ^ (1 / m)), lt_max_of_lt_left hC₀, ?_⟩
    intro z hz v hv
    by_cases hlt : bdist D z < t₀
    · refine (hpow z hz hlt v hv).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (bdist_nonneg D z) _)
    · push Not at hlt
      have hdiam : dirRadius D z v ≤ Metric.diam D := dirRadius_le_diam_of_bounded hb hz hv
      have hrpow : t₀ ^ (1 / m) ≤ bdist D z ^ (1 / m) :=
        Real.rpow_le_rpow ht₀.le hlt (by positivity)
      have h1 : Metric.diam D ≤ ((Metric.diam D + 1) / t₀ ^ (1 / m)) * bdist D z ^ (1 / m) := by
        calc Metric.diam D
            ≤ Metric.diam D + 1 := le_add_of_nonneg_right zero_le_one
          _ = ((Metric.diam D + 1) / t₀ ^ (1 / m)) * t₀ ^ (1 / m) :=
              (div_mul_cancel₀ _ ht₀_rpow.ne').symm
          _ ≤ ((Metric.diam D + 1) / t₀ ^ (1 / m)) * bdist D z ^ (1 / m) := by
              refine mul_le_mul_of_nonneg_left hrpow ?_
              have : 0 ≤ Metric.diam D := Metric.diam_nonneg
              positivity
      exact hdiam.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (bdist_nonneg D z) _)))
  · rintro ⟨C, hC, hglob⟩
    exact ⟨C, 1, hC, zero_lt_one, fun z hz _ v hv => hglob z hz v hv⟩

/-- Monotonicity of `DirPowerBound` in the exponent `α = 1 / m`: if `0 < α₁ ≤ α₂`, then a power
bound of exponent `α₂` implies one of exponent `α₁`. -/
lemma DirPowerBound.of_exponent_le {D : Set (Cn n)} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂)
    (h : DirPowerBound (1 / α₂) D) : DirPowerBound (1 / α₁) D := by
  rcases h with ⟨C₀, t₀, hC₀, ht₀, hpow⟩
  refine ⟨C₀, min t₀ 1, hC₀, lt_min ht₀ zero_lt_one, ?_⟩
  intro z hz hzt v hv
  have h1 : bdist D z < t₀ := lt_of_lt_of_le hzt (min_le_left _ _)
  have h2 : bdist D z ≤ 1 := (lt_of_lt_of_le hzt (min_le_right _ _)).le
  refine (hpow z hz h1 v hv).trans ?_
  rw [one_div_one_div, one_div_one_div]
  refine mul_le_mul_of_nonneg_left ?_ hC₀.le
  rcases eq_or_lt_of_le (bdist_nonneg D z) with hb0 | hb_pos
  · rw [← hb0, Real.zero_rpow (by linarith), Real.zero_rpow hα₁.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hb_pos h2 hle

lemma IsMCConvex.pos {m : ℝ} {D : Set (Cn n)} (h : IsMCConvex m D) : 0 < m :=
  h.1

lemma IsMCConvex.isBounded {m : ℝ} {D : Set (Cn n)} (h : IsMCConvex m D) :
    Bornology.IsBounded D :=
  h.2.1

lemma IsMCConvex.isCConvex {m : ℝ} {D : Set (Cn n)} (h : IsMCConvex m D) :
    IsCConvex D :=
  h.2.2.1

lemma IsMCConvex.dirPowerBound {m : ℝ} {D : Set (Cn n)} (h : IsMCConvex m D) :
    DirPowerBound m D :=
  h.2.2.2

/-- The directional index `dirIndex D` is always nonnegative. -/
lemma dirIndex_nonneg (D : Set (Cn n)) : 0 ≤ dirIndex D := by
  unfold dirIndex
  set S := {α : ℝ | 0 < α ∧ DirPowerBound (1 / α) D}
  by_cases hS : S.Nonempty
  · by_cases hbdd : BddAbove S
    · rcases hS with ⟨α, hα⟩
      exact hα.1.le.trans (le_csSup hbdd hα)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]

/-- On any nonempty bounded open set `D ⊆ ℂⁿ` (`n ≥ 1`), every admissible directional exponent
satisfies `α ≤ 1`. -/
lemma bddAbove_dirIndex_set (hn : 1 ≤ n) {D : Set (Cn n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (hne : D.Nonempty) :
    BddAbove {α : ℝ | 0 < α ∧ DirPowerBound (1 / α) D} := by
  refine ⟨1, fun α ⟨hα_pos, C₀, t₀, hC₀, ht₀, hpow⟩ => ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨p, hp⟩ := frontier_nonempty_of_bounded_nonempty hn hb hne
  set η : ℝ := min t₀ (min 1 ((2 * (C₀ + 1)) ^ (-(1 / (α - 1)))))
  have hη_pos : 0 < η := by
    refine lt_min ht₀ (lt_min zero_lt_one ?_)
    exact Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨z, hzD, hzp⟩ := Metric.mem_closure_iff.mp hp.1 η hη_pos
  rw [dist_comm] at hzp
  have hbd_le : bdist D z ≤ dist z p := Metric.infDist_le_dist_of_mem hp
  have hbd_lt : bdist D z < η := lt_of_le_of_lt hbd_le hzp
  have hbd_pos : 0 < bdist D z := by
    have hz_not_fr : z ∉ frontier D := by
      intro hzfr
      apply hzfr.2
      rwa [hD.interior_eq]
    rcases eq_or_lt_of_le (bdist_nonneg D z) with h0 | hpos
    · exfalso
      exact hz_not_fr ((isClosed_frontier.mem_iff_infDist_zero ⟨p, hp⟩).mpr h0.symm)
    · exact hpos
  let v : Cn n := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hv : v ≠ 0 := by
    intro hv0
    have : ‖v‖ = 0 := by simp [hv0]
    simp [v] at this
  have h1 : bdist D z ≤ dirRadius D z v := bdist_le_dirRadius_of_bounded hD hb hzD hv
  have h2 : dirRadius D z v ≤ C₀ * bdist D z ^ α := by
    simpa [one_div_one_div] using hpow z hzD (lt_of_lt_of_le hbd_lt (min_le_left _ _)) v hv
  have hle : bdist D z ≤ C₀ * bdist D z ^ α := h1.trans h2
  have hsub : 0 < α - 1 := by linarith
  have hrpow_eq : bdist D z * bdist D z ^ (α - 1) = bdist D z ^ α := by
    rw [← Real.rpow_one_add' hbd_pos.le (by linarith)]
    ring_nf
  have hmul : 1 ≤ C₀ * bdist D z ^ (α - 1) := by
    have : bdist D z * 1 ≤ bdist D z * (C₀ * bdist D z ^ (α - 1)) := by
      calc bdist D z * 1 = bdist D z := mul_one _
        _ ≤ C₀ * bdist D z ^ α := hle
        _ = bdist D z * (C₀ * bdist D z ^ (α - 1)) := by rw [← hrpow_eq]; ring
    exact le_of_mul_le_mul_left this hbd_pos
  have hbd_bound : bdist D z < (2 * (C₀ + 1)) ^ (-(1 / (α - 1))) :=
    lt_of_lt_of_le hbd_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hrpow_lt : bdist D z ^ (α - 1) < (2 * (C₀ + 1))⁻¹ := by
    calc bdist D z ^ (α - 1)
        < ((2 * (C₀ + 1)) ^ (-(1 / (α - 1)))) ^ (α - 1) :=
          Real.rpow_lt_rpow hbd_pos.le hbd_bound hsub
      _ = (2 * (C₀ + 1)) ^ (-1 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]
          congr 1
          field_simp [hsub.ne']
      _ = (2 * (C₀ + 1))⁻¹ := Real.rpow_neg_one _
  have hC_lt : C₀ * bdist D z ^ (α - 1) < 1 / 2 := by
    calc C₀ * bdist D z ^ (α - 1)
        < (C₀ + 1) * (2 * (C₀ + 1))⁻¹ := by
          have : C₀ * bdist D z ^ (α - 1) < C₀ * (2 * (C₀ + 1))⁻¹ :=
            mul_lt_mul_of_pos_left hrpow_lt hC₀
          refine this.trans_le ?_
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by
          have hpos2 : (C₀ + 1) ≠ 0 := by linarith
          field_simp [hpos2]
  linarith

lemma le_dirIndex (hn : 1 ≤ n) {D : Set (Cn n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hne : D.Nonempty) {α : ℝ} (hα : 0 < α) (hpow : DirPowerBound (1 / α) D) :
    α ≤ dirIndex D :=
  le_csSup (bddAbove_dirIndex_set hn hD hb hne) ⟨hα, hpow⟩

/-! ### Local defining functions, `C^k` / smooth boundaries, and Lipschitz boundaries -/

lemma IsLocalDefiningFunction.differentiableAt {k : WithTop ℕ∞} {Ω : Set (Cn n)} {p : Cn n}
    {ρ : Cn n → ℝ} (h : IsLocalDefiningFunction k Ω p ρ) : DifferentiableAt ℝ ρ p := by
  rcases h with ⟨_, _, _, _, hdf⟩
  by_contra hnd
  exact hdf (fderiv_zero_of_not_differentiableAt hnd)

lemma IsLocalDefiningFunction.continuousAt {k : WithTop ℕ∞} {Ω : Set (Cn n)} {p : Cn n}
    {ρ : Cn n → ℝ} (h : IsLocalDefiningFunction k Ω p ρ) : ContinuousAt ρ p :=
  h.differentiableAt.continuousAt

/-- Every local defining function for `Ω` at `p ∈ frontier Ω` vanishes at `p`. -/
theorem IsLocalDefiningFunction.apply_eq_zero {k : WithTop ℕ∞} {Ω : Set (Cn n)} {p : Cn n}
    {ρ : Cn n → ℝ} (h : IsLocalDefiningFunction k Ω p ρ) (hp : p ∈ frontier Ω) :
    ρ p = 0 := by
  have hcont : ContinuousAt ρ p := h.continuousAt
  rcases h with ⟨U, hU, _, hiff, _⟩
  have hle : ρ p ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hpos_nhds : ∀ᶠ x in 𝓝 p, 0 < ρ x := hcont.eventually (Ioi_mem_nhds hpos)
    have hmem_nhds : ∀ᶠ x in 𝓝 p, x ∉ Ω := by
      filter_upwards [hU, hpos_nhds] with x hxU hxpos hxΩ
      exact asymm hxpos ((hiff x hxU).mp hxΩ)
    obtain ⟨V, hV_sub, hV_open, hpV⟩ := mem_nhds_iff.mp hmem_nhds
    obtain ⟨x, hxV, hxΩ⟩ := mem_closure_iff.mp hp.1 V hV_open hpV
    exact hV_sub hxV hxΩ
  have hge : 0 ≤ ρ p := by
    by_contra hneg
    push Not at hneg
    have hneg_nhds : ∀ᶠ x in 𝓝 p, ρ x < 0 := hcont.eventually (Iio_mem_nhds hneg)
    have hΩ_nhds : Ω ∈ 𝓝 p := by
      filter_upwards [hU, hneg_nhds] with x hxU hxneg
      exact (hiff x hxU).mpr hxneg
    exact hp.2 (mem_interior_iff_mem_nhds.mpr hΩ_nhds)
  exact le_antisymm hle hge

/-- Under `IsLocalDefiningFunction k Ω p ρ`, `p` lies on `frontier Ω` iff `ρ p = 0`. -/
theorem IsLocalDefiningFunction.mem_frontier_iff {k : WithTop ℕ∞} {Ω : Set (Cn n)} {p : Cn n}
    {ρ : Cn n → ℝ} (h : IsLocalDefiningFunction k Ω p ρ) :
    p ∈ frontier Ω ↔ ρ p = 0 := by
  refine ⟨h.apply_eq_zero, fun hp0 => ?_⟩
  have hdiff : DifferentiableAt ℝ ρ p := h.differentiableAt
  rcases h with ⟨U, hU, _, hiff, hdf⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw⟩ : ∃ w : Cn n, fderiv ℝ ρ p w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdf (ContinuousLinearMap.ext hall)
    set v : Cn n := if 0 < fderiv ℝ ρ p w then -w else w
    have hv_neg : fderiv ℝ ρ p v < 0 := by
      dsimp [v]
      split_ifs with hpos
      · rw [map_neg]
        linarith
      · exact lt_of_le_of_ne (le_of_not_gt hpos) hw
    have hv_ne : v ≠ 0 := by
      intro hv0
      simp [hv0] at hv_neg
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    set c : ℝ := (-fderiv ℝ ρ p v) / (2 * ‖v‖)
    have hc_pos : 0 < c := div_pos (by linarith) (by positivity)
    have ho : ∀ᶠ x in 𝓝 p, ‖ρ x - ρ p - fderiv ℝ ρ p (x - p)‖ ≤ c * ‖x - p‖ :=
      hdiff.hasFDerivAt.isLittleO.bound hc_pos
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU ho)
    rw [Metric.mem_closure_iff]
    intro ε hε
    set t : ℝ := min (δ / (2 * ‖v‖)) (ε / (2 * ‖v‖))
    have ht_pos : 0 < t := lt_min (div_pos hδ_pos (by positivity)) (div_pos hε (by positivity))
    have htv_δ : ‖t • v‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖v‖ ≤ (δ / (2 * ‖v‖)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hv_norm_pos.le
        _ = δ / 2 := by field_simp [hv_norm_pos.ne']
        _ < δ := half_lt_self hδ_pos
    have htv_ε : ‖t • v‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖v‖ ≤ (ε / (2 * ‖v‖)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hv_norm_pos.le
        _ = ε / 2 := by field_simp [hv_norm_pos.ne']
        _ < ε := half_lt_self hε
    have hx_ball : p + t • v ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact htv_δ
    rcases hball hx_ball with ⟨hxU, hxo⟩
    dsimp at hxo
    have htv_norm : ‖t • v‖ = t * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, hp0, sub_zero, htv_norm] at hxo
    have hcmul : c * (t * ‖v‖) = t * (-fderiv ℝ ρ p v) / 2 := by
      dsimp [c]
      field_simp [hv_norm_pos.ne']
    have hρ_lt : ρ (p + t • v) < 0 := by
      have h1 := (abs_le.mp hxo).2
      have h2 : t * fderiv ℝ ρ p v < 0 := mul_neg_of_pos_of_neg ht_pos hv_neg
      linarith
    refine ⟨p + t • v, (hiff _ hxU).mpr hρ_lt, ?_⟩
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
    exact htv_ε
  · intro hp_int
    have hpΩ : p ∈ Ω := interior_subset hp_int
    have hplt : ρ p < 0 := (hiff p (mem_of_mem_nhds hU)).mp hpΩ
    linarith

/-- On an open sub-neighborhood `V ⊆ U` of `p`, a local defining function `ρ` is `C^k`, cuts out
`Ω`, and vanishes at every frontier point in `V`. -/
theorem IsLocalDefiningFunction.exists_open_nhds {k : WithTop ℕ∞} {Ω : Set (Cn n)} {p : Cn n}
    {ρ : Cn n → ℝ} (h : IsLocalDefiningFunction k Ω p ρ) :
    ∃ V : Set (Cn n), IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ k ρ V ∧
      (∀ x ∈ V, x ∈ Ω ↔ ρ x < 0) ∧ (∀ x ∈ V, x ∈ frontier Ω → ρ x = 0) := by
  rcases h with ⟨U, hU, hcd, hiff, _⟩
  obtain ⟨V, hVU, hV_open, hpV⟩ := mem_nhds_iff.mp hU
  refine ⟨V, hV_open, hpV, hcd.mono hVU, fun x hx => hiff x (hVU hx), ?_⟩
  intro x hxV hxfr
  have hcont_x : ContinuousAt ρ x :=
    (hcd.continuousOn.mono hVU).continuousAt (hV_open.mem_nhds hxV)
  have hle : ρ x ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hev : ∀ᶠ y in 𝓝 x, y ∈ V ∧ 0 < ρ y :=
      Filter.inter_mem (hV_open.mem_nhds hxV) (hcont_x.eventually (Ioi_mem_nhds hpos))
    obtain ⟨W, hW_sub, hW_open, hxW⟩ := mem_nhds_iff.mp hev
    obtain ⟨y, hyW, hyΩ⟩ := mem_closure_iff.mp hxfr.1 W hW_open hxW
    rcases hW_sub hyW with ⟨hyV, hypos⟩
    exact asymm hypos ((hiff y (hVU hyV)).mp hyΩ)
  have hge : 0 ≤ ρ x := by
    by_contra hneg
    push Not at hneg
    have hΩ_nhds : Ω ∈ 𝓝 x := by
      filter_upwards [hV_open.mem_nhds hxV, hcont_x.eventually (Iio_mem_nhds hneg)] with y hyV hyneg
      exact (hiff y (hVU hyV)).mpr hyneg
    exact hxfr.2 (mem_interior_iff_mem_nhds.mpr hΩ_nhds)
  exact le_antisymm hle hge

/-- Monotonicity of `IsLocalDefiningFunction` in the regularity order `k`. -/
lemma IsLocalDefiningFunction.mono {k₁ k₂ : WithTop ℕ∞} (hle : k₁ ≤ k₂) {Ω : Set (Cn n)}
    {p : Cn n} {ρ : Cn n → ℝ} (h : IsLocalDefiningFunction k₂ Ω p ρ) :
    IsLocalDefiningFunction k₁ Ω p ρ := by
  rcases h with ⟨U, hU, hcd, hiff, hdf⟩
  exact ⟨U, hU, hcd.of_le hle, hiff, hdf⟩

/-- Monotonicity of `HasCkBoundary` in the regularity order `k`. -/
theorem HasCkBoundary.mono {k₁ k₂ : WithTop ℕ∞} (hle : k₁ ≤ k₂) {Ω : Set (Cn n)}
    (h : HasCkBoundary k₂ Ω) : HasCkBoundary k₁ Ω := by
  intro p hp
  rcases h p hp with ⟨ρ, hρ⟩
  exact ⟨ρ, hρ.mono hle⟩

/-- Smooth boundary (`C^∞`) implies `C^k` boundary for every `k ≤ ∞` (`k ≠ ω`). -/
theorem HasSmoothBoundary.hasCkBoundary_of_le {k : WithTop ℕ∞} (hk : k ≤ ∞) {Ω : Set (Cn n)}
    (h : HasSmoothBoundary Ω) : HasCkBoundary k Ω :=
  HasCkBoundary.mono hk h

/-- Smooth boundary (`C^∞`) implies `C^k` boundary for every `k : ℕ`. -/
theorem HasSmoothBoundary.hasCkBoundary {Ω : Set (Cn n)} (h : HasSmoothBoundary Ω) (k : ℕ) :
    HasCkBoundary k Ω :=
  h.hasCkBoundary_of_le (WithTop.coe_le_coe.mpr le_top)

/-- Smooth boundary (`C^∞`) implies `C^k` boundary for every `k : ℕ∞`. -/
theorem HasSmoothBoundary.hasCkBoundary_enat {Ω : Set (Cn n)} (h : HasSmoothBoundary Ω) (k : ℕ∞) :
    HasCkBoundary k Ω :=
  h.hasCkBoundary_of_le (WithTop.coe_le_coe.mpr le_top)

/-- In any Lipschitz boundary chart centered at `p ∈ frontier Ω`, the graph function satisfies
`g p = 0`. -/
lemma lipschitzChart_apply_eq_zero {Ω : Set (Cn n)} {p e : Cn n} {r : ℝ} {g : Cn n → ℝ}
    {K : ℝ≥0} (hp : p ∈ frontier Ω) (hr : 0 < r) (he : ‖e‖ = 1) (hLip : LipschitzWith K g)
    (hinv : ∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • e) = g x)
    (hchart : ∀ x ∈ Metric.ball p r, x ∈ Ω ↔ g x < (⟪e, x - p⟫_ℂ).re) :
    g p = 0 := by
  have hle : g p ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hcont : Continuous (fun x : Cn n => (⟪e, x - p⟫_ℂ).re - g x) := by
      have h1 : Continuous (fun x : Cn n => (⟪e, x - p⟫_ℂ).re) :=
        Complex.continuous_re.comp ((continuous_const.inner (continuous_id.sub continuous_const)))
      exact h1.sub hLip.continuous
    have hp_neg : (⟪e, p - p⟫_ℂ).re - g p < 0 := by simp [hpos]
    have hev : ∀ᶠ x in 𝓝 p, x ∈ Metric.ball p r ∧ (⟪e, x - p⟫_ℂ).re - g x < 0 :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
        (hcont.continuousAt.eventually (Iio_mem_nhds hp_neg))
    obtain ⟨V, hV_sub, hV_open, hpV⟩ := mem_nhds_iff.mp hev
    obtain ⟨x, hxV, hxΩ⟩ := mem_closure_iff.mp hp.1 V hV_open hpV
    rcases hV_sub hxV with ⟨hxball, hxlt⟩
    have := (hchart x hxball).mp hxΩ
    linarith
  have hge : 0 ≤ g p := by
    by_contra hneg
    push Not at hneg
    have hcont : Continuous (fun x : Cn n => g x - (⟪e, x - p⟫_ℂ).re) := by
      have h1 : Continuous (fun x : Cn n => (⟪e, x - p⟫_ℂ).re) :=
        Complex.continuous_re.comp ((continuous_const.inner (continuous_id.sub continuous_const)))
      exact hLip.continuous.sub h1
    have hp_neg : g p - (⟪e, p - p⟫_ℂ).re < 0 := by simp [hneg]
    have hΩ_nhds : Ω ∈ 𝓝 p := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr),
        hcont.continuousAt.eventually (Iio_mem_nhds hp_neg)] with x hxball hxlt
      exact (hchart x hxball).mpr (by linarith)
    exact hp.2 (mem_interior_iff_mem_nhds.mpr hΩ_nhds)
  have _ := hinv
  have _ := he
  exact le_antisymm hle hge

/-- Along the inward unit vector `e` of a Lipschitz boundary chart at `p ∈ frontier Ω`,
`p + t • e ∈ Ω` for `0 < t < r` and `p + t • e ∉ Ω` for `-r < t ≤ 0`. -/
lemma lipschitzChart_line_mem_iff {Ω : Set (Cn n)} {p e : Cn n} {r : ℝ} {g : Cn n → ℝ}
    {K : ℝ≥0} (hp : p ∈ frontier Ω) (hr : 0 < r) (he : ‖e‖ = 1) (hLip : LipschitzWith K g)
    (hinv : ∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • e) = g x)
    (hchart : ∀ x ∈ Metric.ball p r, x ∈ Ω ↔ g x < (⟪e, x - p⟫_ℂ).re)
    {t : ℝ} (ht : |t| < r) :
    p + (t : ℂ) • e ∈ Ω ↔ 0 < t := by
  have hgp : g p = 0 := lipschitzChart_apply_eq_zero hp hr he hLip hinv hchart
  have hball : p + (t : ℂ) • e ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, he, mul_one]
    exact ht
  rw [hchart _ hball, hinv p t, hgp, add_sub_cancel_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, he]
  simp

lemma IsLipschitzBoundaryChart.pos {Ω : Set (Cn n)} {p e : Cn n} {r : ℝ} {K : ℝ≥0}
    (h : IsLipschitzBoundaryChart Ω p e r K) : 0 < r :=
  h.1

lemma IsLipschitzBoundaryChart.norm_e {Ω : Set (Cn n)} {p e : Cn n} {r : ℝ} {K : ℝ≥0}
    (h : IsLipschitzBoundaryChart Ω p e r K) : ‖e‖ = 1 :=
  h.2.1

lemma IsLipschitzBoundaryChart.mono_radius {Ω : Set (Cn n)} {p e : Cn n} {r r' : ℝ} {K : ℝ≥0}
    (h : IsLipschitzBoundaryChart Ω p e r K) (hr'_pos : 0 < r') (hr' : r' ≤ r) :
    IsLipschitzBoundaryChart Ω p e r' K := by
  rcases h with ⟨_, he, g, hLip, hinv, hchart⟩
  exact ⟨hr'_pos, he, g, hLip, hinv, fun x hx => hchart x (Metric.ball_subset_ball hr' hx)⟩

lemma IsLipschitzBoundaryChart.mono_lip {Ω : Set (Cn n)} {p e : Cn n} {r : ℝ} {K K' : ℝ≥0}
    (h : IsLipschitzBoundaryChart Ω p e r K) (hK : K ≤ K') :
    IsLipschitzBoundaryChart Ω p e r K' := by
  rcases h with ⟨hr, he, g, hLip, hinv, hchart⟩
  exact ⟨hr, he, g, hLip.weaken hK, hinv, hchart⟩

lemma IsLipschitzBoundaryChart.mono {Ω : Set (Cn n)} {p e : Cn n} {r r' : ℝ} {K K' : ℝ≥0}
    (h : IsLipschitzBoundaryChart Ω p e r K) (hr'_pos : 0 < r') (hr' : r' ≤ r) (hK : K ≤ K') :
    IsLipschitzBoundaryChart Ω p e r' K' :=
  (h.mono_radius hr'_pos hr').mono_lip hK

lemma IsLipschitzBoundaryChart.line_mem_iff {Ω : Set (Cn n)} {p e : Cn n} {r : ℝ} {K : ℝ≥0}
    (h : IsLipschitzBoundaryChart Ω p e r K) (hp : p ∈ frontier Ω) {t : ℝ} (ht : |t| < r) :
    p + (t : ℂ) • e ∈ Ω ↔ 0 < t := by
  rcases h with ⟨hr, he, g, hLip, hinv, hchart⟩
  exact lipschitzChart_line_mem_iff hp hr he hLip hinv hchart ht

/-- Recentering a Lipschitz boundary chart from `p` to any point `q` with `dist q p + r' ≤ r`
preserves the inward direction `e` and Lipschitz constant `K`. -/
lemma IsLipschitzBoundaryChart.recenter {Ω : Set (Cn n)} {p q e : Cn n} {r r' : ℝ} {K : ℝ≥0}
    (h : IsLipschitzBoundaryChart Ω p e r K) (hr'_pos : 0 < r') (hdist : dist q p + r' ≤ r) :
    IsLipschitzBoundaryChart Ω q e r' K := by
  rcases h with ⟨_, he, g, hLip, hinv, hchart⟩
  refine ⟨hr'_pos, he, fun x => g x - (⟪e, q - p⟫_ℂ).re, ?_, ?_, ?_⟩
  · intro x y
    have hed : edist (g x - (⟪e, q - p⟫_ℂ).re) (g y - (⟪e, q - p⟫_ℂ).re) = edist (g x) (g y) := by
      simp only [edist_dist, Real.dist_eq]
      ring_nf
    rw [hed]
    exact hLip x y
  · exact fun x t => congrArg (fun u => u - (⟪e, q - p⟫_ℂ).re) (hinv x t)
  · intro x hx
    have hx_ball : x ∈ Metric.ball p r := by
      rw [Metric.mem_ball] at hx ⊢
      linarith [dist_triangle x q p]
    have hre : (⟪e, x - p⟫_ℂ).re - (⟪e, q - p⟫_ℂ).re = (⟪e, x - q⟫_ℂ).re := by
      rw [← Complex.sub_re, ← inner_sub_right]
      have hsub : x - p - (q - p) = x - q := by abel
      rw [hsub]
    rw [hchart x hx_ball, ← sub_lt_sub_iff_right (⟪e, q - p⟫_ℂ).re, hre]

theorem hasLipschitzBoundary_iff (Ω : Set (Cn n)) :
    HasLipschitzBoundary Ω ↔
      ∀ p ∈ frontier Ω, ∃ (r : ℝ) (e : Cn n) (K : ℝ≥0), IsLipschitzBoundaryChart Ω p e r K := by
  unfold HasLipschitzBoundary IsLipschitzBoundaryChart
  refine forall₂_congr fun _ _ => ?_
  constructor
  · rintro ⟨r, hr, e, he, g, K, hLip, hinv, hchart⟩
    exact ⟨r, e, K, hr, he, g, hLip, hinv, hchart⟩
  · rintro ⟨r, e, K, hr, he, g, hLip, hinv, hchart⟩
    exact ⟨r, hr, e, he, g, K, hLip, hinv, hchart⟩

lemma HasLipschitzBoundary.exists_isLipschitzBoundaryChart {Ω : Set (Cn n)}
    (h : HasLipschitzBoundary Ω) {p : Cn n} (hp : p ∈ frontier Ω) :
    ∃ (r : ℝ) (e : Cn n) (K : ℝ≥0), IsLipschitzBoundaryChart Ω p e r K :=
  (hasLipschitzBoundary_iff Ω).mp h p hp

/-- On any domain with compact frontier and `HasLipschitzBoundary Ω`, a finite half-radius ball
subcover yields a uniform chart radius `r_chart > 0` and Lipschitz constant `K` valid at every
boundary point `p ∈ frontier Ω` (paper, §5.1). -/
theorem HasLipschitzBoundary.exists_uniform_chart_of_isCompact {Ω : Set (Cn n)}
    (hK : IsCompact (frontier Ω)) (hL : HasLipschitzBoundary Ω) :
    ∃ (r_chart : ℝ) (K : ℝ≥0), 0 < r_chart ∧
      ∀ p ∈ frontier Ω, ∃ e : Cn n, IsLipschitzBoundaryChart Ω p e r_chart K := by
  by_cases hfr : (frontier Ω).Nonempty
  · have hloc := (hasLipschitzBoundary_iff Ω).mp hL
    choose! rOf eOf KOf hchartOf using hloc
    have hnhds : ∀ p ∈ frontier Ω, Metric.ball p (rOf p / 2) ∈ 𝓝 p := fun p hp =>
      Metric.ball_mem_nhds p (half_pos (hchartOf p hp).pos)
    obtain ⟨t, ht_fr, ht_cov⟩ := hK.elim_nhds_subcover (fun p => Metric.ball p (rOf p / 2)) hnhds
    have ht_ne : t.Nonempty := by
      rcases hfr with ⟨p₀, hp₀⟩
      rcases Set.mem_iUnion₂.mp (ht_cov hp₀) with ⟨p, hpt, _⟩
      exact ⟨p, hpt⟩
    have hr_pos : 0 < t.inf' ht_ne (fun p => rOf p / 2) :=
      (Finset.lt_inf'_iff ht_ne).mpr fun p hpt => half_pos (hchartOf p (ht_fr p hpt)).pos
    refine ⟨t.inf' ht_ne (fun p => rOf p / 2), t.sup KOf, hr_pos, fun q hq => ?_⟩
    rcases Set.mem_iUnion₂.mp (ht_cov hq) with ⟨p, hpt, hq_ball⟩
    have hp_fr : p ∈ frontier Ω := ht_fr p hpt
    have hdist : dist q p + rOf p / 2 ≤ rOf p := by
      linarith [Metric.mem_ball.mp hq_ball]
    have hrec : IsLipschitzBoundaryChart Ω q (eOf p) (rOf p / 2) (KOf p) :=
      (hchartOf p hp_fr).recenter (half_pos (hchartOf p hp_fr).pos) hdist
    exact ⟨eOf p, hrec.mono hr_pos (Finset.inf'_le _ hpt) (Finset.le_sup hpt)⟩
  · exact ⟨1, 0, zero_lt_one, fun p hp => False.elim (hfr ⟨p, hp⟩)⟩

/-- Uniform Lipschitz boundary chart radius `r_chart > 0` and Lipschitz constant `K` on any bounded
set `Ω ⊂ ℂⁿ` satisfying `HasLipschitzBoundary Ω`. -/
theorem HasLipschitzBoundary.exists_uniform_chart {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω) :
    ∃ (r_chart : ℝ) (K : ℝ≥0), 0 < r_chart ∧
      ∀ p ∈ frontier Ω, ∃ e : Cn n, IsLipschitzBoundaryChart Ω p e r_chart K := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  rcases hb.subset_closedBall (0 : Cn n) with ⟨R, hR⟩
  have hK : IsCompact (frontier Ω) :=
    (isCompact_closedBall (0 : Cn n) R).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal hR Metric.isClosed_closedBall))
  exact hL.exists_uniform_chart_of_isCompact hK

lemma IsAdmissibleFrame.mono {Ω : Set (Cn n)} {r r' : ℝ} {K K' : ℝ≥0} {p e : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r K p e ℓ v)
    (hr'_pos : 0 < r') (hr' : r' ≤ r) (hK : K ≤ K') :
    IsAdmissibleFrame Ω r' K' p e ℓ v :=
  ⟨h.1, h.2.1.mono hr'_pos hr' hK, h.2.2⟩

lemma IsAdmissibleFrame.line_mem_iff {Ω : Set (Cn n)} {r_chart : ℝ} {K : ℝ≥0} {p e : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r_chart K p e ℓ v) {t : ℝ}
    (ht : |t| < r_chart) :
    p + (t : ℂ) • e ∈ Ω ↔ 0 < t :=
  h.lipschitzBoundaryChart.line_mem_iff h.mem_frontier ht

/-- Every admissible frame satisfies `ℓ e ≠ 0` automatically because `p + (r_chart / 2) • e ∈ Ω`. -/
lemma IsAdmissibleFrame.ell_e_ne_zero {Ω : Set (Cn n)} {r_chart : ℝ} {K : ℝ≥0} {p e : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r_chart K p e ℓ v) :
    ℓ e ≠ 0 := by
  have ht_pos : 0 < r_chart / 2 := half_pos h.r_chart_pos
  have ht_abs : |r_chart / 2| < r_chart := by
    rw [abs_of_pos ht_pos]
    exact half_lt_self h.r_chart_pos
  exact h.apply_e_ne_zero ((h.line_mem_iff ht_abs).mpr ht_pos)

/-! ### Signed distance, tubular neighbourhoods, real gradient, and normal collar -/

@[simp]
lemma abs_signedDist (Ω : Set (Cn n)) (x : Cn n) : |signedDist Ω x| = bdist Ω x := by
  unfold signedDist
  split_ifs <;> simp [bdist, abs_of_nonneg Metric.infDist_nonneg]

lemma tubularNbhd_of_frontier_eq_empty {Ω : Set (Cn n)} (hfr : frontier Ω = ∅) (r : ℝ) :
    tubularNbhd Ω r = ∅ := by
  ext x
  simp [tubularNbhd, hfr]

lemma tubularNbhd_eq_bdist (Ω : Set (Cn n)) (r : ℝ) :
    tubularNbhd Ω r = {x : Cn n | (frontier Ω).Nonempty ∧ bdist Ω x < r} := by
  ext x
  simp [tubularNbhd, abs_signedDist]

lemma tubularNbhd_eq_bdist_of_nonempty {Ω : Set (Cn n)} (hfr : (frontier Ω).Nonempty) (r : ℝ) :
    tubularNbhd Ω r = {x : Cn n | bdist Ω x < r} := by
  ext x
  simp [tubularNbhd, abs_signedDist, hfr]

@[simp]
lemma mem_tubularNbhd_iff (Ω : Set (Cn n)) (r : ℝ) (x : Cn n) :
    x ∈ tubularNbhd Ω r ↔ (frontier Ω).Nonempty ∧ bdist Ω x < r := by
  rw [tubularNbhd_eq_bdist]
  rfl

lemma isOpen_tubularNbhd (Ω : Set (Cn n)) (r : ℝ) : IsOpen (tubularNbhd Ω r) := by
  by_cases hfr : (frontier Ω).Nonempty
  · rw [tubularNbhd_eq_bdist_of_nonempty hfr]
    exact isOpen_lt (Metric.continuous_infDist_pt (frontier Ω)) continuous_const
  · rw [tubularNbhd_of_frontier_eq_empty (Set.not_nonempty_iff_eq_empty.mp hfr)]
    exact isOpen_empty

lemma signedDist_eq_zero_of_mem_frontier {Ω : Set (Cn n)} {p : Cn n} (hp : p ∈ frontier Ω) :
    signedDist Ω p = 0 := by
  have hb0 : bdist Ω p = 0 := Metric.infDist_zero_of_mem hp
  simp [signedDist, hp.1, hb0]

lemma frontier_subset_tubularNbhd {Ω : Set (Cn n)} {r : ℝ} (hr : 0 < r) :
    frontier Ω ⊆ tubularNbhd Ω r := by
  intro p hp
  rw [mem_tubularNbhd_iff]
  exact ⟨⟨p, hp⟩, by simpa [bdist, Metric.infDist_zero_of_mem hp] using hr⟩

lemma tubularNbhd_mem_nhds {Ω : Set (Cn n)} {r : ℝ} (hr : 0 < r) {p : Cn n}
    (hp : p ∈ frontier Ω) : tubularNbhd Ω r ∈ 𝓝 p :=
  (isOpen_tubularNbhd Ω r).mem_nhds (frontier_subset_tubularNbhd hr hp)

lemma signedDist_eq_zero_iff {Ω : Set (Cn n)} (hfr : (frontier Ω).Nonempty) (x : Cn n) :
    signedDist Ω x = 0 ↔ x ∈ frontier Ω := by
  rw [← abs_eq_zero, abs_signedDist, bdist,
    ← isClosed_frontier.mem_iff_infDist_zero hfr]

lemma signedDist_neg_iff {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hfr : (frontier Ω).Nonempty)
    (x : Cn n) : signedDist Ω x < 0 ↔ x ∈ Ω := by
  unfold signedDist
  split_ifs with hcl
  · rw [neg_lt_zero]
    constructor
    · intro hpos
      have hx_not_fr : x ∉ frontier Ω := by
        rw [isClosed_frontier.mem_iff_infDist_zero hfr]
        exact hpos.ne'
      have hx_int : x ∈ interior Ω := by
        by_contra hni
        exact hx_not_fr ⟨hcl, hni⟩
      exact interior_subset hx_int
    · intro hxΩ
      have hx_not_fr : x ∉ frontier Ω := by
        intro h
        apply h.2
        rwa [hΩ.interior_eq]
      rcases eq_or_lt_of_le (bdist_nonneg Ω x) with h0 | hpos
      · exfalso
        exact hx_not_fr ((isClosed_frontier.mem_iff_infDist_zero hfr).mpr h0.symm)
      · exact hpos
  · constructor
    · intro hlt
      exfalso
      linarith [bdist_nonneg Ω x]
    · intro hxΩ
      exact False.elim (hcl (subset_closure hxΩ))

lemma signedDist_pos_iff {Ω : Set (Cn n)} (hfr : (frontier Ω).Nonempty) (x : Cn n) :
    0 < signedDist Ω x ↔ x ∉ closure Ω := by
  unfold signedDist
  split_ifs with hcl
  · constructor
    · intro hpos
      linarith [bdist_nonneg Ω x]
    · intro hncl
      exact False.elim (hncl hcl)
  · refine ⟨fun _ => hcl, fun _ => ?_⟩
    have hx_not_fr : x ∉ frontier Ω := fun h => hcl h.1
    rcases eq_or_lt_of_le (bdist_nonneg Ω x) with h0 | hpos
    · exfalso
      exact hx_not_fr ((isClosed_frontier.mem_iff_infDist_zero hfr).mpr h0.symm)
    · exact hpos

private lemma ofLp_sum {ι : Type*} (s : Finset ι) (f : ι → Cn n) (k : Fin n) :
    (∑ j ∈ s, f j).ofLp k = ∑ j ∈ s, (f j).ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Coordinates of `realLinearToVec L` in `ℂⁿ`. -/
lemma realLinearToVec_ofLp (L : Cn n →L[ℝ] ℝ) (k : Fin n) :
    (realLinearToVec L).ofLp k =
      (L (EuclideanSpace.single k 1) : ℂ) +
        (L (EuclideanSpace.single k Complex.I) : ℂ) * Complex.I := by
  unfold realLinearToVec
  rw [ofLp_sum]
  simp [Finset.sum_add_distrib]

/-- Riesz representation property of `realLinearToVec`: `Re ⟪realLinearToVec L, w⟫_ℂ = L w`. -/
theorem re_inner_realLinearToVec (L : Cn n →L[ℝ] ℝ) (w : Cn n) :
    (⟪realLinearToVec L, w⟫_ℂ).re = L w := by
  have hw_decomp : w = ∑ j : Fin n,
      (((w.ofLp j).re : ℝ) • EuclideanSpace.single j (1 : ℂ) +
        ((w.ofLp j).im : ℝ) • EuclideanSpace.single j Complex.I) := by
    ext k
    rw [eq_comm, ofLp_sum]
    simp [Finset.sum_add_distrib]
  conv_rhs => rw [hw_decomp, map_sum]
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [realLinearToVec_ofLp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp [mul_add]

@[simp]
lemma realLinearToVec_zero : realLinearToVec (0 : Cn n →L[ℝ] ℝ) = 0 := by
  simp [realLinearToVec]

lemma realLinearToVec_eq_zero_iff (L : Cn n →L[ℝ] ℝ) : realLinearToVec L = 0 ↔ L = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => by simp [h0]⟩
  ext w
  rw [← re_inner_realLinearToVec, h0, inner_zero_left, Complex.zero_re, zero_apply]

/-- Defining property of `realGrad`: `Re ⟪realGrad f x, w⟫_ℂ = fderiv ℝ f x w`. -/
theorem re_inner_realGrad (f : Cn n → ℝ) (x w : Cn n) :
    (⟪realGrad f x, w⟫_ℂ).re = fderiv ℝ f x w :=
  re_inner_realLinearToVec (fderiv ℝ f x) w

lemma realGrad_eq_zero_of_not_differentiableAt {f : Cn n → ℝ} {x : Cn n}
    (h : ¬ DifferentiableAt ℝ f x) : realGrad f x = 0 := by
  simp [realGrad, fderiv_zero_of_not_differentiableAt h]

@[simp]
lemma normalCollarPt_zero (Ω : Set (Cn n)) (p : Cn n) : normalCollarPt Ω p 0 = p := by
  simp [normalCollarPt]

@[simp]
lemma normalCollarMap_zero (Ω : Set (Cn n)) (r₀ : ℝ) (p : Cn n) :
    normalCollarMap Ω r₀ p 0 = normalCollarPt Ω p r₀ := by
  simp [normalCollarMap]

/-- `realLinearToVec` packaged as a continuous `ℝ`-linear map `(Cn n →L[ℝ] ℝ) →L[ℝ] Cn n`. -/
noncomputable def realLinearToVecCLM : (Cn n →L[ℝ] ℝ) →L[ℝ] Cn n :=
  ∑ j : Fin n,
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℂ))).smulRight
        (EuclideanSpace.single j (1 : ℂ)) +
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j Complex.I)).smulRight
        (EuclideanSpace.single j Complex.I))

@[simp]
lemma realLinearToVecCLM_apply (L : Cn n →L[ℝ] ℝ) :
    realLinearToVecCLM L = realLinearToVec L := by
  simp [realLinearToVecCLM, realLinearToVec, Complex.coe_smul]

/-- If `signedDist Ω` is `C^k` (`k ≥ 2`) on `tubularNbhd Ω r₀`, then `outwardUnitNormal Ω` is
`C¹` on `tubularNbhd Ω r₀`, hence `ℝ`-differentiable at every `p ∈ frontier Ω` when `r₀ > 0`. -/
lemma contDiffOn_outwardUnitNormal {k : WithTop ℕ∞} (hk : (2 : WithTop ℕ∞) ≤ k)
    {Ω : Set (Cn n)} {r₀ : ℝ}
    (hcd : ContDiffOn ℝ k (signedDist Ω) (tubularNbhd Ω r₀)) :
    ContDiffOn ℝ 1 (outwardUnitNormal Ω) (tubularNbhd Ω r₀) := by
  have h1 : ContDiffOn ℝ 2 (signedDist Ω) (tubularNbhd Ω r₀) := hcd.of_le hk
  have hfderiv : ContDiffOn ℝ 1 (fderiv ℝ (signedDist Ω)) (tubularNbhd Ω r₀) := by
    have : ((1 : WithTop ℕ∞) + 1) ≤ (2 : WithTop ℕ∞) := by norm_num
    exact h1.fderiv_of_isOpen (isOpen_tubularNbhd Ω r₀) this
  have heq : outwardUnitNormal Ω = realLinearToVecCLM ∘ fderiv ℝ (signedDist Ω) := by
    ext x k'
    simp [outwardUnitNormal, realGrad]
  rw [heq]
  exact hfderiv.continuousLinearMap_comp realLinearToVecCLM

lemma differentiableAt_outwardUnitNormal {k : WithTop ℕ∞} (hk : (2 : WithTop ℕ∞) ≤ k)
    {Ω : Set (Cn n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcd : ContDiffOn ℝ k (signedDist Ω) (tubularNbhd Ω r₀))
    {p : Cn n} (hp : p ∈ frontier Ω) :
    DifferentiableAt ℝ (outwardUnitNormal Ω) p :=
  ((contDiffOn_outwardUnitNormal hk hcd).contDiffAt
    (tubularNbhd_mem_nhds hr₀ hp)).differentiableAt one_ne_zero

/-- Normal-ray consequences for `normalCollarPt` and `normalCollarMap` under the tubular
signed-distance identity `signedDist Ω (p + t • ν(p)) = t` for `|t| < r₀`. -/
lemma signedDist_normalCollarPt {Ω : Set (Cn n)} {r₀ : ℝ}
    (hray : ∀ p ∈ frontier Ω, ∀ t : ℝ, |t| < r₀ →
      signedDist Ω (p + (t : ℂ) • outwardUnitNormal Ω p) = t)
    {p : Cn n} (hp : p ∈ frontier Ω) {r : ℝ} (hr : |r| < r₀) :
    signedDist Ω (normalCollarPt Ω p r) = -r := by
  have heq : normalCollarPt Ω p r = p + ((-r : ℝ) : ℂ) • outwardUnitNormal Ω p := by
    simp [normalCollarPt, sub_eq_add_neg]
  rw [heq]
  exact hray p hp (-r) (by simpa using hr)

lemma bdist_normalCollarPt {Ω : Set (Cn n)} {r₀ : ℝ}
    (hray : ∀ p ∈ frontier Ω, ∀ t : ℝ, |t| < r₀ →
      signedDist Ω (p + (t : ℂ) • outwardUnitNormal Ω p) = t)
    {p : Cn n} (hp : p ∈ frontier Ω) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < r₀) :
    bdist Ω (normalCollarPt Ω p r) = r := by
  rw [← abs_signedDist, signedDist_normalCollarPt hray hp (by rwa [abs_of_nonneg hr₀]),
    abs_neg, abs_of_nonneg hr₀]

lemma normalCollarPt_mem {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {r₀ : ℝ}
    (hray : ∀ p ∈ frontier Ω, ∀ t : ℝ, |t| < r₀ →
      signedDist Ω (p + (t : ℂ) • outwardUnitNormal Ω p) = t)
    {p : Cn n} (hp : p ∈ frontier Ω) {r : ℝ} (hr_pos : 0 < r) (hr : r < r₀) :
    normalCollarPt Ω p r ∈ Ω := by
  rw [← signedDist_neg_iff hΩ ⟨p, hp⟩,
    signedDist_normalCollarPt hray hp (by rwa [abs_of_pos hr_pos])]
  linarith

lemma bdist_normalCollarMap {Ω : Set (Cn n)} {r₀ r₁ : ℝ}
    (hray : ∀ p ∈ frontier Ω, ∀ t : ℝ, |t| < r₀ →
      signedDist Ω (p + (t : ℂ) • outwardUnitNormal Ω p) = t)
    {p : Cn n} (hp : p ∈ frontier Ω) (hr₁_nonneg : 0 ≤ r₁) (hr₁ : r₁ < r₀)
    {t : ℝ} (ht : 0 ≤ t) :
    bdist Ω (normalCollarMap Ω r₁ p t) = r₁ * Real.exp (-t) := by
  unfold normalCollarMap
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlt : r₁ * Real.exp (-t) < r₀ :=
    lt_of_le_of_lt (mul_le_of_le_one_right hr₁_nonneg hexp_le) hr₁
  exact bdist_normalCollarPt hray hp (mul_nonneg hr₁_nonneg (Real.exp_pos _).le) hlt

lemma normalCollarMap_mem {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {r₀ r₁ : ℝ}
    (hray : ∀ p ∈ frontier Ω, ∀ t : ℝ, |t| < r₀ →
      signedDist Ω (p + (t : ℂ) • outwardUnitNormal Ω p) = t)
    {p : Cn n} (hp : p ∈ frontier Ω) (hr₁_pos : 0 < r₁) (hr₁ : r₁ < r₀)
    {t : ℝ} (ht : 0 ≤ t) :
    normalCollarMap Ω r₁ p t ∈ Ω := by
  unfold normalCollarMap
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlt : r₁ * Real.exp (-t) < r₀ :=
    lt_of_le_of_lt (mul_le_of_le_one_right hr₁_pos.le hexp_le) hr₁
  exact normalCollarPt_mem hΩ hray hp (mul_pos hr₁_pos (Real.exp_pos _)) hlt

end CConvexGromov
