import Flatness.WeightedConvolution
import CConvexGromov.Paper.S18.Lem_18_23_8

/-! Weyl's lemma for the scalar Cauchy–Riemann system. Mollifications
are holomorphic on smaller balls. Integrating their radial mean identity
against a fixed smooth kernel gives a holomorphic representative of the
weak solution. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory CConvexGromov CConvexGromov.Standard.Mkh Filter Set Metric
open scoped ContDiff Topology ENNReal

namespace Flatness.Weighted
variable {n : ℕ} {R : ℝ} {a : Cn n} {U : Set (Cn n)} {u v : Cn n → ℂ}

lemma test_integral_limit {F : ℕ → Cn n → ℂ} (hF : ∀ m, MemLp (F m) 2 volume)
    (hv : MemLp v 2 volume)
    (he : Tendsto (fun m => eLpNorm (F m - v) 2 volume) atTop (𝓝 0))
    {g : Cn n → ℂ} (hc : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun m => ∫ y, F m y * g y) atTop (𝓝 (∫ y, v y * g y)) := by
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF v hv).mpr he
  have ht := tendsto_integral_l2Fn_mul_compactSupport hl hc hs
  have ha {f : Cn n → ℂ} (hf : MemLp f 2 volume) :
      (∫ y, (hf.toLp f : Cn n → ℂ) y * g y) = ∫ y, f y * g y := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with y hy
    rw [hy]
  rw [ha hv] at ht
  exact ht.congr fun m => ha (hF m)

lemma holomorphic_approx (hv : MemLp v 2 volume) (hR : 0 < R)
    (hw : WeakTest (ball a (4*R)) v) :
    ∃ F : ℕ → Cn n → ℂ, (∀ m, MemLp (F m) 2 volume) ∧
      (∀ m, Continuous (F m)) ∧ (∀ m, DifferentiableOn ℂ (F m) (closedBall a (2*R))) ∧
      Tendsto (fun m => eLpNorm (F m - v) 2 volume) atTop (𝓝 0) := by
  have hb := CConvexGromov.Paper.lem_18_23_8 v hv
  let r (m : ℕ) := R * (1 / ((m:ℝ)+1))
  have hr (m : ℕ) : 0 < r m := by unfold r; positivity
  let φ (m : ℕ) : ContDiffBump (0 : Cn n) :=
    ⟨r m / 2, r m, half_pos (hr m),half_lt_self (hr m)⟩
  let F (m : ℕ) := mollify (φ m) v
  refine ⟨F,fun m => (hb.1 (φ m)).2.1,fun m => (hb.1 (φ m)).1.continuous,?_,?_⟩
  · intro m
    refine mix_holo (κ := (φ m).normed volume) (φ m).contDiff_normed ?_ hv hR hw
    intro y hy
    by_contra h
    have ht : y ∈ Function.support ((φ m).normed volume) := h
    rw [(φ m).support_normed_eq, mem_ball_zero_iff] at ht
    have hl : (φ m).rOut ≤ R :=
      mul_le_of_le_one_right hR.le (one_div_le_one_div_of_le one_pos
        (by simp : (1 : ℝ) ≤ (m:ℝ)+1) |>.trans (by simp))
    exact (ht.trans_le hl).not_ge hy.le
  · have hl : Tendsto r atTop (𝓝 0) := by
      simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases htop : ε = ⊤
    · exact Eventually.of_forall fun m => by rw [htop]; exact le_top
    obtain ⟨δ,hδ,hbd⟩ := hb.2 ε.toReal (ENNReal.toReal_pos hε.ne' htop)
    filter_upwards [hl.eventually (gt_mem_nhds hδ)] with m hm
    exact (hbd (φ m) hm).trans_eq (ENNReal.ofReal_toReal htop)

lemma representative_ball (hv : MemLp v 2 volume) (hR : 0 < R)
    (hw : WeakTest (ball a (4*R)) v) :
    ∃ H : Cn n → ℂ, DifferentiableOn ℂ H (ball a R) ∧
      H =ᵐ[volume.restrict (ball a R)] v := by
  let M := ∫ y : Cn n, kernel R y
  have hm : 0 < M := kernel_pos n hR
  have hk : ∀ y : Cn n, R < ‖y‖ → kernel R y = 0 := fun _ hy => kernel_zero hR hy.le
  let H := fun x => M⁻¹ • mix (kernel R) v x
  refine ⟨H,?_,?_⟩
  · have hd := mix_holo (kernel_smooth n R) hk hv hR hw
    have hsub : ball a R ⊆ closedBall a (2*R) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : R ≤ 2*R))
    unfold H
    simp_rw [Complex.real_smul]
    exact (hd.mono hsub).const_mul _
  obtain ⟨F,hF,hcont,hhol,ht⟩ := holomorphic_approx hv hR hw
  have hmoll := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (fun m => (hF m).aestronglyMeasurable) hv.aestronglyMeasurable ht
  obtain ⟨ι,hι,hlim⟩ := hmoll.exists_seq_tendsto_ae
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hlim] with x hx hxlim
  have hs : closedBall x R ⊆ closedBall a (2*R) := by
    intro y hy
    rw [mem_closedBall]
    exact (dist_triangle y x a).trans (by linarith [mem_closedBall.mp hy, mem_ball.mp hx])
  have h1 : Tendsto (fun j => mix (kernel R) (F (ι j)) x) atTop (𝓝 (mix (kernel R) v x)) := by
    simp_rw [mix_integral]
    exact (test_integral_limit hF hv ht (probe_smooth (kernel_smooth n R) x).continuous
      (probe_cs hk x)).comp hι.tendsto_atTop
  have h2 : Tendsto (fun j => mix (kernel R) (F (ι j)) x) atTop (𝓝 (M • v x)) := by
    refine (hxlim.const_smul M).congr fun j => ?_
    exact (radial_mean (hcont (ι j)) x hR ((hhol (ι j)).mono hs)).symm
  change M⁻¹ • mix (kernel R) v x = v x
  rw [tendsto_nhds_unique h1 h2,inv_smul_smul₀ hm.ne']

lemma glue_local {u : Cn n → ℂ}
    (h : ∀ a ∈ U, ∃ B : Set (Cn n), ∃ H : Cn n → ℂ, a ∈ B ∧ IsOpen B ∧
      B ⊆ U ∧ DifferentiableOn ℂ H B ∧ H =ᵐ[volume.restrict B] u) :
    ∃ H : Cn n → ℂ, DifferentiableOn ℂ H U ∧ H =ᵐ[volume.restrict U] u := by
  classical
  choose B F ha ho hs hd he using fun i : U => h i i.property
  let H := fun z => if hz : z ∈ U then F ⟨z,hz⟩ z else 0
  have hagree (i : U) : EqOn H (F i) (B i) := by
    intro z hz
    have hzU := hs i hz
    let k : U := ⟨z,hzU⟩
    have h₁ : F k =ᵐ[volume.restrict (B k ∩ B i)] u := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left : B k ∩ B i ⊆ B k) (he k)
    have h₂ : F i =ᵐ[volume.restrict (B k ∩ B i)] u := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_right : B k ∩ B i ⊆ B i) (he i)
    have hh := Measure.eqOn_open_of_ae_eq (h₁.trans h₂.symm) ((ho k).inter (ho i))
      ((hd k).continuousOn.mono inter_subset_left)
      ((hd i).continuousOn.mono inter_subset_right)
    unfold H
    rw [dif_pos hzU]
    exact hh ⟨ha k,hz⟩
  refine ⟨H,?_,?_⟩
  · intro z hz
    let i : U := ⟨z,hz⟩
    have hmem : B i ∈ 𝓝 z := (ho i).mem_nhds (ha i)
    apply DifferentiableAt.differentiableWithinAt
    exact ((hd i).differentiableAt hmem).congr_of_eventuallyEq
      (Eventually.mono hmem fun _ hy => hagree i hy)
  have hcover : U ⊆ ⋃ i, B i := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, ha _⟩
  have hlim : IsLindelof U := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨t,ht,ht'⟩ := hlim.elim_countable_subcover B ho hcover
  apply ae_restrict_of_ae_restrict_of_subset ht'
  apply (ae_eq_restrict_biUnion_iff B ht H u).mpr
  intro i _
  exact (show H =ᵐ[volume.restrict (B i)] F i from
    ae_restrict_of_forall_mem (ho i).measurableSet fun _ hz => hagree i hz).trans (he i)

/-- A locally square-integrable distributional solution of the homogeneous
Cauchy–Riemann system has a holomorphic representative. -/
theorem weyl (hU : IsOpen U)
    (hm : AEStronglyMeasurable u (volume.restrict U))
    (hl : ∀ K : Set (Cn n), IsCompact K → K ⊆ U → IntegrableOn (fun z => ‖u z‖ ^ 2) K volume)
    (hw : WeakTest U u) :
    ∃ H : Cn n → ℂ, DifferentiableOn ℂ H U ∧ H =ᵐ[volume.restrict U] u := by
  apply glue_local
  intro a ha
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ha)
  let R := r/4
  have hR : 0 < R := by unfold R; positivity
  let B := closedBall a r
  let v := B.indicator u
  have hmem : MemLp u 2 (volume.restrict B) :=
    (memLp_two_iff_integrable_sq_norm
      (hm.mono_measure (Measure.restrict_mono hsub le_rfl))).mpr
        (hl B (isCompact_closedBall _ _) hsub)
  have hv : MemLp v 2 volume := (memLp_indicator_iff_restrict measurableSet_closedBall).mpr hmem
  have hBU : ball a (4*R) ⊆ B := by
    rw [show 4 * R = r by unfold R; ring]
    exact ball_subset_closedBall
  have he : EqOn v u B := fun _ hx => indicator_of_mem hx _
  have hw' := weak_local hw (hBU.trans hsub) (he.mono hBU)
  obtain ⟨H,hd,hH⟩ := representative_ball hv hR hw'
  have hb : ball a R ⊆ B := (ball_subset_ball (by linarith : R ≤ 4*R)).trans hBU
  refine ⟨ball a R,H,mem_ball_self hR,isOpen_ball,hb.trans hsub,hd,?_⟩
  exact hH.trans (ae_restrict_of_forall_mem measurableSet_ball fun _ hx => he (hb hx))

end Flatness.Weighted
