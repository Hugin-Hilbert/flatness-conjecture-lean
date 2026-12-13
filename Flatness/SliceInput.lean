import Flatness.SliceChart

/-! A cutoff in the last complex factor. Its derivative is supported in
the annulus 1/4 ≤ |t−1| ≤ 1/2, where the singularity is bounded and the
two branches of the maximum change by at most a constant. -/
noncomputable section
open MeasureTheory Real Set Filter Metric CConvexGromov
open scoped Topology ContDiff
namespace Flatness.Local.SliceChart

variable {n : ℕ} {N : ℕ} {a : ℝ} {ψ u v : Weight n} {U : Set (Point n)}

def bump : ContDiffBump (1 : ℂ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
def bumpC (w : ℂ) : ℂ := (bump w : ℂ)
def cutoff (z : Cn (n+1)) := bumpC (z 0)
def supportDisc := closedBall (1 : ℂ) (1/2)

lemma smooth_cutoff : ContDiff ℝ ∞ (cutoff (n := n)) := by
  have he : ContDiff ℝ ∞ (fun z : Cn (n+1) => z 0) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin (n+1)) 0).restrictScalars ℝ).contDiff
  exact Complex.ofRealCLM.contDiff.comp (bump.contDiff.comp he)

lemma cutoff_center (x : Point n) : cutoff (pack n (x,1)) = 1 := by
  rw [cutoff,pack_zero]
  have h : bump 1 = 1 := bump.one_of_mem_closedBall (mem_closedBall_self bump.rIn_pos.le)
  simp [bumpC,h]

lemma bumpC_zero {w : ℂ} (h : w ∉ supportDisc) : bumpC w = 0 := by
  have hs : (1/2:ℝ) < dist w 1 := lt_of_not_ge (fun h' => h (mem_closedBall.mpr h'))
  simp [bumpC,bump.zero_of_le_dist hs.le]

lemma bumpC_le (w : ℂ) : ‖bumpC w‖ ≤ 1 := by
  rw [bumpC,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bump.nonneg]
  exact bump.le_one

def derivEnergy (z : Cn (n+1)) := ∑ j, ‖dbarPartial j cutoff z‖ ^ 2

lemma derivEnergy_nonneg (z : Cn (n+1)) : 0 ≤ derivEnergy z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma derivEnergy_zero {z : Cn (n+1)} {c : ℂ} (h : cutoff =ᶠ[𝓝 z] fun _ => c) :
    derivEnergy z = 0 := by
  have he : fderiv ℝ cutoff z = 0 := h.fderiv_eq.trans (fderiv_const_apply _)
  simp [derivEnergy,dbarPartial,he]

lemma continuous_derivEnergy (n : ℕ) : Continuous (derivEnergy (n := n)) := by
  have hf : Continuous (fderiv ℝ (cutoff (n := n))) :=
    smooth_cutoff.continuous_fderiv (by simp)
  unfold derivEnergy dbarPartial
  fun_prop

lemma derivEnergy_small {z : Cn (n+1)} (h : dist (z 0) 1 < 1/4) :
    derivEnergy z = 0 := by
  have hc : Continuous (fun y : Cn (n+1) => y 0) := by fun_prop
  have hd := bump.eventuallyEq_one_of_mem_ball (x := z 0) (mem_ball.mpr h)
  apply derivEnergy_zero (c := 1)
  filter_upwards [hc.continuousAt.eventually hd] with y hy
  change bump (y 0) = 1 at hy
  simp [cutoff,bumpC,hy]

lemma derivEnergy_large {z : Cn (n+1)} (h : z 0 ∉ supportDisc) :
    derivEnergy z = 0 := by
  have hc : Continuous (fun y : Cn (n+1) => y 0) := by fun_prop
  apply derivEnergy_zero (c := 0)
  filter_upwards [hc.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds h)] with y hy
  exact bumpC_zero hy

def plain (a : ℝ) (ψ u v : Weight n) :=
  density (fun z => a*(ψ z + max (u z) (v z)))

def bound (a : ℝ) (ψ u v : Weight n) (p : Point n × ℂ) :=
  ENNReal.ofReal (plain a ψ u v p.1) * supportDisc.indicator (fun _ => (1:ENNReal)) p.2

lemma plain_pos (z : Point n) : 0 < plain a ψ u v z := exp_pos _

lemma measurable_bound (hψ : LogForm ψ) (hu : LogForm u) (hv : LogForm v) :
    Measurable (bound a ψ u v) := by
  have hm : Measurable (plain a ψ u v) :=
    (measurable_const.mul (measurable_const.mul
      (hψ.measurable.add (hu.measurable.sup hv.measurable)))).exp
  exact ((hm.comp measurable_fst).ennreal_ofReal).mul
    ((measurable_const.indicator measurableSet_closedBall).comp measurable_snd)

lemma bound_finite (h : IntegrableOn (plain a ψ u v) U) :
    (∫⁻ p in U ×ˢ univ, bound a ψ u v p) < ⊤ := by
  rw [Measure.volume_eq_prod,← Measure.restrict_prod_eq_prod_univ]
  refine lt_of_le_of_lt (lintegral_prod_le _) ?_
  have hd : MeasurableSet supportDisc := measurableSet_closedBall
  have hf := (hasFiniteIntegral_iff_ofReal (f := plain a ψ u v)
    (Eventually.of_forall fun _ => (exp_pos _).le)).mp h.2
  have hw : volume supportDisc < ⊤ := measure_closedBall_lt_top
  unfold bound
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator_const hd, one_mul, lintegral_mul_const' _ _ hw.ne]
  exact ENNReal.mul_lt_top hf hw

def shiftLoss (N : ℕ) := exp (-2 * N * log (1/2))

lemma base_bound (ha : 0 ≤ a) (p : Point n × ℂ) (hp : p.2 ∈ supportDisc) :
    exp (-2*baseLog N a ψ u v p) ≤ shiftLoss N * plain a ψ u v p.1 := by
  have ht : ‖p.2 - 1‖ ≤ 1/2 := by simpa [supportDisc,mem_closedBall,dist_eq_norm] using hp
  have hd : 1/2 ≤ ‖p.2‖ := by
    have h1 := norm_sub_norm_le (1:ℂ) p.2
    rw [norm_one,norm_sub_rev] at h1
    linarith
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hd) (Nat.cast_nonneg N)
  have hneg := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) N)
    (Real.log_nonpos (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  unfold shiftLoss plain density baseLog
  dsimp only
  rw [← exp_add, exp_le_exp,mul_add a (ψ p.1),mul_max_of_nonneg _ _ ha]
  have hb : (N:ℝ)*log (1/2) + max (a*u p.1) (a*v p.1) ≤
      max (a*u p.1 + N*log ‖p.2‖) (a*v p.1) := by
    rw [add_max]
    exact max_le_max (by linarith) (by linarith)
  linarith only [hb]

lemma singular_bound (ha : 0 ≤ a) (p : Point n × ℂ) (hp : p.2 ∈ supportDisc)
    (h0 : 1/4 ≤ dist p.2 1) :
    exp (-singularLog N a ψ u v p) ≤
      exp (-2*log (1/4)) * (shiftLoss N * plain a ψ u v p.1) := by
  rw [dist_eq_norm] at h0
  have ht := Real.log_le_log (by norm_num) h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (base_bound ha p hp) (exp_pos _).le)
  unfold singularLog
  rw [← exp_add,exp_le_exp]
  linarith


local instance : (volume : Measure (Point n × ℂ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Point n)) (volume : Measure ℂ)

lemma bound_mul_finite (h : IntegrableOn (plain a ψ u v) U) (C : ℝ) :
    (∫⁻ p in U ×ˢ univ, ENNReal.ofReal C * bound a ψ u v p) < ⊤ := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (bound_finite h)

lemma bounded_derivEnergy {M : ℝ} (hu : U ⊆ ball 0 M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Point n × ℂ, p.1 ∈ U → p.2 ∈ supportDisc →
      derivEnergy (pack n p) * (1+‖pack n p‖^2) ≤ K := by
  have hcp : IsCompact (closedBall (0 : Point n) M ×ˢ supportDisc) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hc : Continuous (fun p : Point n × ℂ =>
      derivEnergy (pack n p) * (1+‖pack n p‖^2)) :=
    ((continuous_derivEnergy n).comp (pack n).continuous).mul
      (continuous_const.add ((pack n).continuous.norm.pow 2))
  obtain ⟨K,hK⟩ := hcp.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|K|,abs_nonneg _,fun p hp ht => ?_⟩
  exact (le_abs_self _).trans ((hK p ⟨ball_subset_closedBall (hu hp),ht⟩).trans (le_abs_self _))

theorem input_estimate {φ : Cn (n+1) → EReal} (hφ : Represents φ N a ψ u v)
    (ha : 0 ≤ a) (ho : IsOpen U) {M : ℝ} (hu : U ⊆ ball 0 M)
    (hi : IntegrableOn (plain a ψ u v) U) :
    (∫⁻ z in sliceCylinder U,
      ENNReal.ofReal (derivEnergy z) * EReal.exp (-Flatness.Weighted.adjusted 1 φ z)) < ⊤ := by
  obtain ⟨K,hK,hbd⟩ := bounded_derivEnergy hu
  let C := K * (exp (-2*log (1/4)) * shiftLoss N)
  apply finite_of_preimage (pack n)
  rw [cylinder_preimage]
  refine lt_of_le_of_lt ?_ (bound_mul_finite hi C)
  apply setLIntegral_mono_ae' (ho.measurableSet.prod MeasurableSet.univ)
  filter_upwards [hφ] with p hp
  intro hU
  by_cases hdisc : p.2 ∈ supportDisc
  · by_cases hd : 1/4 ≤ dist p.2 1
    · rw [Flatness.Weighted.exp_neg_adjusted, hp,← EReal.coe_neg,EReal.exp_coe]
      simp only [show (2-1:ℝ) = 1 by norm_num,rpow_one, bound,indicator_of_mem hdisc,mul_one]
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (derivEnergy_nonneg _),
          ← ENNReal.ofReal_mul (show 0 ≤ C by unfold C shiftLoss; positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_assoc]
      refine (mul_le_mul (hbd p hU.1 hdisc) (singular_bound ha p hdisc hd)
        (exp_pos _).le hK).trans_eq ?_
      unfold C
      ring
    · have hz : derivEnergy (pack n p) = 0 := derivEnergy_small (by
        rw [pack_zero];exact lt_of_not_ge hd)
      rw [hz,ENNReal.ofReal_zero,zero_mul]
      exact bot_le
  · have hz : derivEnergy (pack n p) = 0 := derivEnergy_large (by rw [pack_zero]; exact hdisc)
    rw [hz,ENNReal.ofReal_zero,zero_mul]
    exact bot_le

end Flatness.Local.SliceChart
