import Flatness.Extension
import Flatness.EntireSlices
import Flatness.PolarCoordinates

/-! From exterior weighted integrability of a holomorphic function to the
angular family required at the terminal stage. The polar Jacobian absorbs
the shift by the all-ones vector. On the exceptional compact ball only
continuity of the function and a local lower bound on the envelope enter. -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {x : Point n} {ψ : Weight n} {ε R : ℝ}

local instance exteriorCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance exteriorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance exteriorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def exteriorDensity (H : Point n → ℂ) (ψ : Weight n) (b : V n) (ε : ℝ)
    (z : Point n) : ENNReal :=
  ENNReal.ofReal (‖H z‖^2 * (1 + ∑ i, ‖z i‖^2)^(-ε)) *
    ENNReal.ofReal (exp (-2 * (ψ z + pairing (b+1) (logModuli z))))

def ExteriorEstimate (n : ℕ) : Prop :=
  ∀ {x : Point n} {ψ : Weight n}, OnTorus x → LogForm ψ → IsolatedFailure x ψ →
    ∀ (b : V n) (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∃ H : Point n → ℂ, (∀ z, OnTorus z → DifferentiableAt ℂ H z) ∧ H x ≠ 0 ∧
      ∃ R : ℝ, 0 < R ∧ (∀ z, ‖z-x‖ ≤ R → OnTorus z) ∧
        (∫⁻ z in {z | R ≤ ‖z-x‖}, exteriorDensity H ψ b ε z) < ⊤

@[simp] lemma logModuli_polarPoint (y : V n) (t : UnitAddTorus (Fin n)) :
    logModuli (polarPoint y t) = y := by
  ext i
  simp [logModuli]

namespace Exterior

lemma log_sq_upper (z : Point n) (hz : OnTorus z) :
    log (1 + ∑ i, ‖z i‖^2) ≤ log (n+1:ℝ) + 2 * boxValue (logModuli z) := by
  let X := boxValue (logModuli z)
  have h1 : 1 ≤ exp (2*X) := one_le_exp (mul_nonneg (by norm_num) (box_nonneg _))
  have h2 (i : Fin n) : ‖z i‖^2 ≤ exp (2*X) := by
    have h := (log_le_iff_le_exp (norm_pos_iff.mpr (hz i))).mp (le_box (logModuli z) i)
    rw [two_mul, exp_add, sq]
    exact mul_self_le_mul_self (norm_nonneg _) h
  have h3 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h2 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 : 1 + ∑ i, ‖z i‖^2 ≤ (n+1:ℝ) * exp (2*X) := by linarith
  have h5 := log_le_log (by positivity : 0 < 1 + ∑ i, ‖z i‖^2) h4
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at h5
  exact h5

def target (H : Point n → ℂ) (U : V n → ℝ) (b : V n) (ε : ℝ) (z : Point n) :=
  ‖H z‖^2 * exp (-2 * (U (logModuli z) + pairing (b+1) (logModuli z) +
    ε * boxValue (logModuli z)))

lemma target_outer (H : Point n → ℂ) (U : V n → ℝ) (b : V n) {C : ℝ}
    (he : 0 < ε) (z : Point n) (hz : OnTorus z) (hu : ψ z ≤ C + U (logModuli z)) :
    ENNReal.ofReal (target H U b ε z) ≤
      ENNReal.ofReal (exp (2*C + ε*log (n+1:ℝ))) * exteriorDensity H ψ b ε z := by
  have hp : 0 < 1 + ∑ i, ‖z i‖^2 := by positivity
  unfold target exteriorDensity
  rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (rpow_nonneg hp.le _)),
    ← ENNReal.ofReal_mul (exp_pos _).le, rpow_def_of_pos hp]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (‖H z‖^2), mul_left_comm (exp (2*C + ε*log (n+1:ℝ))),
    ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp]
  linarith only [hu,mul_le_mul_of_nonneg_left (log_sq_upper z hz) he.le]

lemma cancel_jacobian (H : Point n → ℂ) (U : V n → ℝ) (b : V n)
    (y : V n) (t : UnitAddTorus (Fin n)) :
    ENNReal.ofReal (exp (-2*(U y + pairing b y + ε*boxValue y)) * ‖H (polarPoint y t)‖^2) =
      ENNReal.ofReal (target H U b ε (polarPoint y t)) *
        ENNReal.ofReal (exp (2 * ∑ i, y i)) := by
  unfold target
  rw [logModuli_polarPoint, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (exp_pos _).le),
    mul_assoc, ← exp_add, mul_comm (exp _), pairing_add]
  have h : pairing 1 y = ∑ i, y i := by simp [pairing]
  rw [h]
  congr 3
  ring

def Lower (U : V n → ℝ) : Prop :=
  ∀ s : Set (V n), IsCompact s → ∃ c : ℝ, ∀ᵐ y ∂volume, y ∈ s → c ≤ U y

lemma target_inner {H : Point n → ℂ} (hol : ∀ z, OnTorus z → DifferentiableAt ℂ H z)
    {U : V n → ℝ} (hU : Lower U) (b : V n) (he : 0 < ε)
    (hR : ∀ z, ‖z-x‖ ≤ R → OnTorus z) :
    ∃ D : ℝ, ∀ᵐ y : V n ∂volume, ∀ t : UnitAddTorus (Fin n),
      ‖polarPoint y t - x‖ ≤ R → target H U b ε (polarPoint y t) ≤ D := by
  let K := Metric.closedBall x R
  have hc : IsCompact K := isCompact_closedBall _ _
  have hv : ∀ z ∈ K, OnTorus z := fun z hz => hR z (by
    rwa [← dist_eq_norm, ← Metric.mem_closedBall])
  have hcont : ContinuousOn H K :=
    fun z hz => (hol z (hv z hz)).continuousAt.continuousWithinAt
  have hlog : ContinuousOn logModuli K := by
    refine continuousOn_pi.mpr fun i z hz => ?_
    exact ((continuous_apply i).continuousWithinAt.norm).log
      (norm_ne_zero_iff.mpr (hv z hz i))
  have hlogK := hc.image_of_continuousOn hlog
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hcont
  obtain ⟨c,hc'⟩ := hU _ hlogK
  have hp : Continuous (pairing (b+1)) :=
    continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)
  obtain ⟨A,hA⟩ := hlogK.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨B^2 * exp (-2 * (c-A)),?_⟩
  filter_upwards [hc'] with y hy
  intro t ht
  have hz : polarPoint y t ∈ K := Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])
  have hy' : y ∈ logModuli '' K := ⟨_,hz,logModuli_polarPoint y t⟩
  have hl := hA _ hy'
  rw [Real.norm_eq_abs,abs_le] at hl
  unfold target
  rw [logModuli_polarPoint]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hB _ hz) 2)
    (exp_le_exp.mpr (by linarith only [hy hy',hl.1,mul_nonneg he.le (box_nonneg y)]))
    (exp_pos _).le (sq_nonneg _)

lemma torus_cut_measurable {H : Point n → ℂ}
    (hol : ∀ z, OnTorus z → DifferentiableAt ℂ H z)
    (hm : Measurable ψ) (b : V n) (ε R : ℝ) (x : Point n) :
    Measurable ({z | OnTorus z ∧ R ≤ ‖z-x‖}.indicator (exteriorDensity H ψ b ε)) := by
  classical
  have ht : IsOpen {z : Point n | OnTorus z} := by
    rw [show {z : Point n | OnTorus z} = ⋂ i, {z : Point n | z i ≠ 0} from
      by ext z; simp [OnTorus]]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_ne.preimage (continuous_apply i)
  let G := {z : Point n | OnTorus z}.piecewise H 0
  have hG : Measurable G :=
    ContinuousOn.measurable_piecewise (fun z hz =>
      (hol z hz).continuousAt.continuousWithinAt)
      continuous_zero.continuousOn ht.measurableSet
  have hpair : Measurable (fun z => pairing (b+1) (logModuli z)) := by
    unfold pairing logModuli
    fun_prop
  have hg : Measurable (exteriorDensity G ψ b ε) := by
    have hleft : Measurable (fun z => ENNReal.ofReal
        (‖G z‖^2 * (1 + ∑ i, ‖z i‖^2)^(-ε))) := by
      clear hm
      exact ((hG.norm.pow_const 2).mul
        (show Measurable (fun z : Point n => (1 + ∑ i, ‖z i‖^2)^(-ε)) by fun_prop)).ennreal_ofReal
    exact hleft.mul (measurable_const.mul (hm.add hpair)).exp.ennreal_ofReal
  have hset : MeasurableSet {z | OnTorus z ∧ R ≤ ‖z-x‖} :=
    ht.measurableSet.inter (measurableSet_le measurable_const
      (measurable_id.sub measurable_const).norm)
  have heq : {z | OnTorus z ∧ R ≤ ‖z-x‖}.indicator (exteriorDensity H ψ b ε) =
      {z | OnTorus z ∧ R ≤ ‖z-x‖}.indicator (exteriorDensity G ψ b ε) := by
    apply Set.indicator_congr
    intro z hz
    have hGz : G z = H z := Set.piecewise_eq_of_mem _ _ _ hz.1
    simp only [exteriorDensity,hGz]
  rw [heq]
  exact hg.indicator hset


lemma to_angles (hx : OnTorus x) (hψ : LogForm ψ)
    {H : Point n → ℂ} (hol : ∀ z, OnTorus z → DifferentiableAt ℂ H z) (hne : H x ≠ 0)
    (hR : ∀ z, ‖z-x‖ ≤ R → OnTorus z)
    (b : V n) (he : 0 < ε)
    (hi : (∫⁻ z in {z | R ≤ ‖z-x‖}, exteriorDensity H ψ b ε z) < ⊤)
    {U : V n → ℝ} (hU : UpperLog ψ U) (hl : Lower U) :
    ∃ S : TorusFamily n, (∫⁻ y,
      ENNReal.ofReal (exp (-2 * (U y + pairing b y + ε*boxValue y)) *
        energy (S.F (complexVec y)))) < ⊤ := by
  classical
  obtain ⟨S,hS⟩ := entire_slices hol hx hne
  obtain ⟨D,hD⟩ := target_inner hol hl b he hR
  obtain ⟨C,hC⟩ := hU
  let A := {z : Point n | OnTorus z ∧ R ≤ ‖z-x‖}
  let K := Metric.closedBall x R
  let d := K.indicator (fun _ => ENNReal.ofReal D)
  let G := A.indicator (exteriorDensity H ψ b ε)
  let c := ENNReal.ofReal (exp (2*C + ε*log (n+1:ℝ)))
  let g := fun z => d z + c*G z
  have hd : Measurable d := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hG : Measurable G := torus_cut_measurable hol hψ.measurable b ε R x
  have hg : Measurable g := hd.add (measurable_const.mul hG)
  have hf : (∫⁻ z, g z) < ⊤ := by
    unfold g
    rw [lintegral_add_left hd, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply ENNReal.add_lt_top.mpr
    constructor
    · refine lt_of_le_of_lt (lintegral_indicator_le _ K) ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall x R).measure_lt_top
    · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      exact lt_of_le_of_lt ((lintegral_indicator_le _ A).trans
        (lintegral_mono_set (show A ⊆ {z | R ≤ ‖z-x‖} from fun _ h => h.2))) hi
  refine ⟨S,polar_majorant S (fun y => U y + pairing b y + ε*boxValue y) hg hf ?_⟩
  filter_upwards [hD,polar_ae hC] with y hy hY
  filter_upwards [hY] with t ht
  rw [hS]
  change ENNReal.ofReal (_ * ‖H (polarPoint y t)‖^2) ≤ _
  rw [cancel_jacobian]
  apply mul_le_mul_left
  by_cases h : ‖polarPoint y t - x‖ ≤ R
  · have hK : polarPoint y t ∈ K := Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])
    refine le_trans ?_ (le_add_right le_rfl : d (polarPoint y t) ≤ g (polarPoint y t))
    unfold d
    rw [indicator_of_mem hK]
    exact ENNReal.ofReal_le_ofReal (hy t h)
  · have hA : polarPoint y t ∈ A := ⟨polarPoint_onTorus _ _,(not_le.mp h).le⟩
    refine le_trans ?_ (le_add_left le_rfl : c * G (polarPoint y t) ≤ g (polarPoint y t))
    unfold G
    rw [indicator_of_mem hA]
    exact target_outer H U b he _ hA.1 (ht hA.1)

end Exterior

end Flatness.Local
