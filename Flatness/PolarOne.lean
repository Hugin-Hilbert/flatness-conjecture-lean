import Flatness.Mode
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! A logarithmic radius and an angle in turns give an ordinary polar
coordinate radius and an angle in radians. Their Jacobian factors over
any number of coordinates. -/
noncomputable section
open MeasureTheory Real Set
namespace Flatness.Local.LogPolar

def changePair (p : ℝ × ℝ) : ℝ × ℝ := (exp p.1, 2 * π * p.2)

def changePairDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![exp p.1, 0; 0, 2 * π]).toContinuousLinearMap

theorem changePair_deriv (p : ℝ × ℝ) :
    HasFDerivAt changePair (changePairDeriv p) p := by
  unfold changePairDeriv
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! HasFDerivAt.prodMk (𝕜 := ℝ)
    ((hasDerivAt_exp p.1).comp_hasFDerivAt p hasFDerivAt_fst)
    (hasFDerivAt_snd.const_mul (2 * π)) using 2 <;> simp

theorem det_changePairDeriv (p : ℝ × ℝ) :
    (changePairDeriv p).det = exp p.1 * (2 * π) := by
  simp [changePairDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]

lemma changePair_injective : Function.Injective changePair := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (Real.exp_injective h₁) (mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) h₂)

def sector : Set (ℝ × ℝ) := univ ×ˢ Ioo (-(1:ℝ)/2) (1/2 : ℝ)

lemma map_sector : changePair '' sector = Complex.polarCoord.target := by
  rw [Complex.polarCoord_target]
  ext p
  constructor
  · rintro ⟨⟨s,t⟩,⟨_,ht⟩,rfl⟩
    change (-(1:ℝ)/2 < t ∧ t < 1/2) at ht
    change 0 < exp s ∧ -π < 2*π*t ∧ 2*π*t < π
    exact ⟨exp_pos _,by nlinarith [mul_lt_mul_of_pos_left ht.1 pi_pos],
      by nlinarith [mul_lt_mul_of_pos_left ht.2 pi_pos]⟩
  · rintro ⟨h,h'⟩
    change 0 < p.1 at h
    change -π < p.2 ∧ p.2 < π at h'
    refine ⟨(log p.1,p.2/(2*π)),⟨mem_univ _,?_,?_⟩,?_⟩
    · exact (lt_div_iff₀ (by positivity : 0 < 2*π)).2 (by linarith)
    · exact (div_lt_iff₀ (by positivity : 0 < 2*π)).2 (by linarith)
    · simp [changePair, Real.exp_log h, mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]

lemma point_formula (s t : ℝ) :
    Complex.polarCoord.symm (changePair (s,t)) =
      Complex.exp (s : ℂ) * (AddCircle.toCircle (t : UnitAddCircle) : ℂ) := by
  simp [Complex.polarCoord_symm_apply,changePair,AddCircle.toCircle_apply_mk,
    Circle.coe_exp,Complex.exp_mul_I]

variable {n : ℕ}
abbrev Pairs (n : ℕ) := Fin n → ℝ × ℝ

def change (p : Pairs n) : Pairs n := fun i => changePair (p i)

def changeDeriv (p : Pairs n) : Pairs n →L[ℝ] Pairs n :=
  ContinuousLinearMap.pi fun i => (changePairDeriv (p i)).comp (ContinuousLinearMap.proj i)

lemma change_deriv (p : Pairs n) : HasFDerivAt change (changeDeriv p) p := by
  unfold change changeDeriv
  rw [hasFDerivAt_pi]
  intro i
  have h : HasFDerivAt (fun z : Pairs n => z i) (ContinuousLinearMap.proj i : Pairs n →L[ℝ] ℝ × ℝ) p :=
    hasFDerivAt_apply i p
  exact HasFDerivAt.comp (f := fun z : Pairs n => z i) p (changePair_deriv (p i)) h

lemma change_injective : Function.Injective (change (n := n)) := by
  intro p q hpq
  exact funext fun i => changePair_injective (congrFun hpq i)

lemma change_image :
    change '' (univ.pi fun _ : Fin n => sector) =
      (univ.pi fun _ : Fin n => Complex.polarCoord.target) := by
  change Pi.map (fun _ : Fin n => changePair) '' _ = _
  rw [Set.piMap_image_univ_pi, map_sector]

lemma jacobian (p : Pairs n) :
    ENNReal.ofReal |(changeDeriv p).det| * (∏ i, ENNReal.ofReal (change p i).1) =
      ENNReal.ofReal ((2 * π) ^ n) * ENNReal.ofReal (exp (2 * ∑ i, (p i).1)) := by
  rw [changeDeriv, ContinuousLinearMap.det_pi]
  simp only [det_changePairDeriv, change, changePair, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  rw [abs_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le), ← Real.exp_sum,
    two_mul (∑ i, (p i).1), Real.exp_add,
    ENNReal.ofReal_mul (exp_pos _).le]
  rw [mul_pow (2 : ℝ) π n]
  ac_rfl

end Flatness.Local.LogPolar
