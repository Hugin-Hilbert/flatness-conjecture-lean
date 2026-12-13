import Flatness.DivisionCutoffGrowth
import Flatness.DivisionCutoffAngle

/-! Extend homogeneous cutoff estimates to every element of a power of
the point ideal. On a fixed ball these estimates are stable under addition
and multiplication by a smooth function. -/
noncomputable section
open Metric Set MvPolynomial
open scoped Pointwise ContDiff
namespace Flatness.Local.ConeCut
variable {n d k : ℕ} {R : ℝ}

def Controlled (k : ℕ) (R : ℝ) (f : Point n → ℂ) : Prop :=
  ContDiff ℝ 2 f ∧ ∃ C : ℝ, 0 < C ∧ ∀ z, ‖z‖ ≤ R →
    ‖f z‖ ≤ C * ‖z‖^(k+1) ∧ ‖fderiv ℝ f z‖ ≤ C * ‖z‖^k

namespace Controlled
variable {f g : Point n → ℂ}

lemma of_hom (h : RadHom (k+1) f) (hk : 1 < k) : Controlled k R f := by
  obtain ⟨A,hA,hf⟩ := h.bound
  obtain ⟨B,_,hg⟩ := (h.deriv (by omega)).bound
  exact ⟨h.c2 hk,max A B,hA.trans_le (le_max_left _ _),fun z _ =>
    ⟨(hf z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
     (hg z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩⟩

lemma zero : Controlled (n := n) k R (fun _ => 0) := by
  refine ⟨contDiff_const,1,one_pos,fun z _ => ?_⟩
  simp [pow_nonneg (norm_nonneg z)]

lemma add (hf : Controlled k R f) (hg : Controlled k R g) :
    Controlled k R (fun z => f z + g z) := by
  obtain ⟨df,A,hA,fa⟩ := hf
  obtain ⟨dg,B,hB,gb⟩ := hg
  refine ⟨df.add dg,A+B,add_pos hA hB,fun z hz => ?_⟩
  constructor
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (fa z hz).1 (gb z hz).1)
  · rw [fderiv_fun_add (df.differentiable (by simp) z) (dg.differentiable (by simp) z),add_mul]
    exact (norm_add_le _ _).trans (add_le_add (fa z hz).2 (gb z hz).2)

lemma smooth_mul (hf : Controlled k R f) (hg : ContDiff ℝ ∞ g) :
    Controlled k R (fun z => g z * f z) := by
  obtain ⟨df,A,hA,fa⟩ := hf
  have hc := isCompact_closedBall (0:Point n) R
  obtain ⟨B,bnd⟩ := hc.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨D,bd⟩ := hc.exists_bound_of_continuousOn
    (hg.continuous_fderiv (by simp)).continuousOn
  let K := (|B|+1)*A + A*|R| * |D|
  have hb : |B| * A ≤ K := by
    unfold K
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hA.le).trans
      (le_add_of_nonneg_right (by positivity))
  refine ⟨(contDiff_infty.mp hg 2).mul df,K,by unfold K; positivity,fun z hz => ?_⟩
  have hz' : z ∈ closedBall (0:Point n) R := by simpa using hz
  have hB : ‖g z‖ ≤ |B| := (bnd _ hz').trans (le_abs_self B)
  have hD : ‖fderiv ℝ g z‖ ≤ |D| := (bd _ hz').trans (le_abs_self D)
  constructor
  · rw [norm_mul]
    refine (mul_le_mul hB (fa z hz).1 (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  · rw [fderiv_fun_mul (hg.differentiable (by simp) z) (df.differentiable (by simp) z)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    have hB' := hB.trans (le_add_of_nonneg_right zero_le_one)
    have hR := hz.trans (le_abs_self R)
    have hprod : ‖f z‖ ≤ A*|R| * ‖z‖^k := by
      refine (fa z hz).1.trans ?_
      rw [pow_succ',← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hA.le) (by positivity)
    refine (add_le_add (mul_le_mul hB' (fa z hz).2 (by positivity) (by positivity))
      (mul_le_mul hprod hD (by positivity) (by positivity))).trans_eq ?_
    unfold K
    ring

end Controlled

def homogeneousLayer (x : Point n) (k : ℕ) : Set (Poly n) :=
  {p | ∀ r : ℝ, 0 < r → ∀ z : Point n,
    eval (x + r • z) p = r^k • eval (x+z) p}

lemma power_le_layer (x : Point n) (k : ℕ) :
    pointIdeal x ^ k ≤ Ideal.span (homogeneousLayer x k) := by
  induction k with
  | zero =>
    rw [pow_zero,Ideal.one_eq_top,top_le_iff,Ideal.eq_top_iff_one]
    exact Ideal.subset_span (show 1 ∈ homogeneousLayer x 0 from fun r _ z => by simp)
  | succ k ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [pointIdeal,Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨P,hP,_,⟨i,rfl⟩,rfl⟩
    apply Ideal.subset_span
    intro r hr z
    have h₁ : eval (x + r • z) P = r^k • eval (x + z) P := hP _ hr _
    simp only [map_mul, h₁, map_sub,eval_X,eval_C,Pi.add_apply,Pi.smul_apply,
      add_sub_cancel_left,Complex.real_smul,pow_succ,Complex.ofReal_mul]
    ring

lemma smooth_eval (P : Poly n) : ContDiff ℝ ∞ (fun z => eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a i ha =>
    simp only [map_mul,eval_X]
    exact ha.mul (contDiff_apply ℝ ℂ i)

lemma poly_cut {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Point n →L[ℝ] F} {c : ℝ} {f : Point n → ℝ} (hf : Angular L c f)
    (x : Point n) (hk : 1 < k) {P : Poly n} (hP : P ∈ pointIdeal x ^ (k+1)) :
    Controlled k R (fun z => (f z : ℂ) * eval (x+z) P) := by
  have h : P ∈ Submodule.span (Poly n) (homogeneousLayer x (k+1)) := power_le_layer x _ hP
  have he (p : Poly n) : ContDiff ℝ ∞ (fun z => eval (x+z) p) :=
    (smooth_eval p).comp (contDiff_const.add contDiff_id)
  clear hP
  induction h using Submodule.span_induction with
  | mem p hp =>
    apply Controlled.of_hom _ hk
    constructor
    · simp [hf.zero]
    · intro z hz
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hf.smooth z hz)).mul
        (he p).contDiffAt
    · intro r hr z
      have h₁ : eval (x + r • z) p = r^(k+1) • eval (x + z) p := hp _ hr _
      rw [hf.scale _ hr,h₁,Complex.real_smul,Complex.real_smul]
      ring
  | zero => simp only [map_zero,mul_zero]; exact Controlled.zero
  | add p q _ _ hp hq => simp only [map_add,mul_add]; exact hp.add hq
  | smul a p _ hp =>
    simp only [smul_eq_mul,map_mul,mul_left_comm (f _ : ℂ) (eval _ a)]
    exact hp.smooth_mul (he a)

end Flatness.Local.ConeCut
