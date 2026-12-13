import Flatness.DivisionCost
import Flatness.DivisionCutoff

/-! Finiteness of the two integrals needed before and after solving
the scalar equation on the cone. -/
noncomputable section
open Real MeasureTheory Set Filter MvPolynomial
open scoped Topology ContDiff
namespace Flatness.Local.Division
variable {n d k M : ℕ} {x : Point n} {g : Point n → ℂ} {θ : Weight n}
  {e : Point n ≃L[ℂ] (Point d × Point k)} {w : Fin d → Poly n} {c R : ℝ}

def mass (x : Point n) (w : Fin d → Poly n) (c : ℝ) (θ : Weight n) (p : ℕ) :=
  (Cone.region x w c).indicator (fun z => ‖z-x‖ ^ p * density θ z)

lemma damped_nat {A : Stage n} {w : Fin A.d → Poly n}
    (W : Cone.DivisionWeight A w) (p : ℕ) (hp : 0 < p) :
    IntegrableAtFilter (mass A.x w W.c W.θ p) (𝓝 A.x) volume := by
  simpa only [mass,Real.rpow_natCast] using W.damped p (by exact_mod_cast hp)

lemma in_region (hw : ∀ z, (e (z-x)).1 = fun i => eval z (w i))
    (hsup : ∀ z ∈ tsupport g, ‖z-x‖ ≤ R ∧ ‖(e (z-x)).1‖ ≤ 2*c*‖z-x‖)
    {z : Point n} (hz : z ∈ tsupport g) : z ∈ Cone.region x w c := by
  have h := (hsup z hz).2
  rw [hw] at h
  exact h

theorem cutoff_integral {P : Poly n} {C : ℝ}
    (hd : 0 < d) (hM : 0 < M) (hc : 0 < c) (hR : 0 < R) (hC : 0 < C)
    (hw : ∀ z, (e (z-x)).1 = fun i => eval z (w i))
    (hsup : ∀ z ∈ tsupport g, ‖z-x‖ ≤ R ∧ ‖(e (z-x)).1‖ ≤ 2*c*‖z-x‖)
    (hcore : ∀ z, ‖z-x‖ ≤ R/2 → ‖(e (z-x)).1‖ ≤ c*‖z-x‖ → g z = eval z P)
    (hder : ∀ z, ‖fderiv ℝ g z‖ ≤ C*‖z-x‖^(2*d))
    (hi : IntegrableOn (mass x w c θ (2*d-1)) (Metric.closedBall x R) volume) :
    (∫⁻ z, rhs g (phi e x M θ) z) < ⊤ := by
  let B := (n:ℝ)*C^2 * ((min c ((R/2)^(M-1)))^(2*d+1))⁻¹
  let f := mass x w c θ (2*d-1)
  let S := Metric.closedBall x R
  have hf : Integrable (B • S.indicator f) volume :=
    (hi.integrable_indicator measurableSet_closedBall).smul B
  refine lt_of_le_of_lt (lintegral_mono ?_) hf.hasFiniteIntegral
  intro z
  dsimp only
  by_cases hz : z ∈ tsupport g
  · have hz' : z ∈ S := Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hsup z hz).1)
    rw [Pi.smul_apply,indicator_of_mem hz',smul_eq_mul]
    apply le_trans (rhs_bound hd hM hc hR hC hcore hder θ z)
    unfold f mass B
    rw [indicator_of_mem (in_region hw hsup hz)]
    exact Real.ofReal_le_enorm _
  · have hzero := fderiv_of_notMem_tsupport ℝ hz
    simp [rhs,barDeriv,hzero]

end Flatness.Local.Division
