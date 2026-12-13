import Flatness.DivisionRecover
import Flatness.ConeWeight
import Flatness.Main

/-! One scalar equation for the Euclidean division bound.

The cutoff agrees with the input polynomial along a cone around ker w.
The auxiliary weight has a singularity only at the center. Thus an ordinary
compact cutoff produces no additional singularity on the outer annulus.
Taking M large makes the weighted estimate detect the desired finite jet. -/
noncomputable section
open MeasureTheory Set Filter MvPolynomial
open scoped Topology ContDiff
namespace Flatness.Local.Division
variable {n : ℕ}

/-- The scalar problem used below. The geometric inclusion uses only
the fixed exponent 2 in the decay at infinity. -/
def ScalarProblem (n : ℕ) : Prop :=
  ∀ {d k M : ℕ} (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n)
    {θ : Weight n}, LogForm θ → 0 < M → 0 < d →
      ∀ {g : Point n → ℂ}, ContDiff ℝ 1 g →
        (∫⁻ z, rhs g (phi e x M θ) z) < ⊤ →
        ∃ H : Point n → ℂ, Differentiable ℂ H ∧
          (∫⁻ z, weighted e x M θ (fun z => g z - H z) z) < ⊤

theorem remainders (solve : ScalarProblem n) (A : Stage n)
    {w : Fin A.d → Poly n} (W : Cone.DivisionWeight A w)
    (e : Point n ≃L[ℂ] (Point A.d × Point (n-A.d)))
    (hw : ∀ z, (e (z-A.x)).1 = fun i => eval z (w i))
    (hd : 0 < A.d) (hdn : A.d < n) {l : ℕ} (hl : 0 < l) :
    pointIdeal A.x ^ (2*A.d+1) ≤ jetIdeal A.ideal A.x l ⊔ generated w := by
  intro P hP
  let M := 2*l*(n+1)+1
  have hM : 0 < M := Nat.succ_pos _
  obtain ⟨U,hU,hint⟩ := damped_nat W (2*A.d-1) (by omega)
  obtain ⟨R,hR,hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨g,hg,_,hsup,hcore,C,hC,hder⟩ := division_cutoff hd hdn A.x e hP W.positive hR
  have hg' : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hb := cutoff_integral hd hM W.positive hR hC hw hsup hcore hder
    (hint.mono_set hsmall)
  obtain ⟨H,hH,hsol⟩ := solve e A.x W.form hM hd hg' hb
  obtain ⟨Q,hQ⟩ := polynomial_solution W.form hsup hH hsol
  have hm : AEStronglyMeasurable (fun z => g z - H z) volume :=
    (hg.continuous.sub hH.continuous).aestronglyMeasurable
  have hg0 : g A.x = 0 := by
    rw [hcore _ (by simpa using (half_pos hR).le) (by simp)]
    obtain ⟨B,_,hb'⟩ := order_pow A.x (2*A.d+1) hP
    have h := hb'.self_of_nhds
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [sub_self,norm_zero,zero_pow (by omega : 2*A.d+1 ≠ 0),mul_zero] using h
  have hfinite := finite_cutoff W.form hg' hg0 hw hsup (damped_nat W 2 (by decide))
  have hmem : Q ∈ A.ideal := by
    apply W.mem
    have := finite_difference W.form hH.continuous hfinite (local_density W.form hm hsol)
    simp_rw [hQ] at this
    exact this
  have hjet := restriction_jet (P := P) (Q := Q) hd hdn e hl (show 2*l*(n+1) < M by
    exact Nat.lt_succ_self _) W.positive hR hw hcore hQ W.form hm hsol
  rw [jetIdeal,sup_right_comm, sup_assoc]
  exact (sub_add_cancel P Q) ▸
    (Submodule.add_mem _ (show P-Q ∈ A.ideal ⊔ (generated w ⊔ pointIdeal A.x ^ l) from
      (le_sup_right : generated w ⊔ pointIdeal A.x ^ l ≤ A.ideal ⊔ _) hjet)
      ((le_sup_left : A.ideal ≤ A.ideal ⊔ (generated w ⊔ pointIdeal A.x ^ l)) hmem))

theorem division_of_scalar (solve : ScalarProblem n) (split : TwoWeightSplit n) :
    DivisionEstimate n := by
  intro A hψ _ E hE hen hc hd
  obtain ⟨w,u,hw,hs,hwm,hum,hfirst,⟨W⟩⟩ :=
    A.division_weight split (ball_tables n) hψ hE hen hc
  obtain ⟨e,he⟩ := Cone.full_coordinates hw hs
  exact ⟨w,u,hwm,hum,hfirst,
    remainders solve A W e he hd (hE.trans_le hen) (by omega)⟩

end Flatness.Local.Division
