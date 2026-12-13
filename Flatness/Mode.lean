import Flatness.Torus

/-! Extract a single integral frequency from a weighted angular estimate.
The energy estimate concerns the whole family before frequency selection. -/
noncomputable section
open MeasureTheory Real Set
open scoped Pointwise
namespace Flatness.Local
variable {n : ℕ} {A K : Set (V n)}

def angularIntegral (H : TorusFamily n) (A : Set (V n)) : ENNReal :=
  ∫⁻ y, ENNReal.ofReal (exp (2 * gap 0 A y) * energy (H.F (complexVec y))) ∂volume

lemma gap_upper (v : Z n) (y : V n) (hc : IsCompact A) (ha : A.Nonempty) :
    gap (grid v) A y ≤ gap 0 A y + dot v y := by
  let f := fun a : V n => ∑ i, (grid v i - a i) * y i
  have hcont : Continuous f := continuous_finsetSum _ fun i _ =>
    (continuous_const.sub (continuous_apply i)).mul continuous_const
  have hbd := (hc.image hcont).bddBelow
  rw [← sub_le_iff_le_add]
  apply le_csInf (ha.image _)
  rintro _ ⟨a,ha',rfl⟩
  have h : gap (grid v) A y ≤ f a := csInf_le hbd ⟨a,ha',rfl⟩
  apply (sub_le_sub_right h _).trans
  exact le_of_eq (by simp [f,grid,dot,sub_mul,Finset.sum_sub_distrib])

theorem exists_mode (H : TorusFamily n) (hc : IsCompact A) (ha : A.Nonempty)
    (hi : angularIntegral H A < ⊤) : ∃ v : Z n, modeIntegral (grid v) A < ⊤ := by
  obtain ⟨w,hw⟩ := H.nonzero
  obtain ⟨v,hv⟩ := nonzero_coeff hw
  have h0 : coeffL v (H.F 0) ≠ 0 := by
    intro h
    rw [H.propagate,h,mul_zero] at hv
    exact hv rfl
  let c := ‖coeffL v (H.F 0)‖ ^ 2
  have hc' : 0 < c := pow_pos (norm_pos_iff.mpr h0) _
  have hpoint (y : V n) :
      c * exp (2 * gap (grid v) A y) ≤
        exp (2 * gap 0 A y) * energy (H.F (complexVec y)) := by
    have hle := coeff_le_energy v (H.F (complexVec y))
    rw [H.propagate,norm_mul,mul_pow,Complex.norm_exp_ofReal] at hle
    have hh : 2 * gap (grid v) A y ≤ 2 * gap 0 A y + 2 * dot v y :=
      by linarith [gap_upper v y hc ha]
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh) hc'.le).trans ?_
    rw [exp_add,show exp (2*dot v y) = exp (dot v y)^2 by
      rw [two_mul,exp_add,sq]]
    exact (le_of_eq (by unfold c; ring)).trans
      (mul_le_mul_of_nonneg_left hle (exp_pos _).le)
  have hbound : ENNReal.ofReal c * modeIntegral (grid v) A ≤ angularIntegral H A := by
    rw [modeIntegral,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro y
    dsimp only
    rw [← ENNReal.ofReal_mul hc'.le]
    exact ENNReal.ofReal_le_ofReal (hpoint y)
  refine ⟨v,lt_top_iff_ne_top.mpr fun he => ?_⟩
  rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc').ne'] at hbound
  exact hi.not_ge hbound

/-- The analytic input of Section 7, in logarithmic angular coordinates. -/
def TorusEstimate (K : Set (V n)) : Prop :=
  ∀ {ψ s}, History K ψ s → ∀ x, OnTorus x → ClosedTest x ψ → Failure x ψ →
    ∀ b : V n, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (t : ℝ) (H : TorusFamily n), t ∈ Icc 0 1 ∧
        angularIntegral H (enlarged K b s t ε) < ⊤

theorem finite_mode (h : TorusEstimate K) (hk : IsCompact K) (h0 : 0 ∈ K)
    {ψ s} (hist : History K ψ s) {x} (hx : OnTorus x) (hc : ClosedTest x ψ)
    (hf : Failure x ψ) : FiniteMode K s := by
  intro b ε hε hε'
  obtain ⟨t,H,ht,hint⟩ := h hist x hx hc hf b ε hε hε'
  have hA : IsCompact (enlarged K b s t ε) :=
    (isCompact_singleton.add (hk.smul _)).add (isCompact_Icc.smul _)
  have hn : (enlarged K b s t ε).Nonempty := by
    refine ⟨b,mem_add.mpr ⟨b,?_,0,?_,add_zero b⟩⟩
    · exact mem_add.mpr ⟨b,rfl,0,mem_smul_set.mpr ⟨0,h0,smul_zero _⟩,add_zero b⟩
    · exact mem_smul_set.mpr ⟨0,⟨le_rfl,zero_le_one⟩,smul_zero _⟩
  obtain ⟨v,hv⟩ := exists_mode H hA hn hint
  exact ⟨v,t,ht,hv⟩

end Flatness.Local
