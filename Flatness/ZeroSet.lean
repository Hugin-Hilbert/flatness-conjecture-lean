import Flatness.Threshold
import Mathlib.Algebra.MvPolynomial.Funext

/-! Vanishing loci of nonzero complex polynomials are null, by specialization
in one coordinate and Fubini. -/
open MvPolynomial MeasureTheory
open scoped Topology
noncomputable section
namespace Flatness.Local

theorem nullLoci (n : ℕ) : NullLoci n := by
  induction n with
  | zero =>
    intro p hp
    apply Filter.Eventually.of_forall
    intro x hx
    apply hp
    apply MvPolynomial.funext
    intro y
    rw [map_zero, show y = x from Subsingleton.elim _ _]
    exact hx
  | succ n ih =>
    intro p hp
    let P := finSuccEquiv ℂ n p
    let bad := {c : ℂ | Polynomial.eval (C c) P = 0}
    have hfin : bad.Finite := by
      by_contra h
      apply hp
      apply (finSuccEquiv ℂ n).injective
      rw [map_zero]
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.Infinite.image (C_injective (Fin n) ℂ).injOn h).mono
      rintro _ ⟨c,hc,rfl⟩
      exact hc
    have hgood : ∀ᵐ c ∂(volume : Measure ℂ), c ∉ bad := by
      rw [ae_iff]
      simpa using hfin.measure_zero (volume : Measure ℂ)
    let E : Point (n+1) ≃ᵐ ℂ × Point n :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0
    have he : MeasurePreserving E volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0
    have hpair : ∀ᵐ z ∂(volume : Measure ℂ).prod (volume : Measure (Point n)),
        eval (E.symm z) p ≠ 0 := by
      apply (Measure.ae_prod_iff_ae_ae _).mpr
      · filter_upwards [hgood] with c hc
        filter_upwards [ih (Polynomial.eval (C c) P) hc] with y hy
        unfold P at hy
        rw [eval_polynomial_eval_finSuccEquiv,eval_C] at hy
        have heq : E.symm (c,y) = fun i => Fin.cases c y i := by
          apply E.injective
          rw [E.apply_symm_apply]
          apply Prod.ext
          · rfl
          · funext j
            change y j = Fin.cases c y ((0 : Fin (n+1)).succAbove j)
            simp
        rwa [heq]
      · exact ((isOpen_ne_fun (continuous_eval p) continuous_const).measurableSet).preimage
          E.symm.measurable
    have h := he.quasiMeasurePreserving.ae hpair
    simpa using h

variable {n : ℕ} {ψ : Weight n} {x : Point n}

theorem zeroThreshold_prime (split : MaxRule x ψ) (hψ : ClosedTest x ψ) :
    (primeIdeal (nullLoci n) split).IsPrime :=
  isPrime (nullLoci n) split hψ

theorem zeroThreshold_vanishes (split : MaxRule x ψ) (hψ : ClosedTest x ψ)
    {f : Poly n} (hf : f ∈ primeIdeal (nullLoci n) split) : eval x f = 0 := by
  by_contra h
  have hf' : f ≠ 0 := fun e => h (by rw [e,map_zero])
  have hp := norm_pos_iff.mpr h
  have hcont : ∀ᶠ y in 𝓝 x, ‖eval x f‖/2 < ‖eval y f‖ :=
    (continuous_eval f).norm.continuousAt.eventually (lt_mem_nhds (by linarith))
  apply hf
  refine ⟨hf',1,one_pos,hψ.compare (C := -Real.log (‖eval x f‖/2)) ?_⟩
  filter_upwards [hcont.filter_mono inf_le_left] with y hy
  unfold addLog L
  linarith [Real.log_le_log (half_pos hp) hy.le]

end Flatness.Local
