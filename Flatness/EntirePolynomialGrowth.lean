import Flatness.Threshold
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Lagrange

/-! Polynomial growth bounds on complex coordinate space. Cauchy's
inequality truncates each one-variable Taylor expansion. Interpolating on
a fixed set of nodes then lowers the dimension. -/
noncomputable section
open Metric Set
namespace Flatness.Local

private lemma vanishing_high_derivs {d : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖f z‖ ≤ C*(1+‖z‖)^d) {m : ℕ} (hm : d < m) :
    iteratedDeriv m f 0 = 0 := by
  apply norm_le_zero_iff.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  let D := (m.factorial : ℝ)*C*2^d
  let R := max 1 (D/ε)
  have hR : 1 ≤ R := le_max_left _ _
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hbound (z : ℂ) (hz : z ∈ sphere 0 R) : ‖f z‖ ≤ C*(2*R)^d := by
    refine (h z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) hc)
    rw [mem_sphere_zero_iff_norm.mp hz]
    linarith
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hpos hf.diffContOnCl
    hbound).trans ?_
  have hle : D ≤ R*ε := (div_le_iff₀ hε).mp (le_max_right _ _)
  rw [div_le_iff₀ (pow_pos hpos _)]
  calc
    (m.factorial : ℝ) * (C*(2*R)^d) = D * R^d := by unfold D; ring
    _ ≤ R*ε * R^d := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = ε*R^(d+1) := by ring
    _ ≤ ε*R^m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hm) hε.le

private lemma polynomial_slice {d : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖f z‖ ≤ C*(1+‖z‖)^d) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧ ∀ z, f z = P.eval z := by
  let a := fun m : ℕ => (↑m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0
  refine ⟨∑ m ∈ Finset.range (d+1), Polynomial.C (a m) * Polynomial.X ^ m,?_,?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  · intro z
    have ht := Complex.taylorSeries_eq_of_entire' 0 z hf
    rw [tsum_eq_sum (s := Finset.range (d+1))] at ht
    · rw [← ht, Polynomial.eval_finsetSum]
      simp [a]
    · intro m hm
      have hl : d < m := by simp only [Finset.mem_range] at hm; omega
      rw [vanishing_high_derivs hf hc h hl, mul_zero, zero_mul]

private lemma growth_cons {n d : ℕ} {H : Point (n+1) → ℂ} {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ z, ‖H z‖ ≤ C*(1+‖z‖)^d) (t : ℂ) (w : Point n) :
    ‖H (Fin.cons t w)‖ ≤ C*(1+‖t‖)^d * (1+‖w‖)^d := by
  have hn : ‖(Fin.cons t w : Point (n+1))‖ ≤ ‖t‖ + ‖w‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      simpa only [Fin.cons_succ] using
        (norm_le_pi_norm w j).trans (le_add_of_nonneg_left (norm_nonneg t))
  rw [mul_assoc,← mul_pow]
  exact (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by nlinarith [mul_nonneg (norm_nonneg t) (norm_nonneg w)]) _) hc)

private lemma eval_in_first {n : ℕ} (P : Polynomial ℂ) (z : Point (n+1)) :
    MvPolynomial.eval z (P.eval₂ MvPolynomial.C (MvPolynomial.X 0)) = P.eval (z 0) := by
  have he : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id ℂ := by
    exact RingHom.ext fun a => by simp
  rw [Polynomial.hom_eval₂,he,MvPolynomial.eval_X,Polynomial.eval₂_id]

/-- A uniform polynomial growth bound implies polynomiality in all
variables. Interpolate the first variable at 0, ..., d, then use induction
on the remaining variables at those finitely many nodes. -/
theorem entire_growth_polynomial {d n : ℕ} {H : Point n → ℂ}
    (hH : Differentiable ℂ H) {C : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖H z‖ ≤ C*(1+‖z‖)^d) :
    ∃ p : Poly n, ∀ z, H z = MvPolynomial.eval z p := by
  induction n generalizing C with
  | zero =>
    refine ⟨MvPolynomial.C (H 0),fun z => ?_⟩
    rw [MvPolynomial.eval_C,Subsingleton.elim z 0]
  | succ n ih =>
    let S := Finset.range (d+1)
    let v := fun j : ℕ => (j:ℂ)
    have hv : InjOn v S := fun _ _ _ _ he => Nat.cast_injective (R := ℂ) he
    have hs (j : ℕ) : ∃ p : Poly n, ∀ w : Point n,
        H (Fin.cons (v j) w) = MvPolynomial.eval w p := by
      have hh : Differentiable ℂ (fun w : Point n => (Fin.cons (v j) w : Point (n+1))) := by
        rw [differentiable_pi]
        intro i
        cases i using Fin.cases with
        | zero => exact differentiable_const _
        | succ k => exact differentiable_apply k
      exact ih (hH.comp hh) (C := C*(1+‖v j‖)^d) (by positivity) (growth_cons hc h _)
    choose P hP using hs
    refine ⟨∑ j ∈ S, MvPolynomial.rename Fin.succ (P j) *
      (Lagrange.basis S v j).eval₂ MvPolynomial.C (MvPolynomial.X 0),fun z => ?_⟩
    let w := Fin.tail z
    let f := fun t : ℂ => H (Fin.cons t w)
    have hf : Differentiable ℂ f := by
      refine hH.comp (f := fun t : ℂ => (Fin.cons t w : Point (n+1))) ?_
      rw [differentiable_pi]
      intro i
      cases i using Fin.cases with
      | zero => exact differentiable_id
      | succ k => exact differentiable_const _
    have hg (t : ℂ) : ‖f t‖ ≤ C*(1+‖w‖)^d * (1+‖t‖)^d := by
      rw [mul_right_comm]
      exact growth_cons hc h t w
    obtain ⟨p,hpdeg,hp⟩ := polynomial_slice hf (by positivity) hg
    have hpd : p.degree < (S.card : WithBot ℕ) := by
      refine (Polynomial.natDegree_le_iff_degree_le.mp hpdeg).trans_lt ?_
      apply WithBot.coe_lt_coe.mpr
      simp [S]
    have he : H z = p.eval (z 0) := by simpa [f,w] using hp (z 0)
    rw [he,Lagrange.eq_interpolate hv hpd,Lagrange.interpolate_apply,
      Polynomial.eval_finsetSum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,MvPolynomial.eval_rename,eval_in_first,
      Polynomial.eval_mul,Polynomial.eval_C,← hp]
    exact congrArg (· * _) (hP j w)

end Flatness.Local
