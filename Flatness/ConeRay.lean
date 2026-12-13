import Flatness.FirstOrder
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Evaluate a lowest-degree polynomial relation on a line.
The terms that vanish on the line lie in the ideal of transverse forms
times the appropriate power of the maximal ideal. -/
noncomputable section
open MvPolynomial
namespace Flatness.Local
namespace Cone
variable {n k d : ℕ} {M W P : Ideal (Poly n)} {v : Fin k → Poly n}
  {a : Point k} {t : Poly n}

lemma ray_step (hv : ∀ i, v i ∈ M) (ht : t ∈ M) (hw : ∀ i, v i - C (a i) * t ∈ W)
    (f : Poly k) (j : ℕ)
    (h : aeval v f ∈ M^j ∧ aeval v f - C (eval a f) * t^j ∈ W*M^(j-1))
    (hzero : j = 0 → aeval v f = C (eval a f)) (i : Fin k) :
    aeval v (f * X i) ∈ M^(j+1) ∧
      aeval v (f * X i) - C (eval a (f * X i)) * t^(j+1) ∈ W*M^j := by
  simp only [map_mul, aeval_X, eval_X, pow_succ]
  refine ⟨Ideal.mul_mem_mul h.1 (hv i),?_⟩
  have h₁ : (aeval v f - C (eval a f) * t^j) * v i ∈ W*M^j := by
    cases j with
    | zero => rw [hzero rfl]; simp
    | succ j =>
      have hm := Ideal.mul_mem_mul h.2 (hv i)
      simpa only [Nat.succ_sub_one, mul_assoc, ← pow_succ] using hm
  have h₂ := Ideal.mul_mem_mul (hw i)
    ((M^j).mul_mem_left (C (eval a f)) (Ideal.pow_mem_pow ht j))
  convert Ideal.add_mem (W*M^j) h₁ h₂ using 1
  ring

lemma ray_monomial (hv : ∀ i, v i ∈ M) (ht : t ∈ M) (hw : ∀ i, v i - C (a i) * t ∈ W)
    (s : Fin k →₀ ℕ) (r : ℂ) :
    aeval v (monomial s r) ∈ M^s.degree ∧
      aeval v (monomial s r) - C (eval a (monomial s r)) * t^s.degree ∈ W*M^(s.degree-1) := by
  induction s using Finsupp.induction with
  | zero => simp [← C_apply]
  | single_add i m s _ hm0 ih =>
    clear hm0
    rw [add_comm,monomial_add_single,map_add,Finsupp.degree_single]
    induction m with
    | zero => simpa using ih
    | succ m ihm =>
      rw [pow_succ,← mul_assoc,← add_assoc]
      have hz : s.degree + m = 0 →
          aeval v (monomial s r * X i ^ m) = C (eval a (monomial s r * X i ^ m)) := by
        intro h
        obtain ⟨hs,hm⟩ := Nat.add_eq_zero_iff.mp h
        have hs' := (Finsupp.degree_eq_zero_iff s).mp hs
        simp [hs',hm,← C_apply]
      simpa only [Nat.add_sub_cancel] using ray_step hv ht hw _ _ ihm hz i

theorem ray (hv : ∀ i, v i ∈ M) (ht : t ∈ M) (hw : ∀ i, v i - C (a i) * t ∈ W)
    {f : Poly k} {j : ℕ} (hf : f.IsHomogeneous j) :
    aeval v f ∈ M^j ∧ aeval v f - C (eval a f) * t^j ∈ W*M^(j-1) := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [map_add, add_mul,add_sub_add_comm]
    exact ⟨Ideal.add_mem _ hp.1 hq.1,Ideal.add_mem _ hp.2 hq.2⟩
  | monomial s r hs =>
    have he : s.degree = j := by
      rw [Finsupp.degree_eq_weight_one,← Pi.one_def]
      exact hs
    rw [← he]
    exact ray_monomial hv ht hw s r

end Cone
end Flatness.Local
