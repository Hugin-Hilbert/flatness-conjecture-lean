import Flatness.MinimalRelation

/-! Linearization modulo the square of a point ideal. The calculation works
one coordinate at a time, so no Jacobian determinant formula is needed. -/
open MvPolynomial
noncomputable section
namespace Flatness.Local
variable {n k : ℕ}

lemma subtract_value (y : Point n) (f : Poly n) :
    f - C (eval y f) ∈ pointIdeal y := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg =>
    rw [map_add,map_add,add_sub_add_comm]
    exact Ideal.add_mem _ hf hg
  | mul_X f j hf =>
    rw [map_mul,eval_X,map_mul]
    have he : f*X j-C (eval y f)*C (y j) =
        f * offset y j + (f-C (eval y f)) * C (y j) := by unfold offset; ring
    rw [he]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (offset_mem _ _)) (Ideal.mul_mem_right _ _ hf)

private lemma product_error (y : Point n) (J : Ideal (Poly n)) (hs : pointIdeal y ^ 2 ≤ J)
    (p q a b : Poly n) (hp : p-C (eval y p)-a ∈ J) (hq : q-C (eval y q)-b ∈ J) :
    p*q - C (eval y p * eval y q) - (a*C (eval y q) + C (eval y p)*b) ∈ J := by
  rw [sq] at hs
  have he := hs (Ideal.mul_mem_mul (subtract_value y p) (subtract_value y q))
  have hc := J.add_mem he (J.add_mem (J.mul_mem_right (C (eval y q)) hp)
    (J.mul_mem_left (C (eval y p)) hq))
  rw [map_mul]
  convert hc using 1
  ring

/-- If all but one coordinate difference already lie in J, the residue
of f to first order is its corresponding partial times the last difference. -/
theorem first_order (v : Fin k → Fin n) (i : Fin k) (y : Point n) (J : Ideal (Poly n))
    (hs : pointIdeal y ^ 2 ≤ J) (hothers : ∀ j, j ≠ i → offset y (v j) ∈ J)
    (f : Poly k) :
    rename v f - C (eval y (rename v f)) -
      C (eval y (rename v (pderiv i f))) * offset y (v i) ∈ J := by
  have hx (j : Fin k) :
      rename v (X j) - C (eval y (rename v (X j))) -
      C (eval y (rename v (pderiv i (X j)))) * offset y (v i) ∈ J := by
    by_cases h : j = i
    · subst j; simp [offset]
    · simpa [offset,pderiv_X_of_ne h] using hothers j h
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add,add_mul]
    convert J.add_mem hp hq using 1
    ring
  | mul_X p j hp =>
    have he := product_error y J hs _ _ _ _ hp (hx j)
    simp only [pderiv_mul,map_mul,map_add]
    rw [map_mul] at he
    convert he using 1
    ring

lemma cancel_scalar {J : Ideal (Poly n)} {a : ℂ} {f : Poly n} (ha : a ≠ 0)
    (h : C a * f ∈ J) : f ∈ J := by
  have h' := J.mul_mem_left (C a⁻¹) h
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul] at h'

theorem eliminate_one (v : Fin k → Fin n) (i : Fin k) (y : Point n)
    (J : Ideal (Poly n)) (hs : pointIdeal y ^ 2 ≤ J)
    (hothers : ∀ j, j ≠ i → offset y (v j) ∈ J)
    (f : Poly k) (hf : rename v f ∈ J) (hd : eval y (rename v (pderiv i f)) ≠ 0) :
    offset y (v i) ∈ J := by
  have he := first_order v i y J hs hothers f
  by_cases h0 : eval y (rename v f) = 0
  · rw [h0,map_zero,sub_zero] at he
    apply cancel_scalar hd
    simpa using J.sub_mem hf he
  · let p := rename v f
    let a : Poly n := C (eval y p)
    rw [sq] at hs
    have hsq := hs (Ideal.mul_mem_mul (subtract_value y p) (subtract_value y p))
    have ha : a*a ∈ J := by
      have hi := J.sub_mem hsq (J.mul_mem_right (p-2*a) hf)
      change (p-a)*(p-a) - p*(p-2*a) ∈ J at hi
      convert hi using 1
      ring
    have hone : (1 : Poly n) ∈ J := by
      apply cancel_scalar h0
      rw [mul_one]
      exact cancel_scalar h0 ha
    simpa using J.mul_mem_left (offset y (v i)) hone

end Flatness.Local
