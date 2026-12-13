import Flatness.ConeRay

/-! Any tuple longer than the dimension satisfies a nonzero relation.
Its first homogeneous component yields a relation in a single graded layer. -/
noncomputable section
open MvPolynomial
namespace Flatness.Local.Cone
variable {n k d : ℕ} {P : Ideal (Poly n)} {x : Point n} {v : Fin k → Poly n}

lemma point_zero {p : Poly n} (h : p ∈ pointIdeal x) : eval x p = 0 := by
  have hk : pointIdeal x ≤ RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change eval x (X i - C (x i)) = 0
    rw [map_sub,eval_X,eval_C,sub_self]
  exact hk h

lemma constant_zero (hPM : P ≤ pointIdeal x) (hv : ∀ i, v i ∈ pointIdeal x)
    {p : Poly k} (hp : aeval v p ∈ P) : MvPolynomial.coeff 0 p = 0 := by
  have he : eval x (aeval v p) = eval (0 : Point k) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c => rw [aeval_C,algebraMap_eq,eval_C,eval_C]
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X p i _ =>
      rw [map_mul,map_mul,map_mul,aeval_X,eval_X,point_zero (hv i),Pi.zero_apply,mul_zero,mul_zero]
  rw [eval_zero,constantCoeff_eq] at he
  exact he.symm.trans (point_zero (hPM hp))

lemma nonzero_direction {p : Poly k} {j : ℕ} (hp : p.IsHomogeneous j)
    (h : p ≠ 0) (hj : 0 < j) :
    ∃ (a : Point k) (i : Fin k), a i ≠ 0 ∧ eval a p ≠ 0 := by
  obtain ⟨a,ha⟩ : ∃ a, eval a p ≠ 0 := by
    by_contra! hn
    exact h (hp.eq_zero_of_forall_eval_eq_zero hn)
  have h0 : a ≠ 0 := by
    intro he
    apply ha
    rw [he,eval_zero,constantCoeff_eq]
    exact hp.coeff_eq_zero (by simpa using hj.ne)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h0
  exact ⟨a,i,hi,ha⟩

theorem initial_relation (dim : HasDimension P d) (hdk : d < k)
    (hPM : P ≤ pointIdeal x) (hv : ∀ i, v i ∈ pointIdeal x) :
    ∃ (j : ℕ) (p : Poly k) (a : Point k) (i : Fin k), 0 < j ∧ p.IsHomogeneous j ∧
      a i ≠ 0 ∧ eval a p ≠ 0 ∧ aeval v p ∈ P ⊔ pointIdeal x ^ (j+1) := by
  classical
  obtain ⟨f,hf,hmem⟩ : ∃ f, f ≠ 0 ∧ aeval v f ∈ P := by
    by_contra! h
    apply hdk.not_ge
    apply dim.2
    refine ⟨(aeval v).toRingHom,fun c => ?_,?_⟩
    · change aeval v (C c) = C c
      rw [aeval_C,algebraMap_eq]
    · intro f hpf
      exact Classical.byContradiction fun hn => h f hn hpf
  have hex : ∃ j, homogeneousComponent j f ≠ 0 := by
    by_contra! h
    apply hf
    simpa only [h,Finset.sum_const_zero] using (sum_homogeneousComponent f).symm
  let j := Nat.find hex
  have hj : homogeneousComponent j f ≠ 0 := Nat.find_spec hex
  have hpos : 0 < j := Nat.pos_of_ne_zero (fun hz => hj (by
    rw [hz,homogeneousComponent_zero,constant_zero hPM hv hmem,map_zero]))
  have hdeg := homogeneousComponent_isHomogeneous j f
  obtain ⟨a,i,hA,hp⟩ := nonzero_direction hdeg hj hpos
  refine ⟨j,_,a,i,hpos,hdeg,hA,hp,?_⟩
  let J := P ⊔ pointIdeal x ^ (j+1)
  let S := Finset.range (f.totalDegree+1)
  have hjS : j ∈ S := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_of_not_gt (fun h => hj (homogeneousComponent_eq_zero _ _ h))))
  have hsum : (∑ r ∈ S.erase j, aeval v (homogeneousComponent r f)) ∈ J := by
    apply Ideal.sum_mem
    intro r hr
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hr).1 with h|h
    · have h0 : homogeneousComponent r f = 0 := by
        by_contra hn
        exact h.not_ge (Nat.find_min' hex hn)
      rw [h0,map_zero]
      exact J.zero_mem
    · have hpow := (ray hv (t := 0) (pointIdeal x).zero_mem (W := ⊤) (a := a)
        (fun _ => Submodule.mem_top) (homogeneousComponent_isHomogeneous r f)).1
      exact (show pointIdeal x ^ r ≤ J from
        le_sup_of_le_right (Ideal.pow_le_pow_right h)) hpow
  have ht : (∑ r ∈ S, aeval v (homogeneousComponent r f)) ∈ J := by
    rw [← map_sum,sum_homogeneousComponent]
    exact (show P ≤ J from le_sup_left) hmem
  rw [← Finset.add_sum_erase S _ hjS] at ht
  simpa only [add_sub_cancel_right] using J.sub_mem ht hsum

end Flatness.Local.Cone
