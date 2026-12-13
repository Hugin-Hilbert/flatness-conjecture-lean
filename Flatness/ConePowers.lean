import Flatness.ConeInitial

/-! Propagate the cone condition through removal of one coordinate.
Modulo the prime and one higher degree, the chosen ideal generates every
sufficiently large layer from the previous layer. -/
noncomputable section
open MvPolynomial
namespace Flatness.Local.Cone
variable {n m j : ℕ} {P M V W T : Ideal (Poly n)}

lemma remove_power (hv : V ≤ M) (hvt : V ≤ W ⊔ T) (htm : T ≤ M) (j : ℕ) :
    V^(j+1) ≤ W*M^j ⊔ T^(j+1) := by
  induction j with
  | zero => simpa using hvt
  | succ j ih =>
    rw [pow_succ V, pow_succ T]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.sup_mul]
    refine sup_le (le_sup_of_le_left ?_) ?_
    · rw [mul_assoc,pow_succ]
      exact Ideal.mul_mono_right (Ideal.mul_mono_right hv)
    · rw [mul_comm (T^_) V]
      -- Here the extra factor not selected by the induction can lie in W or T.
      refine (Ideal.mul_mono_left hvt).trans ?_
      rw [Ideal.sup_mul]
      exact sup_le_sup (Ideal.mul_mono_right (Ideal.pow_right_mono
        htm _)) (le_of_eq (mul_comm _ _))

lemma repeat_forms (hv : V ≤ M) (hc : M^(m+1) ≤ P ⊔ V*M^m ⊔ M^(m+2)) (j : ℕ) :
    M^(j+m) ≤ P ⊔ V^j * M^m ⊔ M^(j+m+1) := by
  induction j with
  | zero => simp only [zero_add,pow_zero,one_mul]; exact le_sup_of_le_left le_sup_right
  | succ j ih =>
    rw [show j.succ+m = j+m+1 by omega, pow_succ M (j+m)]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.sup_mul,Ideal.sup_mul, ← pow_succ M (j+m+1)]
    refine sup_le (sup_le (le_sup_of_le_left (le_sup_of_le_left Ideal.mul_le_right)) ?_) le_sup_right
    rw [mul_assoc,← pow_succ]
    refine (Ideal.mul_mono_right hc).trans ?_
    rw [Ideal.mul_sup,Ideal.mul_sup,← mul_assoc,← pow_succ]
    refine sup_le_sup (sup_le_sup_right Ideal.mul_le_left _) ?_
    calc
      _ ≤ M^j * M^(m+2) := Ideal.mul_mono_left (Ideal.pow_right_mono hv j)
      _ = _ := by rw [← pow_add, show j+(m+2) = j+m+1+1 by omega]

lemma descend_forms (hv : V ≤ M) (hc : M^(m+1) ≤ P ⊔ V*M^m ⊔ M^(m+2))
    (hd : V^(j+1) ≤ P ⊔ W*M^j ⊔ M^(j+2)) :
    M^(j+m+1) ≤ P ⊔ W*M^(j+m) ⊔ M^(j+m+2) := by
  have h := repeat_forms hv hc (j+1)
  rw [show j+1+m = j+m+1 by omega] at h
  refine h.trans (sup_le (sup_le (le_sup_of_le_left le_sup_left) ?_) le_sup_right)
  refine (Ideal.mul_mono_left hd).trans ?_
  rw [Ideal.sup_mul,Ideal.sup_mul,mul_assoc,← pow_add,← pow_add,
    show j+2+m = j+m+2 by omega]
  exact sup_le_sup_right (sup_le_sup_right Ideal.mul_le_right _) _

variable {x : Point n} {k : ℕ} {v : Fin k → Poly n} {a : Point k} {t : Poly n}

theorem scaled_power {p : Poly k} (h : p.IsHomogeneous (j+1))
    (hv : ∀ i, v i ∈ M) (ht : t ∈ M) (hw : ∀ i, v i - C (a i)*t ∈ W)
    (ha : eval a p ≠ 0) (hp : aeval v p ∈ P ⊔ M^(j+2)) :
    generated v^(j+1) ≤ P ⊔ W*M^j ⊔ M^(j+2) := by
  let J := P ⊔ W*M^j ⊔ M^(j+2)
  let T := Ideal.span ({t} : Set (Poly n))
  have htm : T ≤ M := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)
  have hvt : generated v ≤ W ⊔ T := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,hw i,_,T.mul_mem_left (C (a i))
      (Ideal.subset_span (Set.mem_singleton _)),sub_add_cancel _ _⟩
  have hvm : generated v ≤ M := Ideal.span_le.mpr (Set.range_subset_iff.mpr hv)
  refine (remove_power hvm hvt htm j).trans (sup_le (le_sup_of_le_left le_sup_right) ?_)
  unfold T
  rw [Ideal.span_singleton_pow]
  refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
  change t^(j+1) ∈ J
  apply cancel_scalar ha
  have hrel : aeval v p - C (eval a p) * t^(j+1) ∈ W*M^j :=
    (ray hv ht hw h).2
  have hl : aeval v p ∈ J := (show P ⊔ M^(j+2) ≤ J from sup_le_sup_right le_sup_left _) hp
  have hr : aeval v p - C (eval a p) * t^(j+1) ∈ J :=
    (show W*M^j ≤ J from le_sup_of_le_left le_sup_right) hrel
  simpa only [sub_sub_cancel] using J.sub_mem hl hr

end Flatness.Local.Cone
