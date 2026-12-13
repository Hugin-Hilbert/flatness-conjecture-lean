import Flatness.Taylor

/-! The only division input needed is in the single homogeneous layer
of degree 2d+1. Multiplication then gives all higher truncations with the
same choice of the d generators. -/
noncomputable section
namespace Flatness.Local
variable {n d E : ℕ} {P : Ideal (Poly n)} {x : Point n}

lemma propagate_layer {I M : Ideal (Poly n)} {k : ℕ}
    (h : M^k ≤ I ⊔ M^(k+1)) (l : ℕ) : M^k ≤ I ⊔ M^l := by
  have step (j : ℕ) : M^(j+k) ≤ I ⊔ M^(j+1+k) := by
    calc
      _ = M^j * M^k := pow_add _ _ _
      _ ≤ M^j * (I ⊔ M^(k+1)) := Ideal.mul_mono_right h
      _ ≤ _ := by
        rw [Ideal.mul_sup, ← pow_add, show j+(k+1) = j+1+k by omega]
        exact sup_le_sup_right Ideal.mul_le_left _
  have all (j : ℕ) : M^k ≤ I ⊔ M^(j+k) := by
    induction j with
    | zero => simp
    | succ j ih => exact ih.trans (sup_le le_sup_left (step j))
  exact (all l).trans (sup_le le_sup_left
    (le_sup_of_le_right (Ideal.pow_le_pow_right (Nat.le_add_right l k))))

theorem EuclideanDivision.of_layer (h : EuclideanDivision P x E d (2*d+2)) (l : ℕ) :
    EuclideanDivision P x E d l := by
  obtain ⟨w,u,hw,hu,hs,hdiv⟩ := h
  refine ⟨w,u,hw,hu,hs,?_⟩
  unfold jetIdeal at hdiv ⊢
  rw [sup_right_comm] at hdiv ⊢
  exact propagate_layer (k := 2*d+1) hdiv l

end Flatness.Local
