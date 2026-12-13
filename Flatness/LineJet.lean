import Flatness.ConeLinear
import Flatness.LineJetLead

/-! Detection of a nonzero truncated polynomial class on a linear slice.
Substituting the slice coordinates changes a representative only by an
element of the ideal of the transverse linear forms. -/
noncomputable section
open MvPolynomial Filter
open scoped Topology
namespace Flatness.Local
variable {n d k l m : ℕ}
namespace LineJet

def applyLinear (A : Point k →ₗ[ℂ] Point n) (v : Fin k → Poly m) (i : Fin n) : Poly m :=
  ∑ j, C (A (Pi.single j 1) i) * v j

lemma applyLinear_eval (A : Point k →ₗ[ℂ] Point n) (v : Fin k → Poly m)
    (y : Point m) (i : Fin n) :
    eval y (applyLinear A v i) = A (fun j => eval y (v j)) i := by
  have he : (fun j => eval y (v j)) = ∑ j, eval y (v j) • (Pi.single j 1 : Point k) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum,Finset.sum_apply]
  simp only [applyLinear,map_sum,map_mul,eval_C,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

lemma applyLinear_mem (A : Point k →ₗ[ℂ] Point n) {v : Fin k → Poly m}
    {I : Ideal (Poly m)} (hv : ∀ i, v i ∈ I) (i : Fin n) : applyLinear A v i ∈ I :=
  Ideal.sum_mem _ fun j _ => I.mul_mem_left _ (hv j)

lemma substitution (v : Fin k → Poly n) (y : Point n) (p : Poly k) :
    eval y (aeval v p) = eval (fun j => eval y (v j)) p :=
  comp_aeval_apply v (aeval y) p

lemma difference {I : Ideal (Poly n)} {g : Fin n → Poly n}
    (h : ∀ i, X i - g i ∈ I) (p : Poly n) : p - aeval g p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C,algebraMap_eq,sub_self]; exact I.zero_mem
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,aeval_X]
    have ht := I.add_mem (I.mul_mem_left p (h i)) (I.mul_mem_right (g i) hp)
    convert ht using 1
    ring

lemma low_component {P : Poly n} {v : Fin k → Poly n} {x : Point n}
    (hv : ∀ i, v i ∈ pointIdeal x) (p : Poly k) (I : Ideal (Poly n))
    (hdiff : P - aeval v p ∈ I) (hp : P ∉ I ⊔ (pointIdeal x)^l) :
    ∃ j < l, homogeneousComponent j p ≠ 0 := by
  by_contra! hn
  apply hp
  refine Submodule.mem_sup.mpr ⟨_,hdiff,aeval v p,?_,sub_add_cancel _ _⟩
  rw [← sum_homogeneousComponent p,map_sum]
  apply Ideal.sum_mem
  intro j _
  rcases lt_or_ge j l with h|h
  · rw [hn j h,map_zero]; exact Ideal.zero_mem _
  have hj := (Cone.ray hv (t := 0) (pointIdeal x).zero_mem
    (W := ⊤) (a := 0) (fun _ => Submodule.mem_top)
    (homogeneousComponent_isHomogeneous j p)).1
  exact Ideal.pow_le_pow_right h hj

end LineJet

open LineJet in
/-- A nonzero class modulo the transverse forms and order l gives a witness
direction along the slice through x. -/
theorem line_jet {x : Point n} {w : Fin d → Poly n} {P : Poly n}
    (hd : d < n) (hl : 0 < l) (e : Point n ≃L[ℂ] (Point d × Point (n-d)))
    (hw : ∀ i y, eval y (w i) = (e (y-x)).1 i) (hp : P ∉ generated w ⊔ (pointIdeal x)^l) :
    ∃ y : Point n, (e y).1 = 0 ∧ y ≠ 0 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, C * t^l ≤ ‖eval (x + (t:ℂ) • y) P‖ := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  let A := e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℂ (Point d) (Point (n-d)))
  let B := (LinearMap.snd ℂ (Point d) (Point (n-d))).comp e.toLinearEquiv.toLinearMap
  let D := e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inl ℂ (Point d) (Point (n-d)))
  let v := applyLinear B (offset x)
  let r := fun i => C (x i) + applyLinear A (X : Fin (n-d) → Poly (n-d)) i
  have hv : ∀ i, v i ∈ pointIdeal x := applyLinear_mem B (offset_mem x)
  have hr (a : Point (n-d)) : (fun i => eval a (r i)) = x + A a := by
    ext i
    simp only [r,map_add,eval_C,applyLinear_eval,eval_X,Pi.add_apply]
  have hv' (y : Point n) : (fun i => eval y (v i)) = (e (y-x)).2 := by
    ext i
    simp only [v,applyLinear_eval,offset,map_sub,eval_X,eval_C]
    rw [← map_sub]
    rfl
  have hgen (i : Fin n) : X i - aeval v (r i) ∈ generated w := by
    have he : X i - aeval v (r i) = applyLinear D w i := by
      apply MvPolynomial.funext
      intro y
      have hsplit : A (e (y-x)).2 + D (e (y-x)).1 = y-x := by
        change e.symm (0,(e (y-x)).2) + e.symm ((e (y-x)).1,0) = y-x
        rw [← map_add,Prod.mk_add_mk,zero_add,add_zero,Prod.mk.eta,e.symm_apply_apply]
      have hri := congrFun (hr (e (y-x)).2) i
      rw [map_sub,eval_X,substitution,hv',applyLinear_eval]
      simp only [hw]
      rw [hri]
      have hs := congrFun hsplit i
      simp only [Pi.add_apply,Pi.sub_apply] at hs ⊢
      rw [← sub_sub,← hs,add_sub_cancel_left]
    rw [he]
    exact applyLinear_mem D (v := w) (I := generated w)
      (fun j => Ideal.subset_span (Set.mem_range_self j)) i
  have hdiff : P - aeval v (aeval r P) ∈ generated w := by
    rw [comp_aeval_apply]
    exact difference hgen P
  obtain ⟨a,ha,c,hc,hs⟩ := leading (Nat.sub_pos_of_lt hd)
    (low_component hv (aeval r P) _ hdiff hp)
  have he : e (A a) = (0,a) := e.apply_symm_apply _
  refine ⟨A a,congrArg Prod.fst he,?_,c,hc,?_⟩
  · intro h
    rw [h,map_zero] at he
    exact ha (congrArg Prod.snd he.symm)
  · filter_upwards [hs] with t ht
    rwa [substitution,hr,map_smul] at ht

end Flatness.Local
