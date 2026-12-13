import Flatness.ConePowers

/-! Select linear forms for the cone bound by repeatedly eliminating the
direction of a nonzero homogeneous component. -/
noncomputable section
open MvPolynomial
namespace Flatness.Local
namespace Cone
variable {n k d E : ℕ} {P : Ideal (Poly n)} {x : Point n}

abbrev linear (x : Point n) := Submodule.span ℂ (Set.range (offset x))

lemma linear_mem {t : Poly n} (ht : t ∈ linear x) : t ∈ pointIdeal x := by
  induction ht using Submodule.span_induction with
  | mem f hf => obtain ⟨i,rfl⟩ := hf; exact offset_mem _ _
  | zero => exact Ideal.zero_mem _
  | add f g _ _ ih jh => exact Ideal.add_mem _ ih jh
  | smul c f _ ih => rw [smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ ih

def Attains (v : Fin k → Poly n) : Prop :=
  ∀ b : Point k, ∃ y : Point n, ∀ i, eval y (v i) = b i

lemma Attains.independent {v : Fin k → Poly n} (hv : Attains v) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨y,hy⟩ := hv (Pi.single i 1)
  have hh := congrArg (eval y) hc
  simpa only [map_sum,smul_eq_C_mul,map_mul,eval_C,hy,Pi.single_apply,
    mul_ite,mul_one,mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_zero] using hh

lemma reduce_one (dim : HasDimension P d) (hdk : d < k+1)
    (hPM : P ≤ pointIdeal x) (v : Fin (k+1) → Poly n) (hv : ∀ i, v i ∈ linear x)
    (honto : Attains v) (m : ℕ) (hc : pointIdeal x ^ (m+1) ≤
      P ⊔ generated v * pointIdeal x ^ m ⊔ pointIdeal x ^ (m+2)) :
    ∃ (w : Fin k → Poly n) (t : Poly n) (l : ℕ), (∀ i, w i ∈ linear x) ∧ Attains w ∧ t ∈ linear x ∧
      generated v ≤ generated w ⊔ Ideal.span {t} ∧
      pointIdeal x ^ (l+1) ≤ P ⊔ generated w * pointIdeal x ^ l ⊔ pointIdeal x ^ (l+2) := by
  have hvm : ∀ i, v i ∈ pointIdeal x := fun i => linear_mem (hv i)
  obtain ⟨j,p,a,i,hj,hp,hi,ha,hm⟩ := initial_relation dim hdk hPM hvm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let t := C (a i)⁻¹ * v i
  let w := fun l => v (i.succAbove l) - C (a (i.succAbove l))*t
  have ht : t ∈ linear x := by
    unfold t
    rw [C_mul']
    exact Submodule.smul_mem _ _ (hv i)
  have hw (l : Fin k) : w l ∈ linear x := by
    unfold w
    rw [C_mul']
    exact Submodule.sub_mem _ (hv _) (Submodule.smul_mem _ _ ht)
  have hline (s : Fin (k+1)) : v s - C (a s)*t ∈ generated w := by
    by_cases hs : s = i
    · subst s
      unfold t
      rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hi,map_one,one_mul,sub_self]
      exact Ideal.zero_mem _
    · obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hs
      exact Ideal.subset_span ⟨r,rfl⟩
  have hsurj : Attains w := by
    intro b
    obtain ⟨y,hy⟩ := honto (i.insertNth 0 b)
    exact ⟨y,fun l => by simp only [w,t,map_sub,map_mul,hy,Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove,mul_zero,sub_zero]⟩
  refine ⟨w,t,j+m,hw,hsurj,ht,?_,?_⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨r,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,hline r,_,Ideal.mul_mem_left _ (C (a r))
      (Ideal.subset_span (Set.mem_singleton _)),sub_add_cancel _ _⟩
  · have hvM : generated v ≤ pointIdeal x := Ideal.span_le.mpr (Set.range_subset_iff.mpr hvm)
    exact descend_forms hvM hc (scaled_power hp hvm (linear_mem ht) hline ha hm)

lemma collect (dim : HasDimension P d) (hdk : d ≤ k)
    (hPM : P ≤ pointIdeal x) (v : Fin k → Poly n) (hv : ∀ i, v i ∈ linear x)
    (honto : Attains v) (m : ℕ) (hc : pointIdeal x ^ (m+1) ≤
      P ⊔ generated v * pointIdeal x ^ m ⊔ pointIdeal x ^ (m+2)) :
    ∃ (w : Fin d → Poly n) (u : Fin (k-d) → Poly n) (l : ℕ),
      (∀ i, w i ∈ linear x) ∧ Attains w ∧ (∀ i, u i ∈ linear x) ∧
      generated v ≤ generated w ⊔ generated u ∧
      pointIdeal x ^ (l+1) ≤ P ⊔ generated w * pointIdeal x ^ l ⊔ pointIdeal x ^ (l+2) := by
  induction k, hdk using Nat.le_induction generalizing m with
  | base => exact ⟨v,0,m,hv,honto,fun _ => Submodule.zero_mem _,le_sup_left,hc⟩
  | succ k hdk ih =>
    obtain ⟨v',t,m',hv',hv's,ht,hv₁,hc'⟩ :=
      reduce_one dim (Nat.lt_succ_of_le hdk) hPM v hv honto m hc
    obtain ⟨w,u,l,hw,hws,hu,hv₂,hl⟩ := ih v' hv' hv's m' hc'
    rw [show k+1-d = k-d+1 by omega]
    let z := Fin.cons (α := fun _ => Poly n) t u
    have hu' : generated u ⊔ Ideal.span {t} ≤ generated z := by
      refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.subset_span ⟨0,rfl⟩)))
      rintro _ ⟨i,rfl⟩
      exact Ideal.subset_span ⟨i.succ,Fin.cons_succ _ _ _⟩
    refine ⟨w,z,l,hw,hws,?_,?_,hl⟩
    · exact fun i => Fin.cases ht (fun j => by simpa [z] using hu j) i
    · refine hv₁.trans ((sup_le_sup_right hv₂ _).trans ?_)
      rw [sup_assoc]
      exact sup_le_sup_left hu' _

end Cone

theorem Coordinates.cone_forms {n d E : ℕ} {P : Ideal (Poly n)} {x : Point n}
    (hc : Coordinates x P E) (dim : HasDimension P d) (hPM : P ≤ pointIdeal x)
    (hd : d ≤ E) :
    ∃ (w : Fin d → Poly n) (u : Fin (E-d) → Poly n) (N : ℕ), 0 < N ∧
      (∀ i, w i ∈ Submodule.span ℂ (Set.range (offset x))) ∧
      Cone.Attains w ∧ generated w ≤ pointIdeal x ∧ generated u ≤ pointIdeal x ∧
      pointIdeal x ≤ P ⊔ generated w ⊔ generated u ⊔ pointIdeal x ^ 2 ∧
      pointIdeal x ^ N ≤ P ⊔ generated w * pointIdeal x ^ (N-1) ⊔ pointIdeal x ^ (N+1) := by
  obtain ⟨i,hi,hs⟩ := hc
  have hon : Cone.Attains (offset x ∘ i) := by
    intro b
    let z := Function.extend i b 0
    refine ⟨x+z,fun j => ?_⟩
    simp only [Function.comp_apply,offset,map_sub,eval_X,eval_C,Pi.add_apply,z,hi.extend_apply,
      add_sub_cancel_left]
  have hv (r : Fin E) : (offset x ∘ i) r ∈ Cone.linear x := Submodule.subset_span ⟨i r,rfl⟩
  obtain ⟨w,u,l,hw,hws,hu,hv',hl⟩ := Cone.collect dim hd hPM _ hv hon 0 (by simpa using hs)
  refine ⟨w,u,l+1,Nat.succ_pos _,hw,hws,?_,?_,?_,hl⟩
  · exact Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j => Cone.linear_mem (hw j))
  · exact Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j => Cone.linear_mem (hu j))
  · rw [sup_assoc P]
    exact hs.trans (sup_le_sup_right (sup_le_sup_left hv' P) _)

theorem Coordinates.cone_generators {n d E : ℕ} {P : Ideal (Poly n)} {x : Point n}
    (hc : Coordinates x P E) (dim : HasDimension P d) (hPM : P ≤ pointIdeal x)
    (hd : d ≤ E) :
    ∃ (w : Fin d → Poly n) (u : Fin (E-d) → Poly n) (N : ℕ), 0 < N ∧
      (∀ i, w i ∈ Submodule.span ℂ (Set.range (offset x))) ∧
      generated w ≤ pointIdeal x ∧ generated u ≤ pointIdeal x ∧
      pointIdeal x ≤ P ⊔ generated w ⊔ generated u ⊔ pointIdeal x ^ 2 ∧
      pointIdeal x ^ N ≤ P ⊔ generated w * pointIdeal x ^ (N-1) ⊔ pointIdeal x ^ (N+1) := by
  obtain ⟨w,u,N,hN,hw,_,h⟩ := hc.cone_forms dim hPM hd
  exact ⟨w,u,N,hN,hw,h⟩

end Flatness.Local
