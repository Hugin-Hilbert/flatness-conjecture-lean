import Flatness.MakeBinsFamily
import Flatness.BinAtoms

/-! Expand the two input logarithmic expressions on the same finite list
of atoms. Only the individual levels of the atoms enter semialgebraic tests. -/
noncomputable section
namespace Flatness.Local
variable {n : ℕ} {ψ : Weight n}

private theorem append_all {α : Type*} {P : α → Prop} {k l : ℕ}
    {f : Fin k → α} {g : Fin l → α} (hf : ∀ i, P (f i)) (hg : ∀ i, P (g i)) :
    ∀ i, P (Fin.append f g i) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact hf j
  · rw [Fin.append_right]; exact hg j

private def AtomSum (ψ : Weight n) : Prop :=
  ∃ (k : ℕ) (u : Fin k → Weight n) (a : V k),
    (∀ i, LogForm (u i)) ∧ (∀ i, SAAtom (u i)) ∧
    (∀ i, 0 ≤ a i) ∧ ∀ z, ψ z = ∑ i, a i * u i z

private lemma atom_one (h : LogForm ψ) (hs : SAAtom ψ) : AtomSum ψ :=
  ⟨1,fun _ => ψ,fun _ => 1,fun _ => h,fun _ => hs,fun _ => zero_le_one,
   fun z => by simp⟩

private lemma atom_sum (h : LogForm ψ) : AtomSum ψ := by
  induction h with
  | zero =>
    exact ⟨0,0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ => le_rfl,by simp⟩
  | log f => exact atom_one (.log f) (L_saAtom f)
  | radius x => exact atom_one (.radius x) (radial_saAtom x)
  | linear e x => exact atom_one (.linear e x) (linear_saAtom e x)
  | tuple S hS => exact atom_one (.tuple S hS) (block_saAtom S hS)
  | add _ _ ih jh =>
    obtain ⟨k,u,a,hu,hs,ha,he⟩ := ih
    obtain ⟨l,v,b,hv,ht,hb,hf⟩ := jh
    refine ⟨k+l,Fin.append u v,Fin.append a b,append_all hu hv,append_all hs ht,
      append_all (P := fun t => 0 ≤ t) ha hb,fun z => ?_⟩
    dsimp only
    rw [he,hf,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  | @scale _ _ s hs ih =>
    obtain ⟨k,u,a,hu,ht,ha,he⟩ := ih
    refine ⟨k,u,fun i => s*a i,hu,ht,fun i => mul_nonneg hs (ha i),fun z => ?_⟩
    dsimp only
    rw [he,Finset.mul_sum]
    simp only [mul_assoc]

theorem make_bins (x : Point n) {ψ v : Weight n} (hψ : LogForm ψ) (hv : LogForm v) :
    ∃ k, Nonempty (BinData x ψ v k) := by
  obtain ⟨k,u,a,hu,hs,_,he⟩ := atom_sum hψ
  obtain ⟨l,w,b,hw,ht,hb,hf⟩ := atom_sum hv
  refine ⟨k+l,bins_of_atoms x (Fin.append u w) (Fin.append a (0 : V l))
    (Fin.append (0 : V k) b) (append_all (P := fun t => 0 ≤ t) (fun _ => le_rfl) hb)
    (append_all hu hw) (append_all hs ht) ?_ ?_ (chart_ball x (k+l))⟩
  · intro z
    rw [he,Fin.sum_univ_add]
    simp [Fin.append_left,Fin.append_right]
  · intro z
    rw [hf,Fin.sum_univ_add]
    simp [Fin.append_left,Fin.append_right]

end Flatness.Local
