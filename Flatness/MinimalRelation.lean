import Flatness.History
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Eliminating a coordinate by a polynomial of least total degree.
Over the complex numbers, a nonconstant polynomial has a nonzero first
derivative. A derivative of a relation of least degree cannot be a relation. -/
open MvPolynomial
noncomputable section
namespace Flatness.Local
variable {n k d : ℕ} {P : Ideal (Poly n)}

lemma pderiv_smaller {f : Poly k} (i : Fin k) (h : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨m,hm,he⟩ := (pderiv i f).support.exists_mem_eq_sup
    (support_nonempty.mpr h) (fun s => (Finsupp.toMultiset s).card)
  have hf : m + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff,coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  rw [totalDegree_eq,totalDegree_eq,he]
  have hle := Finset.le_sup (s := f.support) (f := fun s => (Finsupp.toMultiset s).card) hf
  apply Nat.lt_of_succ_le
  simpa only [Nat.succ_eq_add_one,Finsupp.toMultiset_add, Finsupp.toMultiset_single,one_smul,
    Multiset.card_add,Multiset.card_singleton] using hle

lemma constant_of_pderiv_zero (f : Poly k) (h : ∀ i, pderiv i f = 0) :
    f = C (constantCoeff f) := by
  ext m
  rw [coeff_C, constantCoeff_eq]
  by_cases hm : 0 = m
  · subst m; simp
  rw [if_neg hm]
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! he
    exact hm (Finsupp.ext fun j => (he j).symm)
  let s := m - Finsupp.single i 1
  have he : s + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi
  have hz := coeff_pderiv (i := i) f s
  rw [h,coeff_zero,he] at hz
  have hn : (s i : ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (s i))
  exact (mul_eq_zero.mp hz.symm).resolve_right hn

lemma relation_exists (dim : HasDimension P d) (hk : d < k) (v : Fin k → Fin n) :
    ∃ f : Poly k, f ≠ 0 ∧ rename v f ∈ P := by
  by_contra! h
  apply hk.not_ge
  apply dim.2
  refine ⟨(rename v).toRingHom,fun c => by change rename v (C c) = _; simp,?_⟩
  intro f hf
  exact Classical.byContradiction fun hn => h f hn hf

theorem minimal_relation (hp : P ≠ ⊤) {v : Fin k → Fin n}
    (hex : ∃ f : Poly k, f ≠ 0 ∧ rename v f ∈ P) :
    ∃ (f : Poly k) (i : Fin k), rename v f ∈ P ∧ rename v (pderiv i f) ∉ P := by
  classical
  have hc : ∃ j, ∃ f : Poly k, f ≠ 0 ∧ rename v f ∈ P ∧ totalDegree f = j := by
    obtain ⟨f,hf,hp'⟩ := hex
    exact ⟨_,f,hf,hp',rfl⟩
  obtain ⟨f,hf,hpf,he⟩ := Nat.find_spec hc
  have hder : ∃ i, pderiv i f ≠ 0 := by
    by_contra! h
    have hu := constant_of_pderiv_zero f h
    have hn : constantCoeff f ≠ 0 := by
      intro hzero
      apply hf
      rw [hu,hzero,map_zero]
    rw [hu,rename_C] at hpf
    have h1 := P.mul_mem_left (C (constantCoeff f)⁻¹) hpf
    rw [← map_mul,inv_mul_cancel₀ hn,map_one] at h1
    exact (Ideal.ne_top_iff_one P).mp hp h1
  obtain ⟨i,hi⟩ := hder
  refine ⟨f,i,hpf,fun h => ?_⟩
  exact (pderiv_smaller i hi).not_ge (he.le.trans (Nat.find_min' hc ⟨_,hi,h,rfl⟩))

end Flatness.Local
