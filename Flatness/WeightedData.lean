import CConvexGromov.Foundations.API.Dbar

/-! The right-hand side for a scalar cutoff. Its distributional derivative
vanishes by integration by parts on the test function and equality of
mixed partials. This does not require compact support of the cutoff. -/
noncomputable section
set_option autoImplicit false
open CConvexGromov MeasureTheory Set
open scoped ContDiff
namespace Flatness.Weighted
variable {n : ℕ} {U : Set (Cn n)} {χ ψ : Cn n → ℂ}

lemma restrict_pairing (u : Cn n → ℂ) (ht : IsTestFn U ψ) :
    (∫ y in U, u y * ψ y) = ∫ y, u y * ψ y := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  have h : ψ y = 0 :=
    Classical.byContradiction fun hn => hy (ht.2.2 (subset_tsupport _ hn))
  exact mul_eq_zero_of_right _ h

lemma pairing_derivative (hU : IsOpen U) (hχ : ContDiff ℝ 1 χ) (ht : IsTestFn U ψ)
    (j : Fin n) :
    (∫ y in U, dbarPartial j χ y * ψ y) = -∫ y, χ y * dbarPartial j ψ y := by
  rw [restrict_pairing _ ht]
  exact integral_dbarPartial_mul_eq_neg hU hχ.contDiffOn ht j

def indexOne (j : Fin n) : MultiIdx n 1 := ⟨{j}, Finset.card_singleton j⟩

lemma sum_indexOne {M : Type*} [AddCommMonoid M] (f : MultiIdx n 1 → M) :
    ∑ J, f J = ∑ j : Fin n, f (indexOne j) := by
  symm
  have hb : Function.Bijective (indexOne (n := n)) := by
    constructor
    · intro i j h
      exact Finset.singleton_inj.mp (congrArg Subtype.val h)
    · intro s
      obtain ⟨j,hj⟩ := Finset.card_eq_one.mp s.2
      exact ⟨j,Subtype.ext hj.symm⟩
  exact Fintype.sum_bijective _ hb _ _ (fun _ => rfl)

def dataCoeff (χ : Cn n → ℂ) (J : MultiIdx n 1) (x : Cn n) :=
  ∑ j ∈ J.1, dbarPartial j χ x

lemma dataCoeff_singleton (χ : Cn n → ℂ) (j : Fin n) :
    dataCoeff χ (indexOne j) = dbarPartial j χ := by
  ext x : 1
  simp [indexOne,dataCoeff]

lemma data_closed (hU : IsOpen U) (hχ : ContDiff ℝ 1 χ) (ht : IsTestFn U ψ)
    (J : MultiIdx n 2) :
    (∑ i ∈ J.1.attach, wedgeSign J.1 i.1 *
        ∫ x in U, dataCoeff χ (MultiIdx.erase J i.1 i.2) x * dbarPartial i.1 ψ x) = 0 := by
  obtain ⟨a,b,hab,hJ⟩ : ∃ a b : Fin n, a < b ∧ J.1 = {a,b} := by
    obtain ⟨a,b,hne,he⟩ := Finset.card_eq_two.mp J.2
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨a,b,h,he⟩
    · exact ⟨b,a,h,he.trans (Finset.pair_comm _ _)⟩
  have ha : a ∈ J.1 := by simp [hJ]
  have hb : b ∈ J.1 := by simp [hJ]
  let i : ↥J.1 := ⟨a,ha⟩
  let j : ↥J.1 := ⟨b,hb⟩
  have hne : i ≠ j := fun he => hab.ne (congrArg Subtype.val he)
  have hi : J.1.attach = {i,j} := by
    ext k
    have hk : k.1 ∈ ({a,b} : Finset (Fin n)) :=
      (congrArg (fun s : Finset (Fin n) => k.1 ∈ s) hJ).mp k.2
    rw [Finset.mem_insert,Finset.mem_singleton] at hk
    simpa only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
      true_iff] using (hk.imp (fun h => (Subtype.ext h : k = i))
        (fun h => (Subtype.ext h : k = j)))
  have h₁ : MultiIdx.erase J a ha = indexOne b := by
    apply Subtype.ext
    change J.1.erase a = {b}
    simp [hJ,hab.ne]
  have h₂ : MultiIdx.erase J b hb = indexOne a := by
    apply Subtype.ext
    change J.1.erase b = {a}
    rw [hJ,Finset.pair_comm]
    simp [hab.ne.symm]
  have hs₁ : wedgeSign J.1 a = 1 := by
    simp [wedgeSign,hJ,Finset.filter_insert,Finset.filter_singleton,not_lt.mpr hab.le]
  have hs₂ : wedgeSign J.1 b = -1 := by
    simp [wedgeSign,hJ,Finset.filter_insert,Finset.filter_singleton,hab]
  rw [hi,Finset.sum_pair hne]
  dsimp only [i,j]
  rw [hs₁,hs₂,h₁,h₂,dataCoeff_singleton,dataCoeff_singleton,
    pairing_derivative hU hχ (ht.dbarPartial a),
    pairing_derivative hU hχ (ht.dbarPartial b)]
  have he : dbarPartial a (dbarPartial b ψ) = dbarPartial b (dbarPartial a ψ) :=
    funext fun x => dbarPartial_comm (ht.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))) a b x
  rw [he]
  ring

end Flatness.Weighted
