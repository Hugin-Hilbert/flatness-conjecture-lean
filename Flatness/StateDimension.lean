import Flatness.Dimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Dimensions of polynomial stages. Bound independence in a quotient by
independence in the original n-variable polynomial ring. -/
open MvPolynomial
noncomputable section
namespace Flatness.Local
variable {n k : ℕ} {P : Ideal (Poly n)}

lemma IndependentMod.bound (h : IndependentMod P k) : k ≤ n := by
  obtain ⟨f,hf,hker⟩ := h
  let F : Poly k →ₐ[ℂ] Poly n := ⟨f,hf⟩
  have hinj : Function.Injective F := by
    intro p q hpq
    apply sub_eq_zero.mp
    apply hker
    change f p = f q at hpq
    rw [map_sub,hpq,sub_self]
    exact P.zero_mem
  have ht := trdeg_le_of_injective F hinj
  simpa [Poly,MvPolynomial.trdeg_of_isDomain] using ht

lemma independent_nil (h : P ≠ ⊤) : IndependentMod P 0 := by
  let e := isEmptyRingEquiv ℂ (Fin 0)
  refine ⟨C.comp e.toRingHom,?_,?_⟩
  · intro c
    change C (e (C c)) = _
    change C (constantCoeff (C c : Poly 0)) = _
    simp
  · intro p hp
    change C (e p) ∈ P at hp
    apply e.injective
    rw [map_zero]
    by_contra hne
    have h1 := P.mul_mem_left (C (e p)⁻¹) hp
    rw [← map_mul,inv_mul_cancel₀ hne,map_one] at h1
    rw [Ideal.ne_top_iff_one] at h
    exact h h1

lemma ambient_dimension (n : ℕ) : HasDimension (⊥ : Ideal (Poly n)) n := by
  refine ⟨⟨RingHom.id _,fun _ => rfl,fun f hf => ?_⟩,fun _ h => h.bound⟩
  exact (show f ∈ (⊥ : Ideal (Poly n)) from hf)

def dimension (P : Ideal (Poly n)) : ℕ := by
  classical
  exact Nat.findGreatest (IndependentMod P) n

theorem hasDimension (h : P ≠ ⊤) : HasDimension P (dimension P) := by
  classical
  exact ⟨Nat.findGreatest_spec (Nat.zero_le n) (independent_nil h),
    fun k hk => Nat.le_findGreatest hk.bound hk⟩

abbrev Stage.d (A : Stage n) := dimension A.ideal

theorem Stage.dimension_spec (A : Stage n) : HasDimension A.ideal A.d :=
  hasDimension A.isPrime.ne_top

theorem Stage.dim_le (A : Stage n) : A.d ≤ n := A.dimension_spec.1.bound

theorem Stage.bottom_iff (A : Stage n) : A.ideal = ⊥ ↔ A.d = n := by
  constructor
  · intro h
    exact le_antisymm A.dim_le (A.dimension_spec.2 _ (h.symm ▸ (ambient_dimension n).1))
  · intro h
    by_contra hne
    have ht := (ambient_dimension n).drop A.dimension_spec Ideal.isPrime_bot
      (bot_lt_iff_ne_bot.mpr hne)
    exact ht.ne h

theorem Stage.terminal_ideal (A : Stage n) (h : A.d = 0) :
    A.ideal = RingHom.ker (eval A.x) := by
  have hle : A.ideal ≤ RingHom.ker (eval A.x) :=
    fun _ hf => zeroThreshold_vanishes A.split A.admissible hf
  by_contra hne
  have hk : RingHom.ker (eval A.x) ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one,RingHom.mem_ker,map_one]
    exact one_ne_zero
  have hs := (independent_nil hk).adjoin A.isPrime (lt_of_le_of_ne hle hne)
  have hd := A.dimension_spec.2 _ hs
  omega

end Flatness.Local
