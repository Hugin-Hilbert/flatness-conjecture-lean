import Flatness.Cut
import Mathlib.Algebra.Polynomial.Div

/-! Algebraic independence in a quotient via polynomial substitution.
A strict inclusion of primes drops the maximum size of such a family. -/
noncomputable section
namespace Flatness.Local
variable {n d : ℕ} {P Q : Ideal (Poly n)}

/-- A d-tuple of polynomial representatives is algebraically independent
modulo P precisely when substitution has zero kernel modulo P. -/
def IndependentMod (P : Ideal (Poly n)) (d : ℕ) : Prop :=
  ∃ φ : Poly d →+* Poly n, (∀ a : ℂ, φ (MvPolynomial.C a) = MvPolynomial.C a) ∧
    ∀ f, φ f ∈ P → f = 0

def HasDimension (P : Ideal (Poly n)) (d : ℕ) : Prop :=
  IndependentMod P d ∧ ∀ k, IndependentMod P k → k ≤ d

lemma IndependentMod.restrict (h : IndependentMod Q d) (hp : P ≤ Q) : IndependentMod P d := by
  obtain ⟨φ,hφ,hker⟩ := h
  exact ⟨φ,hφ,fun f hf => hker f (hp hf)⟩

lemma IndependentMod.adjoin (h : IndependentMod Q d) (hp : P.IsPrime) (hlt : P < Q) :
    IndependentMod P (d+1) := by
  obtain ⟨φ,hφ,hker⟩ := h
  obtain ⟨u,hu,hnu⟩ := Set.exists_of_ssubset (show (P : Set (Poly n)) ⊂ Q from hlt)
  let T := Polynomial.eval₂RingHom φ u
  have hX : T Polynomial.X = u := Polynomial.eval₂_X _ _
  have hC (b : Poly d) : T (Polynomial.C b) = φ b := Polynomial.eval₂_C _ _
  have hi (g : Polynomial (Poly d)) (hg : T g ∈ P) : g = 0 := by
    by_contra hne
    obtain ⟨p,he,hp'⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hne 0
    simp only [map_zero,sub_zero] at he hp'
    rw [he,map_mul,map_pow,hX] at hg
    have hm : T p ∈ P :=
      (hp.mem_or_mem hg).resolve_left (fun hpow => hnu (hp.mem_of_pow_mem _ hpow))
    have hz : u * T p.divX + φ (p.coeff 0) = T p := by
      simpa only [map_add,map_mul,hX,hC] using congrArg T (Polynomial.X_mul_divX_add p)
    have hc : φ (p.coeff 0) ∈ Q := by
      rw [eq_sub_iff_add_eq'.mpr hz]
      exact Q.sub_mem (hlt.le hm) (Q.mul_mem_right _ hu)
    exact hp' (Polynomial.X_dvd_iff.mpr (hker _ hc))
  let e := MvPolynomial.finSuccEquiv ℂ d
  refine ⟨T.comp e.toRingHom,?_,?_⟩
  · intro a
    change T (e (MvPolynomial.C a)) = _
    have he : e (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
      simp [e,MvPolynomial.finSuccEquiv_apply]
    rw [he,hC,hφ]
  · intro f hf
    apply e.injective
    rw [map_zero]
    exact hi (e f) hf

lemma HasDimension.anti {e : ℕ} (h : HasDimension P d) (h' : HasDimension Q e)
    (hp : P ≤ Q) : e ≤ d := h.2 _ (h'.1.restrict hp)

lemma HasDimension.drop {e : ℕ} (h : HasDimension P d) (h' : HasDimension Q e)
    (hp : P.IsPrime) (hlt : P < Q) : e < d := h.2 _ (h'.1.adjoin hp hlt)

end Flatness.Local
