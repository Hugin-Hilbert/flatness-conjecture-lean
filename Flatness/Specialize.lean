import Flatness.LogLimit

/-! Section 5. Generic specialization of any prime ideal avoiding the
coordinates. This is the application of elementary field theory and the
fundamental theorem of algebra to the Laurent evaluation problem. -/
noncomputable section
open MvPolynomial Filter
namespace Flatness.Local
variable {n d k : ℕ} {P : Ideal (Poly n)}
namespace Seq
variable {F : Type} [Field F] [Algebra ℂ F]

lemma relations {x : Fin n → F} (σ : F →+* R)
    (hσ : ∀ c : ℂ, σ (algebraMap ℂ F c) = scalar c) (z : Fin n → B)
    (hz : ∀ i, quotient (z i) = σ (x i))
    (f : Poly n) (hf : aeval x f = 0) :
    ∀ᶠ t in atTop, eval (values z t) f = 0 := by
  let u : Poly n →+* B := eval₂Hom constant z
  have hq (p : Poly n) : quotient (u p) = σ (aeval x p) := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [aeval_C,hσ]; exact congrArg quotient (eval₂Hom_C _ _ _)
    | add f g ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
    | mul_X f j ha =>
      rw [map_mul,map_mul,ha,map_mul,map_mul,aeval_X]
      have he : u (X j) = z j := by simp [u]
      rw [he,hz]
  have hv (t : ℕ) (p : Poly n) : atTime t (u p) = eval (values z t) p := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [eval_C]; change atTime t (eval₂Hom constant z (C c)) = _; rw [eval₂Hom_C]; rfl
    | add f g ha hb => rw [map_add,map_add,ha,hb,map_add]
    | mul_X f j ha =>
      rw [map_mul,map_mul,ha,map_mul,eval_X]
      have he : u (X j) = z j := by simp [u]
      rw [he]
      rfl
  have h0 : quotient (u f) = quotient 0 := by rw [hq,hf,map_zero,map_zero]
  filter_upwards [(agree _ _).mp h0] with t ht
  rw [← hv]
  exact ht

theorem over_field {x : Fin n → F} (h : Generated x)
    (hx : ∀ f : Poly n, aeval x f = 0 ↔ f ∈ P) (dim : HasDimension P d)
    (hX : ∀ j, X j ∉ P) : ∃ p : LogPath P, p.independentCoords d := by
  obtain ⟨k,i,hi⟩ := h.basis
  have hdk := basis_size dim hx hi
  letI := h.finite hi
  obtain ⟨a,ha⟩ := independent_rates k
  obtain ⟨σ,hσ⟩ := realize _ hi.1 a ha
  have hconst (c : ℂ) : σ (algebraMap ℂ F c) = scalar c := by
    have h' := hσ (C c)
    rw [aeval_C,polySeq,eval₂Hom_C] at h'
    exact h'
  have he (j : Fin n) : ∃ z, quotient z = σ (x j) :=
    toG.rangeRestrict_surjective _
  choose z hz using he
  have hu (j : Fin n) : IsUnit (quotient (z j)) := by
    rw [hz]
    apply IsUnit.map
    apply isUnit_iff_ne_zero.mpr
    intro h0
    exact hX j ((hx (X j)).mp (by rwa [aeval_X]))
  refine extract z hu (fun f hf => relations σ hconst z hz f ((hx f).mpr hf))
    (i ∘ Fin.castLE hdk) (a ∘ Fin.castLE hdk) (ha.comp _ (Fin.castLE_injective hdk)) ?_
  intro j
  rw [hz]
  have h' := hσ (X (Fin.castLE hdk j))
  rw [aeval_X] at h'
  simpa only [polySeq,coe_eval₂Hom,eval₂_X,Function.comp_apply] using h'

end Seq

/-- The path required in the one-projection lemma exists for every prime
avoiding the coordinate functions. No hypothesis on a family of evaluations. -/
theorem specialize (hp : P.IsPrime) (dim : HasDimension P d) (hX : ∀ i, X i ∉ P) :
    ∃ p : LogPath P, p.independentCoords d := by
  let A := Poly n ⧸ P
  let F := FractionRing A
  let q := Ideal.Quotient.mkₐ ℂ P
  let φ : Poly n →ₐ[ℂ] F := (IsScalarTower.toAlgHom ℂ A F).comp q
  let x := φ ∘ X
  have hφ (p : Poly n) : aeval x p = algebraMap A F (q p) :=
    congrArg (fun g : Poly n →ₐ[ℂ] F => g p) (aeval_unique φ).symm
  have hgen : Seq.Generated x := by
    intro z
    obtain ⟨a,b,_,hz⟩ := IsFractionRing.div_surjective A z
    obtain ⟨u,hu⟩ := Ideal.Quotient.mkₐ_surjective ℂ P a
    obtain ⟨v,hv⟩ := Ideal.Quotient.mkₐ_surjective ℂ P b
    refine ⟨u,v,?_⟩
    rw [hφ,hφ,show q u = a from hu,show q v = b from hv,hz]
  apply Seq.over_field hgen _ dim hX
  intro f
  rw [hφ, map_eq_zero_iff _ (IsFractionRing.injective A F)]
  exact Ideal.Quotient.eq_zero_iff_mem

end Flatness.Local
