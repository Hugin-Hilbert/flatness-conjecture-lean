import Flatness.Monomials
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free

/-! From independent coordinate growth to an integral quotient. It is enough
that distinct quotient labels give distinct weights. We do not need the
reverse implication or the exact rank of the group of weights. -/
noncomputable section
namespace Flatness.Local
variable {n d : ℕ} {P : Ideal (Poly n)}

def LogPath.independentCoords (p : LogPath P) (d : ℕ) : Prop :=
  ∃ i : Fin d → Fin n, LinearIndependent ℤ (fun j => p.ω (i j))

def weights (ω : V n) : Z n →ₗ[ℤ] ℝ where
  toFun z := dot z ω
  map_add' a b := by simp [dot,add_mul,Finset.sum_add_distrib]
  map_smul' a z := by simp [dot,Finset.mul_sum,mul_assoc]

lemma LogPath.rank_lower (p : LogPath P) (h : p.independentCoords d) :
    d ≤ Module.finrank ℤ (LinearMap.range (weights p.ω)) := by
  obtain ⟨i,hi⟩ := h
  let g := weights p.ω
  let a : Fin d → LinearMap.range g := fun j => g.rangeRestrict (Pi.single (i j) 1)
  have he (j : Fin d) : (a j : ℝ) = p.ω (i j) := by
    change dot (Pi.single (i j) 1) p.ω = _
    simp [dot,Pi.single_apply]
  have ha : LinearIndependent ℤ a := by
    rw [Fintype.linearIndependent_iff] at hi ⊢
    intro c hc
    apply hi c
    have hm := congrArg (LinearMap.range g).subtype hc
    simp only [map_sum,map_smul,map_zero,Submodule.subtype_apply,he] at hm
    exact hm
  simpa only [Fintype.card_fin] using ha.fintype_card_le_finrank

def extendInteger (f : Z n →ₗ[ℤ] Z d) : V n →ₗ[ℝ] V d :=
  Matrix.toLin' ((LinearMap.toMatrix' f).map (Int.cast : ℤ → ℝ))

lemma extendInteger_grid (f : Z n →ₗ[ℤ] Z d) (z : Z n) :
    extendInteger f (grid z) = grid (f z) := by
  have hh : grid (f z) = grid ((LinearMap.toMatrix' f).mulVec z) := by
    rw [LinearMap.toMatrix'_mulVec]
  rw [hh, extendInteger,Matrix.toLin'_apply]
  ext j
  simp [grid,Matrix.mulVec,dotProduct]

theorem LogPath.projection (p : LogPath P) (h : p.independentCoords d) :
    Nonempty (Projection P d) := by
  let g := weights p.ω
  let r := Module.finrank ℤ (LinearMap.range g)
  have hd : d ≤ r := p.rank_lower h
  let e : LinearMap.range g ≃ₗ[ℤ] Z r := (Module.finBasis ℤ _).equivFun
  let cut : Z r →ₗ[ℤ] Z d :=
    { toFun := fun z i => z (Fin.castLE hd i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : Z n →ₗ[ℤ] Z d := cut.comp (e.toLinearMap.comp g.rangeRestrict)
  have onto : Function.Surjective f := by
    intro z
    let v : Z r := Function.extend (Fin.castLE hd) z 0
    have he : cut v = z :=
      funext fun i => (Fin.castLE_injective hd).extend_apply z (0 : Z r) i
    obtain ⟨a,ha⟩ := (e.symm v).property
    have hh : g.rangeRestrict a = e.symm v := Subtype.ext ha
    exact ⟨a,by change cut (e (g.rangeRestrict a)) = z; rw [hh,e.apply_symm_apply,he]⟩
  let q : QuotientMap n d :=
    { q := extendInteger f
      integral := fun z => ⟨f z, extendInteger_grid f z⟩
      onto := fun k => by
        obtain ⟨z,rfl⟩ := onto k
        exact ⟨z,extendInteger_grid f z⟩ }
  refine ⟨⟨p,q,?_⟩⟩
  intro z z' hz
  have he : g.rangeRestrict z = g.rangeRestrict z' := Subtype.ext hz
  change extendInteger f _ = extendInteger f _
  rw [extendInteger_grid,extendInteger_grid]
  exact congrArg (fun v => grid (cut (e v))) he

end Flatness.Local
