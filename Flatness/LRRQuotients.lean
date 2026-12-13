import Flatness.LRRProjection
import Flatness.LRRCover

/-! Every integral quotient arises from an orthogonal projection. Its
kernel in physical space fixes the orthogonal subspace, while the choice
of quotient coordinates fixes a basis of the image lattice. -/
noncomputable section
open Set MeasureTheory Module
open scoped InnerProductSpace
namespace Flatness.LRR
variable {n d : ℕ} {B : BasisMap n}

lemma onto_real (q : QuotientMap n d) : Function.Surjective q.q := by
  intro x
  obtain ⟨y,⟨u,_,hu⟩,z,hz⟩ :=
    (show Covers (univ : Set (V n)) 1 from
      ⟨zero_le_one,fun b => ⟨-b,mem_univ _,0,by ext; simp [grid]⟩⟩).project q |>.2 x
  obtain ⟨v,hv⟩ := q.onto z
  exact ⟨grid v-u,by rw [map_sub,hv,hu,← hz,one_smul,add_sub_cancel_right]⟩

theorem orthogonal_realization (B : BasisMap n) (q : QuotientMap n d) :
    ∃ P : Projection B d, P.quotient.q = q.q := by
  let f := q.q.comp B.symm.toLinearMap
  let W := (LinearMap.ker f)ᗮ
  let r := f.comp W.subtype
  have he (x : Space n) : r (W.orthogonalProjectionOnto x) = f x := by
    have hm : x - W.starProjection x ∈ LinearMap.ker f := by
      simpa only [W,Submodule.orthogonal_orthogonal] using
        W.sub_starProjection_mem_orthogonal x
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at hm
    exact hm.symm
  have inj : Function.Injective r := by
    intro u v huv
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hker : (u : Space n) - (v : Space n) ∈ LinearMap.ker f :=
      LinearMap.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr huv)
    exact Submodule.disjoint_def.mp (LinearMap.ker f).orthogonal_disjoint
      _ hker (W.sub_mem u.property v.property)
  have surj : Function.Surjective r := by
    intro y
    obtain ⟨x,hx⟩ := onto_real q y
    exact ⟨_, (he (B x)).trans (by simp [f,hx])⟩
  let a := LinearEquiv.ofBijective r ⟨inj,surj⟩
  let b := (Pi.basisFun ℝ (Fin d)).map a.symm
  have hcoord (u : W) : b.equivFun u = r u := by
    change b.equivFun u = a u
    ext i
    simp [b]
  have hq (x : V n) : b.equivFun (W.orthogonalProjectionOnto (B x)) = q.q x := by
    rw [hcoord,he]
    simp [f]
  have hi : W.orthogonalProjectionOnto '' lattice B =
      (Submodule.span ℤ (range b) : Set W) := by
    ext u
    rw [SetLike.mem_coe,Projection.coordinates]
    constructor
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      rw [hq]
      exact q.integral z
    · rintro ⟨z,hz⟩
      obtain ⟨v,hv⟩ := q.onto z
      exact ⟨_,⟨v,rfl⟩,b.equivFun.injective ((hq _).trans (hv.trans hz.symm))⟩
  exact ⟨⟨W,b,hi⟩,LinearMap.ext hq⟩

def R_d (B : BasisMap n) (K : Set (Space n)) (d : ℕ) :=
  sSup (range fun P : Projection B d => P.R K)

def R_star (B : BasisMap n) (K : Set (Space n)) :=
  sSup (R_d B K '' Icc 1 n)

theorem profile_eq (B : BasisMap n) {K : Set (Space n)} (hK : ConvexBody K) :
    R_d B K = profile (B ⁻¹' K) := by
  funext d
  unfold R_d profile
  congr 1
  ext t
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨P.quotient,(P.normalize hK.1).symm⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨P,hP⟩ := orthogonal_realization B q
    exact ⟨P,(P.normalize hK.1).trans (by simp only [projectedVolume,hP])⟩

theorem largest_eq (B : BasisMap n) {K : Set (Space n)} (hK : ConvexBody K) :
    R_star B K = largest (B ⁻¹' K) := by rw [R_star,profile_eq B hK]; rfl

end Flatness.LRR
