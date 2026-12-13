import Flatness.LRRBasis

/-! LRR's orthogonal projections. The chosen basis of W generates the
projected lattice over the integers. The covolume is measured intrinsically
in W and disappears precisely when using that basis as coordinates. -/
noncomputable section
open Set MeasureTheory Module
open scoped InnerProductSpace
namespace Flatness.LRR
variable {n d : ℕ} {B : BasisMap n}

structure Projection (B : BasisMap n) (d : ℕ) where
  W : Submodule ℝ (Space n)
  b : Basis (Fin d) ℝ W
  image : W.orthogonalProjectionOnto '' lattice B =
    (Submodule.span ℤ (range b) : Set W)

namespace Projection
variable (P : Projection B d)

abbrev gamma := Submodule.span ℤ (range P.b)

lemma dim : finrank ℝ P.W = d := by
  simpa only [Fintype.card_fin] using finrank_eq_card_basis P.b

def R (K : Set (Space n)) : ℝ :=
  root d (ZLattice.covolume P.gamma /
    (volume (P.W.orthogonalProjectionOnto '' K)).toReal)

def q : V n →ₗ[ℝ] V d :=
  P.b.equivFun.toLinearMap.comp
    (P.W.orthogonalProjectionOnto.toLinearMap.comp B.toLinearMap)

lemma coordinates {W : Submodule ℝ (Space n)} (b : Basis (Fin d) ℝ W) (x : W) :
    x ∈ Submodule.span ℤ (range b) ↔ ∃ z : Z d, b.equivFun x = grid z := by
  rw [b.mem_span_iff_repr_mem ℤ x]
  constructor
  · intro h
    choose z hz using h
    refine ⟨z,funext fun i => ?_⟩
    change b.repr x i = (z i : ℝ)
    simpa using (hz i).symm
  · rintro ⟨z,hz⟩ i
    refine ⟨z i,?_⟩
    have he : b.repr x i = (z i : ℝ) := congrFun hz i
    simpa using he.symm

def quotient : QuotientMap n d where
  q := P.q
  integral := by
    intro z
    apply (coordinates P.b _).mp
    rw [← SetLike.mem_coe,P.image.symm]
    exact ⟨_,⟨z,rfl⟩,rfl⟩
  onto := by
    intro z
    have hx : P.b.equivFun.symm (grid z) ∈ (P.gamma : Set P.W) :=
      (coordinates _ _).mpr ⟨z,P.b.equivFun.apply_symm_apply _⟩
    rw [show (P.gamma : Set P.W) = _ from P.image.symm] at hx
    obtain ⟨_,⟨u,rfl⟩,hu⟩ := hx
    refine ⟨u,?_⟩
    change P.b.equivFun (P.W.orthogonalProjectionOnto (B (grid u))) = _
    rw [hu,LinearEquiv.apply_symm_apply]

lemma normalize {K : Set (Space n)} (hk : IsCompact K) :
    P.R K = root d (projectedVolume (B ⁻¹' K) P.quotient)⁻¹ := by
  have hQ : IsCompact (P.W.orthogonalProjectionOnto '' K) :=
    hk.image P.W.orthogonalProjectionOnto.continuous
  have hB : (P.b.restrictScalars ℤ).ofZLatticeBasis ℝ = P.b := by
    ext i
    rw [Basis.ofZLatticeBasis_apply, Basis.restrictScalars_apply]
  have hvol := ZLattice.volume_image_eq_volume_div_covolume'
    P.gamma (P.b.restrictScalars ℤ) hQ.measurableSet.nullMeasurableSet
  rw [hB] at hvol
  have he : P.quotient.q '' (B ⁻¹' K) =
      P.b.equivFun '' (P.W.orthogonalProjectionOnto '' K) := by
    conv_rhs => rw [← image_preimage_eq K B.surjective, image_image, image_image]
    rfl
  rw [R,projectedVolume,he,hvol,ENNReal.toReal_div,
    ENNReal.toReal_ofReal (ZLattice.covolume_pos P.gamma volume).le,inv_div]

end Projection
end Flatness.LRR
