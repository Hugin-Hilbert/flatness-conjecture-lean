import Flatness.LRRBasis
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Monotone

/-! Covering radius and hollowness in arbitrary lattice bases.
The formula with translates of the body and the formula with translates
of the lattice differ by a sign on the lattice point. -/
noncomputable section
open Set
open scoped Pointwise
namespace Flatness.LRR
variable {n : ℕ}

private lemma grid_neg (z : Z n) : grid (-z) = -grid z := by
  ext i
  simp [grid]

theorem covers_iff (B : BasisMap n) (K : Set (Space n)) (r : ℝ) :
    Covers (B ⁻¹' K) r ↔ 0 ≤ r ∧ lattice B + r • K = univ := by
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr,eq_univ_of_forall fun y => ?_⟩
    obtain ⟨x,hx,z,hz⟩ := h (-B.symm y)
    refine mem_add.mpr
      ⟨_,⟨-z,rfl⟩,_,mem_smul_set.mpr ⟨B x,hx,rfl⟩,?_⟩
    change B (grid (-z)) + r • B x = y
    rw [grid_neg,← hz,map_neg,map_add,map_neg,map_smul,B.apply_symm_apply]
    abel
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun b => ?_⟩
    have hm : -B b ∈ lattice B + r • K := h.symm ▸ mem_univ _
    obtain ⟨_,⟨z,rfl⟩,_,ha,he⟩ := mem_add.mp hm
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp ha
    refine ⟨B.symm x,by simpa using hx,-z,B.injective ?_⟩
    rw [map_add,map_smul,B.apply_symm_apply,grid_neg,map_neg]
    change B (grid z) + r • x = -B b at he
    rw [show B b = -(B (grid z) + r • x) by rw [he,neg_neg]]
    abel

theorem mu_eq (B : BasisMap n) (K : Set (Space n)) :
    mu B K = radius (B ⁻¹' K) := by
  unfold mu radius
  exact congrArg sInf (Set.ext fun r => (covers_iff B K r).symm)

lemma interior_preimage (B : BasisMap n) (K : Set (Space n)) :
    interior (B ⁻¹' K) = B ⁻¹' interior K :=
  (B.toHomeomorph.preimage_interior K).symm

theorem body_iff (B : BasisMap n) (K : Set (Space n)) :
    ConvexBody K ↔ Body (B ⁻¹' K) := by
  unfold ConvexBody Body
  rw [interior_preimage]
  constructor
  · rintro ⟨hk,hv,x,hx⟩
    exact ⟨B.toHomeomorph.isCompact_preimage.mpr hk, hv.linear_preimage B.toLinearMap,
      B.symm x, by simpa using hx⟩
  · rintro ⟨hk,hv,x,hx⟩
    refine ⟨B.toHomeomorph.isCompact_preimage.mp hk,?_,B x,hx⟩
    have hi := hv.linear_image B.toLinearMap
    change Convex ℝ (B '' (B ⁻¹' K)) at hi
    rwa [image_preimage_eq _ B.surjective] at hi

theorem free_iff (B : BasisMap n) (K : Set (Space n)) :
    LatticeFree B K ↔ Hollow (B ⁻¹' K) := by
  rw [LatticeFree,disjoint_left,Hollow,interior_preimage]
  constructor
  · exact fun h z hz => h hz ⟨z,rfl⟩
  · rintro h _ hx ⟨z,rfl⟩
    exact h z hx

/-- For a fixed translate b, project a closed subset of ℝ × K onto the
radius axis. The K-coordinate is compact. -/
theorem closed_radii {K : Set (V n)} (hk : IsCompact K) :
    IsClosed {r : ℝ | Covers K r} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let S (b : V n) : Set (ℝ × K) :=
    (fun p : ℝ × K => b + p.1 • (p.2 : V n)) ⁻¹' range grid
  have hclosed (b : V n) : IsClosed (Prod.fst '' S b) := by
    apply isClosedMap_fst_of_compactSpace
    exact (grid_closed n).preimage (continuous_const.add
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  have he : {r : ℝ | Covers K r} = Ici 0 ∩ ⋂ b : V n, Prod.fst '' S b := by
    ext r
    constructor
    · rintro ⟨hr,h⟩
      refine ⟨hr,mem_iInter.mpr fun b => ?_⟩
      obtain ⟨x,hx,z,hz⟩ := h b
      exact ⟨(r,⟨x,hx⟩),⟨z,hz.symm⟩,rfl⟩
    · rintro ⟨hr,h⟩
      refine ⟨hr,fun b => ?_⟩
      obtain ⟨⟨t,⟨x,hx⟩⟩,⟨z,hz⟩,rfl⟩ := mem_iInter.mp h b
      exact ⟨x,hx,z,hz.symm⟩
  rw [he]
  exact isClosed_Ici.inter (isClosed_iInter hclosed)

theorem radius_attained {K : Set (V n)} (hK : Body K) : Covers K (radius K) :=
  (closed_radii hK.1).csInf_mem (exists_cover hK.2.2) ⟨0,fun _ hr => hr.1⟩

theorem mu_attained (B : BasisMap n) {K : Set (Space n)} (hK : ConvexBody K) :
    lattice B + mu B K • K = univ := by
  rw [mu_eq]
  exact ((covers_iff B K _).mp (radius_attained ((body_iff B K).mp hK))).2

end Flatness.LRR
