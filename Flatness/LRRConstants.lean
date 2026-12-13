import Flatness.LRRQuotients
import Flatness.LRRWidth
import Flatness.Constants

/-! Identify the constants in basis coordinates with the two suprema
over arbitrary full-rank lattices and Euclidean convex bodies. -/
noncomputable section
open Set Real Module
namespace Flatness.LRR
variable {n : ℕ}

/-- Every full ℤ-lattice has a basis map of the type quantified below. -/
theorem basis_exists (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ B : BasisMap n, lattice B = (L : Set (Space n)) := by
  have hr : finrank ℤ L = n := by
    rw [ZLattice.rank ℝ]
    simp [Space]
  let b := (Module.finBasis ℤ L).reindex (finCongr hr)
  let v := b.ofZLatticeBasis ℝ
  let B := v.equivFun.symm.toContinuousLinearEquiv
  refine ⟨B,?_⟩
  ext x
  rw [lattice,Set.mem_range,SetLike.mem_coe,← b.ofZLatticeBasis_span ℝ,
    v.mem_span_iff_repr_mem ℤ x]
  constructor
  · rintro ⟨z,rfl⟩ i
    refine ⟨z i,?_⟩
    have he : v.equivFun (B (grid z)) = grid z := v.equivFun.apply_symm_apply _
    exact (show v.repr (B (grid z)) i = (z i : ℝ) from congrFun he i).symm
  · intro h
    choose z hz using h
    refine ⟨z, v.equivFun.injective ?_⟩
    exact (v.equivFun.apply_symm_apply _).trans (funext hz)

def ratios (n : ℕ) : Set ℝ := {t | ∃ (B : BasisMap n) (K : Set (Space n)),
  ConvexBody K ∧ mu B K / R_star B K = t}

def widths (n : ℕ) : Set ℝ := {t | ∃ (B : BasisMap n) (K : Set (Space n)),
  ConvexBody K ∧ LatticeFree B K ∧ width B K = t}

lemma largest_pos (hn : 0 < n) {K : Set (V n)} (hK : Body K) : 0 < largest K := by
  obtain ⟨a,ha⟩ := hK.2.2
  obtain ⟨hk,_,hi⟩ := center hK ha
  rw [← largest_shift a]
  exact (profile_positive hk hi one_pos hn).trans_le (le_largest one_pos hn)

lemma ratio_mem {K : Set (V n)} (hK : Body K) : radius K / largest K ∈ ratios n := by
  let B : BasisMap n := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have he : B ⁻¹' (B '' K) = K := preimage_image_eq K B.injective
  have hc : ConvexBody (B '' K) := (body_iff B _).mpr (he.symm ▸ hK)
  exact ⟨B,B '' K,hc,by rw [mu_eq,largest_eq B hc,he]⟩

theorem subspace_constant (hn : 0 < n) : sSup (ratios n) = C_KL n := by
  have upper : C_KL n ∈ upperBounds (ratios n) := by
    rintro t ⟨B,K,hK,rfl⟩
    rw [mu_eq,largest_eq B hK]
    have hb := (body_iff B K).mp hK
    refine le_csInf ⟨_,uniform_finiteBound hn⟩ fun C hC => ?_
    exact (div_le_iff₀ (largest_pos hn hb)).mpr (hC.2 _ hb)
  have hne := ratio_mem (harmonic_body n)
  refine le_antisymm (csSup_le ⟨_,hne⟩ fun _ h => upper h) ?_
  refine csInf_le (show BddBelow (uniformConstants n) from ⟨0,fun _ h => h.1⟩) ⟨?_,?_⟩
  · refine le_trans ?_ (le_csSup ⟨_,upper⟩ hne)
    exact div_nonneg (Real.sInf_nonneg fun _ h => h.1) (largest_pos hn (harmonic_body n)).le
  · intro K hK
    exact (div_le_iff₀ (largest_pos hn hK)).mp (le_csSup ⟨_,upper⟩ (ratio_mem hK))

lemma width_mem (hn : 0 < n) (B : BasisMap n) {K : Set (Space n)}
    (hK : ConvexBody K) (hf : LatticeFree B K) : width B K ∈ hollowWidths n :=
  ⟨_,(body_iff B K).mp hK, (free_iff B K).mp hf,
    (widthLower_iff B K _).mp ((width_le_iff hn B hK _).mp le_rfl)⟩

theorem flatness_constant (hn : 0 < n) : sSup (widths n) = Flt n := by
  have hu : widths n ⊆ hollowWidths n := by
    rintro t ⟨B,K,hK,hf,rfl⟩
    exact width_mem hn B hK hf
  have hle : ∀ w ∈ hollowWidths n, ∃ W ∈ widths n, w ≤ W := by
    rintro w ⟨K,hK,hf,hw⟩
    let B : BasisMap n := (EuclideanSpace.equiv (Fin n) ℝ).symm
    have he : B ⁻¹' (B '' K) = K := preimage_image_eq K B.injective
    have hc : ConvexBody (B '' K) := (body_iff B _).mpr (he.symm ▸ hK)
    have hh : LatticeFree B (B '' K) := (free_iff B _).mpr (he.symm ▸ hf)
    refine ⟨_,⟨B,_,hc,hh,rfl⟩,(width_le_iff hn B hc w).mpr ?_⟩
    rw [widthLower_iff,he]
    exact hw
  have hb : BddAbove (hollowWidths n) := ⟨_,hollowWidths_bounded hn⟩
  have hmem := dimension_mem_hollowWidths hn
  obtain ⟨W,hW,_⟩ := hle _ hmem
  refine le_antisymm (csSup_le ⟨W,hW⟩ fun _ h => le_csSup hb (hu h))
    (csSup_le ⟨_,hmem⟩ fun t h => ?_)
  obtain ⟨w,hw,hwt⟩ := hle t h
  exact hwt.trans (le_csSup (hb.mono hu) hw)

end Flatness.LRR
