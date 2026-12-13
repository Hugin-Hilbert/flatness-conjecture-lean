import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi

/-! Geometric series on a grid covered by finitely many translates
of a finitely generated additive monoid. -/

noncomputable section
open Finset Real
open scoped ENNReal
namespace Flatness.Local

/-- Bound each finite subsum by enclosing its support in a product of
finite coordinate sets, so the iterated geometric series bounds the sum. -/
private lemma geometric_product {I : Type*} [Fintype I] (r : I → ℝ≥0∞)
    (hr : ∀ i, r i < 1) :
    (∑' c : I → ℕ, ∏ i, r i ^ c i) < ⊤ := by
  classical
  have hb : (∏ i, ∑' m : ℕ, r i ^ m) < ⊤ :=
    ENNReal.prod_lt_top fun i _ => tsum_geometric_lt_top.mpr (hr i)
  refine lt_of_le_of_lt ?_ hb
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let box (i : I) := s.image (fun c => c i)
  have hsub : s ⊆ Fintype.piFinset box :=
    fun c hc => Fintype.mem_piFinset.mpr fun i => mem_image.mpr ⟨c,hc,rfl⟩
  refine (sum_le_sum_of_subset hsub).trans ?_
  rw [← prod_univ_sum box (fun i m => r i ^ m)]
  exact prod_le_prod' fun i _ => ENNReal.sum_le_tsum _

/-- Strict negativity on every contributing direction suffices for
summability. Different translates and coefficient vectors may overlap. -/
theorem grid_series {ι : Type} [Fintype ι] (S : Set (ι → ℕ)) (T F : Finset (ι → ℕ))
    (h : ∀ k ∈ S, ∃ u ∈ F, ∃ c : (ι → ℕ) → ℕ, k = u + ∑ d ∈ T, c d • d)
    (w : (ι → ℕ) → ℝ) (hadd : ∀ k l, w (k+l) = w k + w l) (hneg : ∀ d ∈ T, w d < 0) :
    (∑' k : ι → ℕ, S.indicator (fun k => ENNReal.ofReal (Real.exp (w k))) k) < ⊤ := by
  classical
  let W : (ι → ℕ) →+ ℝ := {
    toFun := w
    map_zero' := left_eq_add.mp (by simpa only [add_zero] using hadd 0 0)
    map_add' := hadd
  }
  let decode (p : F × (T → ℕ)) := p.1.val + ∑ d : T, p.2 d • d.val
  have hrep (k : S) : ∃ p : F × (T → ℕ), decode p = k.val := by
    obtain ⟨u,hu,c,hc⟩ := h _ k.property
    refine ⟨(⟨u,hu⟩,fun d => c d.val),?_⟩
    exact (congrArg (u + ·) (sum_coe_sort T (fun d => c d • d))).trans hc.symm
  choose encode henc using hrep
  have hinj : Function.Injective encode := fun {k l} he =>
    Subtype.ext ((henc k).symm.trans ((congrArg decode he).trans (henc l)))
  let g := fun p : F × (T → ℕ) => ENNReal.ofReal (exp (W (decode p)))
  rw [← _root_.tsum_subtype]
  have he : (∑' k : S, ENNReal.ofReal (exp (w k.val))) = ∑' k : S, g (encode k) := by
    apply tsum_congr
    intro k
    unfold g
    rw [henc]
    rfl
  rw [he]
  refine (ENNReal.tsum_comp_le_tsum_of_injective hinj g).trans_lt ?_
  rw [ENNReal.tsum_prod',tsum_fintype]
  refine ENNReal.sum_lt_top.mpr fun u _ => ?_
  let r (d : T) := ENNReal.ofReal (exp (W d.val))
  have hr (d : T) : r d < 1 := ENNReal.ofReal_lt_one.mpr
    (exp_lt_one_iff.mpr (hneg _ d.property))
  have hg (c : T → ℕ) :
      g (u,c) = ENNReal.ofReal (exp (W u.val)) * ∏ d : T, r d ^ c d := by
    have hW (d : ι → ℕ) (m : ℕ) : W (m • d) = (m:ℝ) * W d :=
      (map_nsmul W m d).trans (nsmul_eq_mul _ _)
    simp only [g,decode,map_add,map_sum,hW,exp_add,exp_sum,
      ENNReal.ofReal_mul (exp_pos _).le]
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
    simp only [r,exp_nat_mul,ENNReal.ofReal_pow (exp_pos _).le]
  simp_rw [hg]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (geometric_product r hr)

end Flatness.Local
