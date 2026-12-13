import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! A smooth cutoff for mathlib 4.32. Divide two smooth support functions
by their pointwise sum to prescribe the zero and one level sets. -/

open Set Function
open scoped ContDiff
namespace CConvexGromov.Port

theorem smoothCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U K : Set E} (hu : IsOpen U) (hk : IsClosed K) (hku : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc (0:ℝ) 1 ∧
      support χ = U ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨f,hf,hfc,hfr⟩ := hu.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g,hg,hgc,hgr⟩ := hk.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hf0 (x : E) : 0 ≤ f x := (hfr (mem_range_self x)).1
  have hg0 (x : E) : 0 ≤ g x := (hgr (mem_range_self x)).1
  have hpos (x : E) : 0 < f x + g x := by
    by_cases h : x ∈ K
    · have hfx : f x ≠ 0 := show x ∈ support f from hf.symm ▸ hku h
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hf0 x) hfx.symm) (hg0 x)
    · have hgx : g x ≠ 0 := show x ∈ support g from hg.symm ▸ (show x ∈ Kᶜ from h)
      exact add_pos_of_nonneg_of_pos (hf0 x) (lt_of_le_of_ne (hg0 x) hgx.symm)
  refine ⟨fun x => f x / (f x + g x),hfc.div (hfc.add hgc) (fun x => (hpos x).ne'),?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨div_nonneg (hf0 x) (hpos x).le,(div_le_one (hpos x)).mpr
      (le_add_of_nonneg_right (hg0 x))⟩
  · rw [← hf]
    ext x
    simp only [mem_support,ne_eq,div_eq_zero_iff,(hpos x).ne',or_false]
  · intro x hx
    have hgx : g x = 0 := by
      by_contra hh
      exact (show x ∈ Kᶜ by rw [← hg]; exact hh) hx
    exact (div_eq_one_iff_eq (hpos x).ne').mpr (by rw [hgx,add_zero])

end CConvexGromov.Port
