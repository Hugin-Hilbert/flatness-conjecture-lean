import Flatness.Abundance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The dominant monomial argument in Lemma 6, separated from the construction
of simultaneous evaluation maps. -/
open Filter Finset
open scoped Topology Pointwise
noncomputable section
namespace Flatness
abbrev Coords (k : ℕ) := Fin k → ℂ

theorem leading_independent {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℂ W]
    (v : ι → W) (w : ι → ℝ) (hw : Function.Injective w)
    (ev : ℕ → W →ₗ[ℂ] ℂ)
    (hne : ∀ i, ∀ᶠ t in atTop, ev t (v i) ≠ 0)
    (hsep : ∀ i j, w i < w j → Tendsto (fun t => ev t (v i) / ev t (v j)) atTop (𝓝 0)) :
    LinearIndependent ℂ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  by_contra hi
  let S := univ.filter fun j => a j ≠ 0
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image w ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let F (l : ι) (t : ℕ) := a l * (ev t (v l) / ev t (v j))
  have hlim (l : ι) (_ : l ∈ univ) :
      Tendsto (F l) atTop (𝓝 (if l = j then a j else 0)) := by
    by_cases h : l = j
    · subst l
      rw [if_pos rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hne j] with t ht
      simp [F,ht]
    rw [if_neg h]
    by_cases hzero : a l = 0
    · simp [F,hzero]
    have hlt := lt_of_le_of_ne (hmax l (mem_filter.mpr ⟨mem_univ _,hzero⟩))
      (fun e => h (hw e))
    simpa [F] using (hsep l j hlt).const_mul (a l)
  have hsum := tendsto_finsetSum univ hlim
  simp only [sum_ite_eq',mem_univ,if_true] at hsum
  have hz (t : ℕ) : ∑ l, F l t = 0 := by
    have he := congrArg (ev t) ha
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at he
    simp only [F, ← mul_div_assoc, ← sum_div, he, zero_div]
  simp_rw [hz] at hsum
  exact (mem_filter.mp hj).2 (tendsto_nhds_unique hsum tendsto_const_nhds)

end Flatness
