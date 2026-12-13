import Flatness.Vanishing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A smooth degree-zero cutoff on the punctured space. The two cone
inequalities use the original norms. The auxiliary Euclidean norm is used
only to normalize a ray before evaluating the smooth functions. -/
noncomputable section
open Set Function
open scoped ContDiff
namespace Flatness.Local.ConeCut

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Angular (L : E →L[ℝ] F) (c : ℝ) (f : E → ℝ) : Prop where
  zero : f 0 = 0
  smooth : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z
  scale : ∀ r : ℝ, 0 < r → ∀ z, f (r • z) = f z
  outer : ∀ z, 2*c*‖z‖ ≤ ‖L z‖ → f z = 0
  inner : ∀ z, z ≠ 0 → ‖L z‖ ≤ c*‖z‖ → f z = 1

lemma angular_exists (L : E →L[ℝ] F) {c : ℝ} (hc : 0 < c) :
    ∃ f : E → ℝ, Angular L c f := by
  have hU : IsOpen {z : E | ‖L z‖ < 2*c*‖z‖} :=
    isOpen_lt L.continuous.norm (continuous_const.mul continuous_norm)
  have hV : IsOpen {z : E | c*‖z‖ < ‖L z‖} :=
    isOpen_lt (continuous_const.mul continuous_norm) L.continuous.norm
  obtain ⟨u,hu,du,ru⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨v,hv,dv,rv⟩ := hV.exists_contDiff_support_eq (n := ⊤)
  have hu' (z : E) : u z ≠ 0 ↔ ‖L z‖ < 2*c*‖z‖ := by
    change z ∈ support u ↔ _
    rw [hu]; rfl
  have hv' (z : E) : v z ≠ 0 ↔ c*‖z‖ < ‖L z‖ := by
    change z ∈ support v ↔ _
    rw [hv]; rfl
  let e := toEuclidean (E := E)
  let s := fun z => ‖e z‖⁻¹
  let a := fun z => s z • z
  have spos {z : E} (hz : z ≠ 0) : 0 < s z :=
    inv_pos.mpr (norm_pos_iff.mpr (by simpa using hz))
  have hu'' {z : E} (hz : z ≠ 0) : u (a z) ≠ 0 ↔ ‖L z‖ < 2*c*‖z‖ := by
    have hp := spos hz
    rw [hu']
    unfold a
    rw [map_smul,norm_smul_of_nonneg hp.le,norm_smul_of_nonneg hp.le,
      mul_left_comm (2*c) (s z),mul_lt_mul_iff_right₀ hp]
  have hv'' {z : E} (hz : z ≠ 0) : v (a z) ≠ 0 ↔ c*‖z‖ < ‖L z‖ := by
    have hp := spos hz
    rw [hv']
    unfold a
    rw [map_smul,norm_smul_of_nonneg hp.le,norm_smul_of_nonneg hp.le,
      mul_left_comm c (s z),mul_lt_mul_iff_right₀ hp]
  let f := fun z => u (a z) / (u (a z) + v (a z))
  have hf : f 0 = 0 := by
    have h0 : u 0 = 0 := by simpa using not_congr (hu' 0)
    simp [f,a,h0]
  refine ⟨f,hf,?_,?_,?_,?_⟩
  · intro z hz
    have hne : u (a z) + v (a z) ≠ 0 := by
      have hru : 0 ≤ u (a z) := (ru ⟨_,rfl⟩).1
      have hrv : 0 ≤ v (a z) := (rv ⟨_,rfl⟩).1
      rcases lt_or_ge (c*‖z‖) ‖L z‖ with h|h
      · exact (add_pos_of_nonneg_of_pos hru (hrv.lt_of_ne ((hv'' hz).mpr h).symm)).ne'
      have h' : ‖L z‖ < 2*c*‖z‖ := by nlinarith [mul_pos hc (norm_pos_iff.mpr hz)]
      exact (add_pos_of_pos_of_nonneg (hru.lt_of_ne ((hu'' hz).mpr h').symm) hrv).ne'
    have hen : e z ≠ 0 := by simpa using hz
    have ha : ContDiffAt ℝ ∞ a z :=
      ((e.contDiff.contDiffAt.norm ℝ hen).inv (norm_ne_zero_iff.mpr hen)).smul contDiffAt_id
    exact (du.contDiffAt.comp z ha).div
      ((du.contDiffAt.comp z ha).add (dv.contDiffAt.comp z ha)) hne
  · intro r hr z
    have he : a (r • z) = a z := by
      unfold a s
      rw [map_smul,norm_smul_of_nonneg hr.le,mul_inv_rev,smul_smul,
        mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]
    simp only [f,he]
  · intro z h
    by_cases hz : z = 0
    · exact hz ▸ hf
    have h0 : u (a z) = 0 := by_contra fun hne => h.not_gt ((hu'' hz).mp hne)
    simp [f,h0]
  · intro z hz h
    have h' : ‖L z‖ < 2*c*‖z‖ := by nlinarith [mul_pos hc (norm_pos_iff.mpr hz)]
    have h0 : v (a z) = 0 := by_contra fun hne => h.not_gt ((hv'' hz).mp hne)
    simp [f,h0,(hu'' hz).mpr h']

end Flatness.Local.ConeCut
