import Flatness.Columns
import Flatness.Bounds

/-! Both witnesses are compact convex sets with nonempty interior. The harmonic
body works against *all* integral quotient maps, including oblique quotients. -/
noncomputable section
open Finset MeasureTheory
namespace Flatness
variable {n d : ℕ}

def Body (K : Set (V n)) := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

lemma diagonal_body {a : V n} (ha : ∀ i, 0 < a i) : Body (diagonal a) := by
  have hcont : Continuous fun x : V n => ∑ i, a i * x i :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have he : diagonal a = (⋂ i, {x : V n | 0 ≤ x i}) ∩ {x | ∑ i, a i * x i ≤ 1} := by
    ext x; simp [diagonal]
  refine ⟨?_,?_,?_⟩
  · apply (isCompact_Icc (a := (0:V n)) (b := fun i => (a i)⁻¹)).of_isClosed_subset
    · rw [he]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply _)).inter
        (isClosed_le hcont continuous_const)
    · intro x hx
      refine ⟨hx.1,fun i => ?_⟩
      have h : a i*x i ≤ 1 := (single_le_sum
        (fun j _ => mul_nonneg (ha j).le (hx.1 j)) (mem_univ i)).trans hx.2
      change x i ≤ (a i)⁻¹
      rw [← one_div, le_div_iff₀ (ha i), mul_comm]
      exact h
  · intro x hx y hy r s hr hs hrs
    constructor
    · intro i
      exact add_nonneg (mul_nonneg hr (hx.1 i)) (mul_nonneg hs (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
      simp_rw [mul_left_comm (a _) r, mul_left_comm (a _) s, ← mul_sum]
      exact (add_le_add (mul_le_of_le_one_right hr hx.2)
        (mul_le_of_le_one_right hs hy.2)).trans_eq hrs
  · let U := (⋂ i, {x : V n | 0 < x i}) ∩ {x : V n | ∑ i, a i*x i < 1}
    have hu : IsOpen U := (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply _)).inter (isOpen_lt hcont continuous_const)
    have hsub : U ⊆ diagonal a := fun x hx =>
      ⟨fun i => (show 0 < x i from Set.mem_iInter.mp hx.1 i).le, hx.2.le⟩
    let t : V n := fun i => (a i)⁻¹ / ((n:ℝ)+1)
    refine ⟨t, interior_maximal hsub hu ?_⟩
    constructor
    · exact Set.mem_iInter.mpr fun i => div_pos (inv_pos.mpr (ha i)) (by positivity)
    · have ht (i : Fin n) : a i * t i = 1 / ((n:ℝ)+1) := by
        rw [show t i = _ from rfl, ← mul_div_assoc, mul_inv_cancel₀ (ha i).ne']
      change ∑ i, a i*t i < 1
      simp_rw [ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
      linarith

lemma harmonic_body (n : ℕ) : Body (harmonicBody n) :=
  diagonal_body fun i => by positivity

lemma wide_body (hn : 0 < n) : Body (wide n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : wide n = diagonal (fun _ => (n:ℝ)⁻¹) := by
    ext x
    simp only [wide, diagonal, Set.mem_setOf_eq, ← mul_sum, inv_mul_le_iff₀ hn', mul_one]
  rw [he]
  exact diagonal_body fun _ => by positivity

lemma simplex_in_projection (q : QuotientMap n d) (j : Fin d → Fin n) :
    weightedMap q j '' unitSimplex d ⊆ q.q '' harmonicBody n := by
  rintro _ ⟨t,ht,rfl⟩
  let b (i : Fin d) := (((j i).val + 1 : ℕ) : ℝ)
  let x (i : Fin d) := (t i * b i) • (Pi.single (j i) 1 : V n)
  refine ⟨∑ i, x i,⟨?_,?_⟩,?_⟩
  · intro k
    rw [Finset.sum_apply]
    apply sum_nonneg
    intro i _
    have ht' := ht.1 i
    by_cases h : k = j i <;> simp [x, h, b]
    positivity
  · simp only [Finset.sum_apply, mul_sum]
    rw [sum_comm]
    have he (i : Fin d) :
        (∑ k : Fin n, ((k.val+1 : ℕ) : ℝ)⁻¹ * x i k) = t i := by
      have hb : b i ≠ 0 := by unfold b; positivity
      simp only [x, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq', if_pos (mem_univ _)]
      change (b i)⁻¹ * (t i * b i) = t i
      field_simp
    simp_rw [he]
    exact ht.2
  · ext k
    simp only [map_sum, x, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weightedMap,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, minor, col, b]
    apply sum_congr rfl
    intro i _
    ring

theorem harmonic_projection (q : QuotientMap n d) :
    1 ≤ projectedVolume (harmonicBody n) q := by
  obtain ⟨j,hj,hsp⟩ := choose_columns q
  have hb := weighted_det q hj hsp
  have hc := (harmonic_body n).1.image q.q.continuous_of_finiteDimensional
  have hv : 1 ≤ volume (q.q '' harmonicBody n) := by
    refine (simplex_volume_lower d).trans (le_trans ?_ (measure_mono (simplex_in_projection q j)))
    rw [Measure.addHaar_image_linearMap]
    exact mul_le_mul_left (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hb) _
  simpa [projectedVolume] using ENNReal.toReal_mono hc.measure_lt_top.ne hv

theorem harmonic_largest_le_one (n : ℕ) : largest (harmonicBody n) ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨d,_,rfl⟩
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨q,rfl⟩
  exact Real.rpow_le_one (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (inv_le_one_of_one_le₀ (harmonic_projection q)) (by positivity)

/-- The lower bound is stated directly against any proposed uniform constant. -/
theorem subspace_lower (hn : 0 < n) {C : ℝ} (hc : 0 ≤ C)
    (uniform : ∀ K : Set (V n), Body K → radius K ≤ C * largest K) :
    Real.log ((n:ℝ)+1) ≤ (harmonic n:ℝ) ∧ (harmonic n:ℝ) ≤ C := by
  have h := uniform _ (harmonic_body n)
  rw [harmonic_radius hn] at h
  exact ⟨by simpa using log_add_one_le_harmonic n,
    h.trans (mul_le_of_le_one_right hc (harmonic_largest_le_one n))⟩

theorem classic_lower (hn : 0 < n) {C : ℝ}
    (uniform : ∀ K : Set (V n), Body K → Hollow K → ∀ w, WidthAtLeast K w → w ≤ C) :
    (n:ℝ) ≤ C :=
  uniform _ (wide_body hn) (wide_hollow hn) _ (wide_lower n)

end Flatness
