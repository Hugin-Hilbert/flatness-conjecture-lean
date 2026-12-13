import CslibFrontier.Foundations.Geometry.Flatness
import Flatness.Translate

/-! An integer direction divided by its content is a rank-one lattice
quotient. Its projected volume is bounded by the oscillation of the original
direction. This gives the lower width estimate needed for finiteness. -/
noncomputable section
open Cslib.Geometry MeasureTheory Set Real
namespace Flatness
variable {n : ℕ} {K : Set (V n)}

lemma eval_smul (u : Z n) (t : ℝ) (x : V n) :
    evaluates u (t • x) = t * evaluates u x := by
  simp only [evaluates,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma eval_add (u : Z n) (x y : V n) :
    evaluates u (x+y) = evaluates u x + evaluates u y := by
  simp [evaluates,mul_add,Finset.sum_add_distrib]

lemma eval_grid (u z : Z n) :
    evaluates u (grid z) = (↑(∑ i, u i * z i : ℤ) : ℝ) := by
  simp [evaluates,grid]

lemma primitive_lift (hn : 0 < n) {u : Z n} (hu : IsPrimitiveIntVec u) :
    ∃ z : Z n, evaluates u (grid z) = 1 := by
  obtain ⟨U,hU,hcol⟩ := exists_unimodular_with_first_col n hn u hu
  let B := U.det • U.adjugate
  let i : Fin n := ⟨0,hn⟩
  have h : B * U = 1 := (intMatrix_mul_inv hU).2
  have he : ∑ j, u j * B i j = 1 := by
    have h' := congrArg (fun M => M i i) h
    simpa only [Matrix.mul_apply,show i = ⟨0,hn⟩ from rfl, hcol,Matrix.one_apply_eq,
      mul_comm] using h'
  exact ⟨B i,by rw [eval_grid,he,Int.cast_one]⟩

def primitiveMap (hn : 0 < n) (u : Z n) (hu : IsPrimitiveIntVec u) :
    QuotientMap n 1 where
  q := {
    toFun := fun x _ => evaluates u x
    map_add' := fun x y => funext fun _ => eval_add u x y
    map_smul' := fun t x => funext fun _ => eval_smul u t x
  }
  integral := fun z => ⟨fun _ => ∑ i, u i * z i,funext fun _ => eval_grid u z⟩
  onto := by
    intro k
    obtain ⟨z,hz⟩ := primitive_lift hn hu
    refine ⟨fun i => k 0 * z i,?_⟩
    ext i
    have he : grid (fun j => k 0 * z j) = (k 0:ℝ) • grid z := by ext; simp [grid]
    change evaluates u (grid (fun j => k 0 * z j)) = (k i:ℝ)
    rw [he,eval_smul,hz,mul_one,Subsingleton.elim i 0]

lemma rank_one_le_width (hn : 0 < n) (hk : IsCompact K) (hi : 0 ∈ interior K)
    {u : Z n} (hu : IsPrimitiveIntVec u) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ x ∈ K, ∀ y ∈ K, evaluates u x - evaluates u y ≤ s) :
    1 ≤ s * largest K := by
  let q := primitiveMap hn u hu
  have hc : Continuous (evaluates u) := continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_apply _)
  obtain ⟨y,hy,hmin⟩ := hk.exists_isMinOn ⟨0,interior_subset hi⟩ hc.continuousOn
  let a : V 1 := fun _ => evaluates u y
  let b : V 1 := fun _ => evaluates u y + s
  have hsub : q.q '' K ⊆ Icc a b := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨fun _ => hmin hx,fun _ => by
      change evaluates u x ≤ evaluates u y + s
      linarith only [h x hx y hy]⟩
  have hv : volume (Icc a b) = ENNReal.ofReal s := by
    simp [Real.volume_Icc_pi, a, b]
  have hp : projectedVolume K q ≤ s := by
    have hm : volume (q.q '' K) ≤ volume (Icc a b) := measure_mono hsub
    rw [hv] at hm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans (ENNReal.toReal_ofReal hs).le
  have hq : (projectedVolume K q)⁻¹ ≤ largest K := by
    simpa [root] using (quotient_le_profile hk hi q one_pos).trans (le_largest one_pos hn)
  have hpos := projection_positive hk hi q
  calc
    1 = projectedVolume K q * (projectedVolume K q)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
    _ ≤ s * largest K := mul_le_mul hp hq (inv_nonneg.mpr hpos.le) hs

theorem width_inverse_le (hn : 0 < n) (hk : IsCompact K) (hi : 0 ∈ interior K)
    {a : Z n} (ha : a ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ x ∈ K, ∀ y ∈ K, evaluates a x - evaluates a y ≤ s) :
    1 ≤ s * largest K := by
  obtain ⟨g,u,hg,hu,hfactor⟩ := exists_primitive_factor ha
  have he (x : V n) : evaluates a x = g * evaluates u x := by
    simp only [evaluates,hfactor,Int.cast_mul,Int.cast_natCast,Finset.mul_sum,mul_assoc]
  apply rank_one_le_width hn hk hi hu hs
  intro x hx y hy
  have hh := h x hx y hy
  rw [he,he,← mul_sub] at hh
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  by_contra! he'
  exact (not_lt.mpr hh) (he'.trans_le (le_mul_of_one_le_left (hs.trans he'.le) hg'))

end Flatness
