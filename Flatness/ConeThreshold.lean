import Flatness.ConeLinear

/-! Apply the cone estimate to a logarithmic weight, giving the stronger
radial bound by the dimension of the current prime. -/
noncomputable section
open MvPolynomial Real Filter
open scoped Topology
namespace Flatness.Local
variable {n d N : ℕ} {P : Ideal (Poly n)} {x : Point n}

theorem Stage.ideal_le_point (A : Stage n) : A.ideal ≤ pointIdeal A.x := by
  intro f hf
  have he := zeroThreshold_vanishes A.split A.admissible hf
  simpa only [he,map_zero,sub_zero] using subtract_value A.x f

namespace Cone

private lemma radius_estimate {r q u v C : ℝ} (hN : 0 < N) (hr : 0 < r) (hq : 0 < q)
    (hc : 0 < C) (hu : u ≤ q^N) (hv : v ≤ q)
    (hb : r^N ≤ C*(u+v*r^(N-1))) : r ≤ q * (1+2*C) := by
  by_cases h : q ≤ r
  · have hpow : q^N ≤ q * r^(N-1) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hq.le h (N-1)) hq.le)
      rw [← pow_succ',Nat.sub_add_cancel hN]
    have hb' := hb.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hu.trans hpow) (mul_le_mul_of_nonneg_right hv
        (pow_nonneg hr.le (N-1)))) hc.le)
    apply le_of_mul_le_mul_right _ (pow_pos hr (N-1))
    rw [← pow_succ',Nat.sub_add_cancel hN]
    exact hb'.trans (by nlinarith [mul_pos hq (pow_pos hr (N-1))])
  · exact (le_of_not_ge h).trans (le_mul_of_one_le_right hq.le (by linarith))

theorem log_compare (hn : 0 < n) {w : Fin d → Poly n} (hN : 0 < N)
    (h : pointIdeal x ^ N ≤ P ⊔ generated w * pointIdeal x ^ (N-1) ⊔ pointIdeal x ^ (N+1))
    (hw : ∀ i, w i ∈ linear x) (hs : Attains w)
    (H : Finset (Poly n)) (hne : H.Nonempty) (hH : Ideal.span (H : Set (Poly n)) = P) :
    ∃ (e : Point n ≃L[ℂ] (Point d × Point (n-d))) (B : ℝ), ∀ᶠ y in near x,
      radial x y ≤ max (linearLog e x y) ((N:ℝ)⁻¹ * block H hne y) + B := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let g : H → Poly n := Subtype.val
  have hg : generated g = P := by
    unfold generated g
    rw [Subtype.range_val]
    exact hH
  obtain ⟨e,he⟩ := full_coordinates hw hs
  obtain ⟨C,hC,hb⟩ := estimate hn h g hg
  refine ⟨e,log (1+2*C),?_⟩
  filter_upwards [hb.filter_mono inf_le_left, (MeasureTheory.volume.ae_ne x).filter_mono
    inf_le_right] with y hy hy'
  let z := max (linearLog e x y) ((N:ℝ)⁻¹ * block H hne y)
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hgen : size g y ≤ exp z ^ N := by
    rw [← Real.exp_nat_mul]
    apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
    intro i
    refine (norm_le_exp_log _).trans (exp_le_exp.mpr ?_)
    have hl : block H hne y ≤ N * z := by
      exact (inv_mul_le_iff₀ hNp).mp (le_max_right _ _)
    exact (block_le hne i.property y).trans hl
  have hw' : size w y ≤ exp z := by
    have hsize : size w y ≤ exp (linearLog e x y) := by
      rw [size,← he,linearLog]
      rcases (norm_nonneg (e (y-x)).1).eq_or_lt with h0|h0
      · rw [← h0]; exact (exp_pos _).le
      · exact (exp_log h0).symm.le
    exact hsize.trans (exp_le_exp.mpr (le_max_left _ _))
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hy')
  have hq := radius_estimate hN hr (exp_pos z) hC hgen hw' hy
  have ht := Real.log_le_log hr hq
  rw [Real.log_mul (exp_pos _).ne' (by positivity),log_exp] at ht
  exact ht

end Cone

theorem Stage.compare_dimension (A : Stage n) (hn : 0 < n) (hP : A.ideal ≠ ⊥) :
    ConeComparison A A.d := by
  obtain ⟨w,u,N,hN,hw,hs,_,_,_,h⟩ := (coordinates_all A.x A.ideal).cone_forms
    A.dimension_spec A.ideal_le_point A.dim_le
  obtain ⟨H,hne,hgood,hH⟩ := finite_generators hP
  obtain ⟨e,B,hb⟩ := Cone.log_compare hn hN h hw hs H hne hH
  exact ⟨e,H,hne,(N:ℝ)⁻¹,B,by positivity,fun f hf =>
    ⟨hgood f hf, hH ▸ (Ideal.subset_span (show f ∈ (H : Set (Poly n)) from hf))⟩,hb⟩

theorem Stage.dimension_cap (A : Stage n) (split : TwoWeightSplit n) (hψ : LogForm A.ψ)
    (hn : 0 < n) {t : ℝ} (ht : 0 < t) (h : radialTest A.x A.ψ t) : t ≤ A.d := by
  have hd : 0 < A.d := Nat.pos_of_ne_zero fun hz => A.zero_cap split hψ hn hz ht h
  by_cases hp : A.ideal = ⊥
  · rw [A.bottom_iff.mp hp]
    exact A.ambient_cap hn h
  exact A.cap_of_cone split hψ hd (A.compare_dimension hn hp) ht h

end Flatness.Local
