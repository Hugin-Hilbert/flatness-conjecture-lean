import Flatness.Rounding

/-! The dimension comparison for a single projection, with no asymptotic lattice
counting theorem. It suffices to cover the inner projection by unit cubes. -/
open Set MeasureTheory Filter
open scoped Pointwise
noncomputable section
namespace Flatness
variable {n d : ℕ} {K : Set (V n)}

/-- Distinct lifted labels give linearly independent monomials. -/
def IndependentImages (K : Set (V n)) (D : ℕ → ℕ) (q : QuotientMap n d) : Prop :=
  ∀ (m : ℕ) (F : Finset (Z d)),
    (∀ k ∈ F, ∃ z : Z n, grid z ∈ (m:ℝ) • K ∧ q.q (grid z) = grid k) →
      F.card ≤ D m

lemma volume_floor_bound (hk : IsCompact K) :
    volume K ≤ ((finite_floors hk).toFinset.card : ENNReal) := by
  let F := (finite_floors hk).toFinset
  let A (k : Z n) := (fun x => x + -grid k) ⁻¹' Icc (0:V n) 1
  have hcov : K ⊆ ⋃ k ∈ F, A k := by
    intro x hx
    have hf : floorVec x ∈ F := (finite_floors hk).mem_toFinset.mpr ⟨x,hx,rfl⟩
    apply mem_iUnion₂.mpr
    refine ⟨floorVec x,hf,?_⟩
    have h : x + -grid (floorVec x) = fracVec x := by
      rw [← sub_eq_add_neg]
      exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact (split_floor x).symm)
    exact (show x + -grid (floorVec x) ∈ Icc (0:V n) 1 by rw [h]; exact frac_mem x)
  have ha (k : Z n) : volume (A k) = 1 := by
    rw [show A k = _ from rfl, measure_preimage_add_right]
    simp [Real.volume_Icc_pi]
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le F A).trans ?_)
  simp [ha,F]

lemma projection_positive (hk : IsCompact K) (hi : 0 ∈ interior K)
    (q : QuotientMap n d) : 0 < projectedVolume K q := by
  obtain ⟨r,hr⟩ := exists_cover (show (interior K).Nonempty from ⟨0,hi⟩)
  have hv : 1 ≤ r ^ d * projectedVolume K q :=
    (hr.project q).volume_lower (hk.image q.q.continuous_of_finiteDimensional)
  by_contra! h
  linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr.1 d) h]

lemma quotient_le_profile (hk : IsCompact K) (hi : 0 ∈ interior K)
    (q : QuotientMap n d) (hd : 0 < d) :
    root d (projectedVolume K q)⁻¹ ≤ profile K d := by
  obtain ⟨r,hr⟩ := exists_cover (show (interior K).Nonempty from ⟨0,hi⟩)
  refine le_csSup (s := Set.range (fun p : QuotientMap n d =>
    root d (projectedVolume K p)⁻¹)) ⟨r,?_⟩ ⟨q,rfl⟩
  rintro _ ⟨p,rfl⟩
  change root d (projectedVolume K p)⁻¹ ≤ r
  have hp := projection_positive hk hi p
  apply le_of_pow_le_pow_left₀ hd.ne' hr.1
  rw [root_pow hd (by positivity), ← one_div, div_le_iff₀ hp]
  exact (hr.project p).volume_lower (hk.image p.q.continuous_of_finiteDimensional)

lemma inner_count (hk : IsCompact K) (hv : Convex ℝ K) (hi : 0 ∈ interior K)
    {q : QuotientMap n d} {D : ℕ → ℕ} (hc : IndependentImages K D q)
    {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) :
    ∀ᶠ m : ℕ in atTop, (ρ*m)^d * projectedVolume K q ≤ (D m : ℝ) := by
  filter_upwards [rounded_lift q hv hi hr hr'] with m hm
  have hcomp := (hk.image q.q.continuous_of_finiteDimensional).smul (ρ*(m:ℝ))
  have hfin := finite_floors hcomp
  have hcard : hfin.toFinset.card ≤ D m := by
    apply hc
    intro k h
    obtain ⟨y,hy,rfl⟩ := hfin.mem_toFinset.mp h
    exact hm y hy
  have hb := (volume_floor_bound hcomp).trans (show
    (hfin.toFinset.card : ENNReal) ≤ (D m : ENNReal) by exact_mod_cast hcard)
  have ht := ENNReal.toReal_mono (ENNReal.natCast_ne_top (D m)) hb
  rw [Measure.addHaar_smul_of_nonneg _ (by positivity), Module.finrank_pi, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast] at ht
  exact ht

theorem abundance_of_images (hk : IsCompact K) (hv : Convex ℝ K) (hi : 0 ∈ interior K)
    {q : QuotientMap n d} {D : ℕ → ℕ} (hc : IndependentImages K D q) (hd : 0 < d) :
    abundance D d (profile K d) := by
  intro c hc' hsmall
  have hp := projection_positive hk hi q
  have hr : 0 < root d (projectedVolume K q)⁻¹ :=
    Real.rpow_pos_of_pos (inv_pos.mpr hp) _
  have hgap := (mul_le_mul_of_nonneg_left (quotient_le_profile hk hi q hd) hc'.le).trans_lt hsmall
  obtain ⟨ρ,hr₁,hr₂⟩ := exists_between hgap
  have hrp := (mul_pos hc' hr).trans hr₁
  filter_upwards [inner_count hk hv hi hc hrp hr₂,eventually_gt_atTop 0] with m hm hm'
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm'
  have hmul : c * m * root d (projectedVolume K q)⁻¹ < ρ * m := by
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right hr₁ hmp
  have hpow := pow_lt_pow_left₀ hmul (by positivity) hd.ne'
  rw [mul_pow (c*m), root_pow hd (by positivity), ← div_eq_mul_inv, div_lt_iff₀ hp] at hpow
  exact hpow.trans_le hm

end Flatness
