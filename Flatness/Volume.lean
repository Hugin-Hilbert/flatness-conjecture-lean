import Flatness.Lattice
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The lower bound in (1), including all full-rank lattice quotients. -/
open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Flatness
variable {n d : ℕ} {K : Set (V n)}

theorem exists_cover (hi : (interior K).Nonempty) : ∃ r, Covers K r := by
  obtain ⟨p,hp⟩ := hi
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let r := 2 / ε
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr.le,?_⟩
  intro b
  let a (i : Fin n) := -b i - r * p i
  let x (i : Fin n) := p i + Int.fract (a i) / r
  refine ⟨x, hball ?_, fun i => -⌊a i⌋, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    change |p i + Int.fract (a i) / r - p i| < ε
    rw [add_sub_cancel_left, abs_of_nonneg (div_nonneg (Int.fract_nonneg _) hr.le),
        div_lt_iff₀ hr, show ε*r = 2 by unfold r; field_simp]
    linarith [Int.fract_lt_one (a i)]
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, grid, Int.cast_neg, x]
    rw [mul_add, mul_div_cancel₀ _ hr.ne']
    have hi := Int.floor_add_fract (a i)
    unfold a at *
    linarith

theorem one_le_radius (hk : Convex ℝ K) (hi : (interior K).Nonempty)
    (hh : Hollow K) : 1 ≤ radius K :=
  le_csInf (exists_cover hi) fun _ h => one_le_of_hollow hk hi hh h

/-- Cut T into its intersections with the translates of a half-open cube.
Translating them back covers a unit cube, even when the new pieces overlap. -/
lemma volume_of_translates {T : Set (V n)} (ht : MeasurableSet T)
    (h : ∀ y : V n, ∃ z : Z n, y + grid z ∈ T) : 1 ≤ volume T := by
  let C : Set (V n) := univ.pi fun _ => Ico (0:ℝ) 1
  have hc : volume C = 1 := by simp [C, Real.volume_pi_Ico]
  have hm : MeasurableSet C := MeasurableSet.pi (countable_univ) fun _ _ => measurableSet_Ico
  let S (z : Z n) := T ∩ ((fun x => x + -grid z) ⁻¹' C)
  have hs (z) : MeasurableSet (S z) :=
    ht.inter (hm.preimage (measurable_id.add_const _))
  have hfloor {z : Z n} {x : V n} (hx : x ∈ S z) (i : Fin n) : ⌊x i⌋ = z i := by
    have hi : x i + -(z i:ℝ) ∈ Ico (0:ℝ) 1 := hx.2 i (mem_univ _)
    rw [mem_Ico] at hi
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro z w hzw
    exact disjoint_left.mpr fun x hx hy =>
      hzw (funext fun i => (hfloor hx i).symm.trans (hfloor hy i))
  have hcov : C ⊆ ⋃ z, (fun x => x + grid z) ⁻¹' S z := by
    intro x hx
    obtain ⟨z,hz⟩ := h x
    exact mem_iUnion.mpr ⟨z,hz,by simpa using hx⟩
  calc
    _ = volume C := hc.symm
    _ ≤ _ := measure_mono hcov
    _ ≤ ∑' z, volume ((fun x => x + grid z) ⁻¹' S z) := measure_iUnion_le _
    _ = ∑' z, volume (S z) := by simp_rw [measure_preimage_add_right]
    _ = volume (⋃ z, S z) := (measure_iUnion hd hs).symm
    _ ≤ volume T := measure_mono (iUnion_subset fun _ => inter_subset_left)

theorem Covers.volume_lower {r : ℝ} (hc : Covers K r) (hk : IsCompact K) :
    1 ≤ r^n * (volume K).toReal := by
  have h := volume_of_translates (hk.smul r).measurableSet (by
    intro y
    obtain ⟨x,hx,z,hz⟩ := hc.2 (-y)
    refine ⟨z, mem_smul_set.mpr ⟨x,hx,?_⟩⟩
    rw [← hz, add_neg_cancel_left])
  have ht := ENNReal.toReal_mono (hk.smul r).measure_lt_top.ne h
  rw [Measure.addHaar_smul_of_nonneg _ hc.1, Module.finrank_pi, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc.1 _), ENNReal.toReal_one] at ht
  exact ht

lemma profile_nonneg (K : Set (V n)) (d : ℕ) : 0 ≤ profile K d := by
  apply Real.sSup_nonneg
  rintro _ ⟨q,rfl⟩
  exact Real.rpow_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) _

theorem profile_le_radius (hk : IsCompact K) (hi : (interior K).Nonempty)
    (hd : 0 < d) : profile K d ≤ radius K := by
  apply le_csInf (exists_cover hi)
  intro r hr
  change Covers K r at hr
  refine Real.sSup_le ?_ hr.1
  rintro _ ⟨q,rfl⟩
  have hv : 1 ≤ r ^ d * projectedVolume K q :=
    (hr.project q).volume_lower (hk.image q.q.continuous_of_finiteDimensional)
  apply le_of_pow_le_pow_left₀ hd.ne' hr.1
  change root d (projectedVolume K q)⁻¹ ^ d ≤ r ^ d
  rw [root_pow hd (inv_nonneg.mpr (show 0 ≤ projectedVolume K q from ENNReal.toReal_nonneg))]
  have hpos : 0 < projectedVolume K q := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr.1 d) h]
  rw [← one_div, div_le_iff₀ hpos]
  exact hv

theorem largest_le_radius (hk : IsCompact K) (hi : (interior K).Nonempty) :
    largest K ≤ radius K := by
  refine Real.sSup_le ?_ (Real.sInf_nonneg (fun _ h => h.1))
  rintro _ ⟨d,hd,rfl⟩
  exact profile_le_radius hk hi hd.1

end Flatness
