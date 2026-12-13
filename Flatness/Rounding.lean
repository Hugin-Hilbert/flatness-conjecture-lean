import Flatness.Volume
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

/-! The lattice part of Lemma 6. Rounding before projection produces a bounded
error that takes only finitely many *integral* corrections. -/
open Set MeasureTheory Filter
open scoped Pointwise
noncomputable section
namespace Flatness
variable {n d : ℕ} {K : Set (V n)}

def floorVec (x : V n) : Z n := fun i => ⌊x i⌋
def fracVec (x : V n) : V n := fun i => Int.fract (x i)

lemma split_floor (x : V n) : grid (floorVec x) + fracVec x = x :=
  funext fun _ => Int.floor_add_fract _

lemma frac_mem (x : V n) : fracVec x ∈ Icc (0 : V n) 1 :=
  ⟨fun _ => Int.fract_nonneg _,fun _ => (Int.fract_lt_one _).le⟩

lemma finite_floors (hk : IsCompact K) : (floorVec '' K).Finite := by
  have hlo (i : Fin n) := (hk.image (continuous_apply i)).bddBelow
  have hhi (i : Fin n) := (hk.image (continuous_apply i)).bddAbove
  choose a ha using hlo
  choose b hb using hhi
  apply (finite_Icc (floorVec a) (floorVec b)).subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨fun i => Int.floor_mono (ha i ⟨x,hx,rfl⟩),
    fun i => Int.floor_mono (hb i ⟨x,hx,rfl⟩)⟩

theorem bounded_rounding (q : QuotientMap n d) :
    ∃ C : ℝ, ∀ x : V n, ∃ z : Z n,
      ‖grid z - x‖ ≤ C ∧ q.q (grid z) = grid (floorVec (q.q x)) := by
  choose lift hl using q.onto
  let B : Set (V n) := Icc 0 1
  have hc : IsCompact B := isCompact_Icc
  have ht := finite_floors (hc.image q.q.continuous_of_finiteDimensional)
  have hf := (ht.image (grid ∘ lift)).isCompact
  obtain ⟨C,hC⟩ := (hf.prod hc).exists_bound_of_continuousOn
    (continuous_fst.sub continuous_snd).continuousOn
  refine ⟨C, fun x => ?_⟩
  let u := fracVec x
  let y := floorVec (q.q u)
  obtain ⟨k,hk⟩ := q.integral (floorVec x)
  have hsum : grid (floorVec x + lift y) = grid (floorVec x) + grid (lift y) := by
    ext i
    simp [grid]
  refine ⟨floorVec x + lift y,?_,?_⟩
  · have hu : grid (floorVec x + lift y) - x = grid (lift y) - u := by
      have hh : grid (floorVec x) = x - u := eq_sub_iff_add_eq.mpr (split_floor x)
      rw [hsum,hh]
      abel
    rw [hu]
    exact hC (grid (lift y),u) ⟨⟨y,⟨q.q u,⟨u,frac_mem x,rfl⟩,rfl⟩,rfl⟩,frac_mem x⟩
  · have he : q.q x = grid k + q.q u := by rw [← hk, ← map_add, show grid (floorVec x) + u = x from split_floor x]
    rw [hsum,map_add,hl,hk,he]
    ext i
    simp [grid, floorVec, y, Int.floor_intCast_add]

/-- Every label in a fixed inner dilation can be lifted for all large m. -/
theorem rounded_lift (q : QuotientMap n d) (hv : Convex ℝ K) (hi : 0 ∈ interior K)
    {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ (ρ*(m:ℝ)) • (q.q '' K),
      ∃ z : Z n, grid z ∈ (m:ℝ) • K ∧ q.q (grid z) = grid (floorVec y) := by
  obtain ⟨C,hC⟩ := bounded_rounding q
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hρ : 0 < 1-ρ := sub_pos.mpr hr'
  obtain ⟨k,hk⟩ := exists_nat_gt (C / (ε * (1-ρ)))
  filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 0] with m hm hm'
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm'
  have ht := (div_lt_iff₀ (mul_pos hε hρ)).mp
    (hk.trans_le (show (k:ℝ) ≤ m by exact_mod_cast hm))
  intro y hy
  obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := mem_smul_set.mp hy
  obtain ⟨z,hz,hq⟩ := hC ((ρ*(m:ℝ)) • x)
  rw [map_smul] at hq
  refine ⟨z,?_,hq⟩
  let v := grid z - (ρ*(m:ℝ)) • x
  let t := (m:ℝ)*(1-ρ)
  have htp : 0 < t := mul_pos hmp hρ
  have hv' : t⁻¹ • v ∈ K := by
    apply hball
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr htp), inv_mul_lt_iff₀ htp]
    exact hz.trans_lt (by unfold t; linarith)
  refine mem_smul_set.mpr ⟨_,hv hx hv' hr.le hρ.le (by ring),?_⟩
  rw [smul_add, smul_smul, smul_smul (m:ℝ) (1-ρ), mul_comm (m:ℝ) ρ,
    show (m:ℝ)*(1-ρ) = t from rfl, smul_inv_smul₀ htp.ne']
  exact add_sub_cancel _ _

end Flatness
