import Flatness.Rounding
import Flatness.Bounds
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-! Minkowski in the dual of a lattice quotient, with the image lattice
written in its own basis. -/
open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Flatness
variable {n d : ℕ} {K : Set (V n)}

def gridGroup (d : ℕ) : AddSubgroup (V d) where
  carrier := range grid
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,by ext i; simp [grid]⟩
  zero_mem' := ⟨0,by ext i; simp [grid]⟩
  neg_mem' := by
    rintro _ ⟨x,rfl⟩
    exact ⟨-x,by ext i; simp [grid]⟩

private def cube (d : ℕ) : Set (V d) := univ.pi fun _ => Ico 0 1

private theorem grid_fundamental (d : ℕ) :
    IsAddFundamentalDomain (gridGroup d) (cube d) volume := by
  apply IsAddFundamentalDomain.mk'
  · exact (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet
  intro x
  let g : gridGroup d := ⟨grid (-floorVec x),-floorVec x,rfl⟩
  refine ⟨g,?_,?_⟩
  · intro i _
    change ((-floorVec x) i : ℝ) + x i ∈ Ico (0:ℝ) 1
    simp only [Pi.neg_apply, Int.cast_neg,floorVec,add_comm,← sub_eq_add_neg]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · intro y hy
    obtain ⟨k,hk⟩ : ∃ k, grid k = (y : V d) := y.property
    apply Subtype.ext
    rw [← hk]
    ext i
    have h : (y : V d) i + x i ∈ Ico (0:ℝ) 1 := hy i (mem_univ i)
    rw [← hk,mem_Ico] at h
    change 0 ≤ (k i:ℝ) + x i ∧ (k i:ℝ) + x i < 1 at h
    have he : ⌊x i⌋ = -k i := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    change (k i:ℝ) = ((-floorVec x) i:ℝ)
    simp [floorVec,he]

lemma grid_volume {S : Set (V d)} (hc : Convex ℝ S) (hs : ∀ x ∈ S, -x ∈ S)
    (hz : ∀ z : Z d, z ≠ 0 → grid z ∉ S) : volume S ≤ 2^d := by
  letI : Countable (gridGroup d) :=
    (Set.countable_range (grid (n := d))).to_subtype
  have hf : volume (cube d) = 1 := by simp [cube, Real.volume_pi_Ico]
  by_contra! h
  have h' : volume (cube d) * 2 ^ Module.finrank ℝ (V d) < volume S := by
    simpa [hf, V, Module.finrank_pi] using h
  obtain ⟨x,hx,hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (grid_fundamental d) hs hc h'
  obtain ⟨z,hz'⟩ : ∃ z, grid z = (x : V d) := x.property
  have hnz : z ≠ 0 := by
    rintro rfl
    exact hx (Subtype.ext (by rw [← hz']; ext i; simp [grid]))
  exact hz z hnz (hz'.symm ▸ hxs)

lemma width_project (q : QuotientMap n d) {w : ℝ} (hw : WidthAtLeast K w) :
    WidthAtLeast (q.q '' K) w := by
  intro a ha
  have hcol (i : Fin n) : ∃ z, q.q (Pi.single i 1) = grid z := by
    obtain ⟨z,hz⟩ := q.integral (Pi.single i 1)
    refine ⟨z,?_⟩
    rw [← hz]
    congr 1
    ext j
    by_cases h : j = i <;> simp [grid,h]
  choose z hz using hcol
  let b : Z n := fun i => ∑ j, a j * z i j
  have he (x : V n) : evaluates a (q.q x) = evaluates b x := by
    have hx : q.q x = ∑ i, x i • grid (z i) := by
      conv_lhs =>
        arg 2
        rw [show x = ∑ i, x i • (Pi.single i (1:ℝ)) by
          ext j; simp [Finset.sum_apply,Pi.single_apply]]
      simp only [map_sum,map_smul,hz]
    rw [hx]
    simp only [evaluates, b, grid, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_sum,Int.cast_mul,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hb : b ≠ 0 := by
    intro h
    apply ha
    ext i
    obtain ⟨k,hk⟩ := q.onto (Pi.single i 1)
    have hi := he (grid k)
    rw [hk,h] at hi
    simpa [evaluates,grid,Pi.single_apply] using hi
  obtain ⟨x,hx,y,hy,h⟩ := hw b hb
  exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,by rwa [he,he]⟩

private lemma polar_convex (U : Set (V d)) : Convex ℝ (polar U) := by
  intro x hx y hy a b ha hb hab u hu
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  simp_rw [mul_left_comm (u _) a, mul_left_comm (u _) b, ← Finset.mul_sum]
  exact (add_le_add (mul_le_of_le_one_right ha (hx u hu))
    (mul_le_of_le_one_right hb (hy u hu))).trans_eq hab

theorem polar_volume {Q : Set (V d)} {w : ℝ} (hw : 0 < w) (hQ : WidthAtLeast Q w) :
    (volume (polar (Q-Q))).toReal ≤ (2/w)^d := by
  let U := polar (Q-Q)
  have hs (y : V d) (hy : y ∈ U) : -y ∈ U := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    have hh := hy (b-a) (mem_sub.mpr ⟨b,hb,a,ha,rfl⟩)
    rw [← neg_sub a b] at hh
    simpa only [Pi.neg_apply,neg_mul,mul_neg] using hh
  have hlt (t : ℝ) (ht : t ∈ Ioo 0 w) : t^d * (volume U).toReal ≤ 2^d := by
    have hav : volume (t • U) ≤ 2^d := by
      refine grid_volume ((polar_convex _).smul _) ?_ ?_
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hx
        exact mem_smul_set.mpr ⟨-y,hs y hy,smul_neg _ _⟩
      · intro z hz hg
        obtain ⟨x,hx,y,hy,hxy⟩ := hQ z hz
        obtain ⟨u,hu,he⟩ := mem_smul_set.mp hg
        have h := hu (x-y) (mem_sub.mpr ⟨x,hx,y,hy,rfl⟩)
        have h' := mul_le_of_le_one_right ht.1.le h
        apply (not_le.mpr ht.2)
        refine hxy.trans (le_trans ?_ h')
        simp only [evaluates,← Finset.sum_sub_distrib,Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by
          have he' : t * u i = (z i:ℝ) := congrFun he i
          rw [Pi.sub_apply,← he']
          exact le_of_eq (by ring)
    have h := ENNReal.toReal_mono (by finiteness) hav
    rw [Measure.addHaar_smul_of_nonneg _ ht.1.le,Module.finrank_pi,Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.1.le _)] at h
    simpa using h
  have hm : w ∈ closure (Ioo 0 w) := by rw [closure_Ioo hw.ne]; exact ⟨hw.le,le_rfl⟩
  have hl := ContinuousWithinAt.closure_le hm
    (((continuous_id.pow d).mul (continuous_const (y := (volume U).toReal))).continuousWithinAt)
    continuousWithinAt_const hlt
  rw [div_pow,le_div_iff₀ (pow_pos hw d),mul_comm]
  exact hl

end Flatness
