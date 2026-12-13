import Flatness.Endpoint

/-! The two conclusions of Theorem 1 from the same rank bound. -/
open Set Real MeasureTheory
open scoped Pointwise
noncomputable section
namespace Flatness
variable {n d : ℕ} {K : Set (V n)} {w : ℝ}

def polar (U : Set (V d)) := {y : V d | ∀ x ∈ U, ∑ i, x i * y i ≤ 1}

/-- The three classical external inequalities, all in image lattice coordinates
(covolume one). The lower bound w on the width is an explicit premise. -/
structure VolumeLaws (K : Set (V n)) (w : ℝ) : Prop where
  minkowski : WidthAtLeast K w → ∀ d, 0 < d → d ≤ n → ∀ q : QuotientMap n d,
    (volume (polar ((q.q '' K) - (q.q '' K)))).toReal ≤ (2/w)^d
  kuperberg : ∀ d, 0 < d → d ≤ n → ∀ q : QuotientMap n d,
    π^d / d.factorial ≤ (volume ((q.q '' K) - (q.q '' K))).toReal *
      (volume (polar ((q.q '' K) - (q.q '' K)))).toReal
  rogersShephard : ∀ d, 0 < d → d ≤ n → ∀ q : QuotientMap n d,
    (volume ((q.q '' K) - (q.q '' K))).toReal ≤ 4^d * projectedVolume K q

lemma width_factor {v u p : ℝ} (hd : 0 < d) (hw : 0 < w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : p ≤ (2 / w)^d)
    (hk : π^d / d.factorial ≤ u * p) (hrs : u ≤ 4^d * v) :
    root d v⁻¹ ≤ 8 / (π*w) * scale d := by
  have hf : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have h := hk.trans ((mul_le_mul_of_nonneg_left hm hu).trans
    (mul_le_mul_of_nonneg_right hrs (by positivity)))
  have hv' : 0 < v := by
    by_contra! h'
    rw [le_antisymm h' hv, mul_zero, zero_mul] at h
    exact not_lt.mpr h (by positivity)
  have hs := scale_pos d
  apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
  rw [root_pow hd (by positivity), mul_pow, scale, root_pow hd hf.le,
      ← one_div, div_le_iff₀ hv']
  have hπ := Real.pi_pos
  rw [div_pow] at h
  rw [div_pow, mul_pow]
  field_simp at h ⊢
  rw [show (8:ℝ)^d = 4^d * 2^d by rw [← mul_pow]; norm_num]
  linarith

lemma coeff_le_width (hw : 0 < w) (hK : WidthAtLeast K w) (laws : VolumeLaws K w)
    (hd : 0 < d) (hdn : d ≤ n) : coeff (profile K) d ≤ 8 / (π*w) := by
  rw [coeff, div_le_iff₀ (scale_pos d)]
  have hs := scale_pos d
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨q,rfl⟩
  exact width_factor hd hw ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (laws.minkowski hK d hd hdn q) (laws.kuperberg d hd hdn q)
    (laws.rogersShephard d hd hdn q)

theorem subspace_bound_of_rank
    (h : radius K ≤ constant * rankSum n (coeff (profile K))) :
    radius K ≤ 3 * exp 1 ^ 3 * (harmonic n : ℝ) * largest K := by
  have hp : 0 ≤ largest K := by
    apply Real.sSup_nonneg
    rintro _ ⟨i,_,rfl⟩
    exact profile_nonneg K i
  have hsum := rankSum_le_harmonic (R := profile K) (n := n) hp
    (fun _ hd hdn => le_largest hd hdn)
  refine (h.trans (mul_le_mul_of_nonneg_left hsum constant_pos.le)).trans_eq ?_
  unfold constant
  ring

theorem width_product_of_rank (hw : 0 < w) (hK : WidthAtLeast K w)
    (laws : VolumeLaws K w) (h : radius K ≤ constant * rankSum n (coeff (profile K))) :
    radius K * w ≤ 24 * exp 1 ^ 2 / π * n := by
  have hsum := rankSum_le_linear (n := n) (A := coeff (profile K))
    (fun _ hd hdn => coeff_le_width hw hK laws hd hdn)
  refine (mul_le_mul_of_nonneg_right (h.trans
    (mul_le_mul_of_nonneg_left hsum constant_pos.le)) hw.le).trans_eq ?_
  unfold constant
  field_simp
  ring

/-- Centering K to run the descent moves the forbidden lattice translate. -/
def MissesTranslate (K : Set (V n)) : Prop :=
  ∃ a : V n, ∀ z : Z n, grid z - a ∉ interior K

lemma hollow_misses (hh : Hollow K) : MissesTranslate K :=
  ⟨0, fun z => by simpa using hh z⟩

lemma one_le_of_missed_translate (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (hm : MissesTranslate K) : 1 ≤ radius K := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨x,hx⟩ := hi
  apply le_csInf (exists_cover ⟨x,hx⟩)
  intro r hr
  by_contra! h
  obtain ⟨y,hy,z,hz⟩ := hr.2 (a + (1-r) • x)
  apply ha z
  rw [← hz, add_assoc, add_sub_cancel_left]
  exact hv.combo_interior_self_mem_interior hx hy (by linarith) hr.1 (by ring)

theorem both_bounds (hk : IsCompact K) (hv : Convex ℝ K) (hi : 0 ∈ interior K)
    {X : Type*} (D : Descent (n := n) (profile K) X) (hf : Endpoint D) :
    (largest K ≤ radius K ∧
      radius K ≤ 3 * exp 1 ^ 3 * (harmonic n : ℝ) * largest K) ∧
    (∀ w, 0 < w → WidthAtLeast K w → VolumeLaws K w → MissesTranslate K →
      w ≤ 24 * exp 1 ^ 2 / π * n) := by
  obtain ⟨hl,hu⟩ := rank_bounds hk hv hi D hf
  refine ⟨⟨hl,subspace_bound_of_rank hu⟩,fun w hw hK laws hm => ?_⟩
  have hr := one_le_of_missed_translate hv ⟨0,hi⟩ hm
  exact (le_mul_of_one_le_left hw.le hr).trans (width_product_of_rank hw hK laws hu)

end Flatness
