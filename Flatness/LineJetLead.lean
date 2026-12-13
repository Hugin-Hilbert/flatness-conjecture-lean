import Flatness.ConeInitial

/-! A nonzero Taylor component below order l gives a complex direction
on which the polynomial dominates a positive multiple of t^l for small t>0. -/
noncomputable section
open MvPolynomial Filter
open scoped Topology
namespace Flatness.Local.LineJet
variable {k l j : ℕ} {p : Poly k}

lemma scale_eval (hp : p.IsHomogeneous j) (a : Point k) (t : ℂ) :
    eval (t • a) p = t ^ j * eval a p := by
  rw [eval_eq,eval_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,← hp.degree_eq_sum_deg_support hs]
  ring

lemma direction (hk : 0 < k) (h : homogeneousComponent j p ≠ 0) :
    ∃ a : Point k, a ≠ 0 ∧ eval a (homogeneousComponent j p) ≠ 0 := by
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · refine ⟨fun _ => 1,fun he => one_ne_zero (congrFun he ⟨0,hk⟩),?_⟩
    rw [homogeneousComponent_zero,eval_C]
    exact fun he => h (by rw [homogeneousComponent_zero,he,map_zero])
  · obtain ⟨a,i,hi,ha⟩ := Cone.nonzero_direction
      (homogeneousComponent_isHomogeneous j p) h hj
    exact ⟨a,fun he => hi (he ▸ rfl),ha⟩

lemma leading (hk : 0 < k) (h : ∃ j < l, homogeneousComponent j p ≠ 0) :
    ∃ a : Point k, a ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, c * t^l ≤ ‖eval ((t:ℂ) • a) p‖ := by
  classical
  let j := Nat.find h
  obtain ⟨hj,hp⟩ : j < l ∧ homogeneousComponent j p ≠ 0 := Nat.find_spec h
  obtain ⟨a,ha,hne⟩ := direction hk hp
  have hz (i : ℕ) (hi : i < j) : homogeneousComponent i p = 0 :=
    Classical.byContradiction fun he => Nat.find_min h hi ⟨hi.trans hj,he⟩
  let S := Finset.range (p.totalDegree+1)
  have hmem : j ∈ S := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_of_not_gt fun h' => hp (homogeneousComponent_eq_zero _ _ h')))
  let g (t : ℝ) : ℂ :=
    ∑ i ∈ S, (t:ℂ)^(i-j) * eval a (homogeneousComponent i p)
  have hg : g 0 = eval a (homogeneousComponent j p) := by
    unfold g
    rw [Finset.sum_eq_single_of_mem j hmem]
    · simp
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hlt|hlt
      · rw [hz i hlt,map_zero,mul_zero]
      · rw [Complex.ofReal_zero,zero_pow (by omega : i-j ≠ 0),zero_mul]
  have he (t : ℝ) : eval ((t:ℂ) • a) p = (t:ℂ)^j * g t := by
    calc
      _ = ∑ i ∈ S, eval ((t:ℂ) • a) (homogeneousComponent i p) := by
        rw [← map_sum,sum_homogeneousComponent]
      _ = _ := by
        unfold g
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases lt_or_ge i j with hi|hi
        · rw [hz i hi,map_zero,map_zero,mul_zero,mul_zero]
        · rw [scale_eval (homogeneousComponent_isHomogeneous i p),← mul_assoc,
            ← pow_add,Nat.add_sub_of_le hi]
  have hc : Continuous g :=
    continuous_finsetSum _ fun _ _ => (Complex.continuous_ofReal.pow _).mul continuous_const
  have hpos : 0 < ‖g 0‖ := norm_pos_iff.mpr (by rwa [hg])
  let c := ‖g 0‖/2
  have hcpos : 0 < c := half_pos hpos
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, c < ‖g t‖ :=
    hc.norm.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos))
  refine ⟨a,ha,c,hcpos,?_⟩
  filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (show (0:ℝ) < 1 from one_pos)).filter_mono nhdsWithin_le_nhds] with t ht hgt ht'
  change 0 < t at ht
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,mul_comm c]
  exact mul_le_mul (pow_le_pow_of_le_one ht.le ht'.le hj.le) hgt.le hcpos.le
    (pow_nonneg ht.le _)

end Flatness.Local.LineJet
