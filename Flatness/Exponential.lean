import Flatness.Sequences
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Elementary specialization, II. Distinct monomials along an exponential
path have distinct exponential rates. After division by the largest term,
a nonzero polynomial converges to a nonzero constant. -/
noncomputable section
open Filter Finset MvPolynomial Real
open scoped Topology
namespace Flatness.Local.Seq
variable {k : ℕ}

theorem independent_rates (k : ℕ) : ∃ a : Fin k → ℝ, LinearIndependent ℤ a := by
  have h : (k : Cardinal) ≤ Module.rank ℚ ℝ := by
    rw [Real.rank_rat_real]
    exact Cardinal.natCast_lt_aleph0.le.trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨a,ha⟩ := exists_linearIndependent_of_le_rank h
  exact ⟨a, ha.restrict_scalars' ℤ⟩

def ray (a : ℝ) (t : ℕ) : ℂ := exp (a*t)

lemma ray_bound (a : ℝ) : Moderate (ray a) := by
  refine ⟨|a|,abs_nonneg _,Eventually.of_forall fun t => ?_⟩
  rw [ray,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg t))

def point (a : ℝ) : B := ⟨ray a,ray_bound a⟩

def rate (a : Fin k → ℝ) (v : Fin k →₀ ℕ) := ∑ i, (v i:ℝ) * a i

lemma rate_injective {a : Fin k → ℝ} (ha : LinearIndependent ℤ a) :
    Function.Injective (rate a) := by
  intro u v huv
  have h : ∑ i, ((u i:ℤ) - (v i:ℤ)) • a i = 0 := by
    simp only [sub_smul,natCast_zsmul, nsmul_eq_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr huv
  exact Finsupp.ext fun i => by
    exact_mod_cast sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp ha) _ h i)

def polySeq (a : Fin k → ℝ) : Poly k →+* B := eval₂Hom constant (point ∘ a)

lemma poly_at (a : Fin k → ℝ) (t : ℕ) (f : Poly k) :
    (polySeq a f).val t = eval (fun i => ray (a i) t) f := by
  change atTime t (polySeq a f) = _
  induction f using MvPolynomial.induction_on with
  | C c => rw [polySeq,eval₂Hom_C,eval_C]; rfl
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,hf,eval_X]
    congr 1
    simp only [polySeq,coe_eval₂Hom,eval₂_X,Function.comp_apply]
    rfl

lemma monomial_at (a : Fin k → ℝ) (t : ℕ) (v : Fin k →₀ ℕ) (b : ℂ) :
    (polySeq a (monomial v b)).val t = b * ray (rate a v) t := by
  rw [poly_at,eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  unfold ray rate
  rw [Finset.sum_mul,Real.exp_sum,Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_assoc,Real.exp_nat_mul,Complex.ofReal_pow]

lemma normalized {a : Fin k → ℝ} (ha : LinearIndependent ℤ a)
    {f : Poly k} (hf : f ≠ 0) :
    ∃ r : ℝ, ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun t => (polySeq a f).val t * ray (-r) t) atTop (𝓝 c) := by
  classical
  obtain ⟨m,hm,hmax⟩ := f.support.exists_max_image (rate a) (support_nonempty.mpr hf)
  refine ⟨rate a m, MvPolynomial.coeff m f,mem_support_iff.mp hm,?_⟩
  let F (v : Fin k →₀ ℕ) (t : ℕ) := MvPolynomial.coeff v f * ray (rate a v - rate a m) t
  have ht (v) (hv : v ∈ f.support) :
      Tendsto (F v) atTop (𝓝 (if v = m then MvPolynomial.coeff m f else 0)) := by
    by_cases hvm : v = m
    · subst v
      simp [F,ray]
    have hlt := lt_of_le_of_ne (hmax v hv) ((rate_injective ha).ne hvm)
    have hneg := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
      (sub_neg.mpr hlt)
    have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp hneg)
    simpa [F,ray,Function.comp_def,hvm] using hh.const_mul (MvPolynomial.coeff v f)
  have hsum := tendsto_finsetSum f.support ht
  rw [sum_ite_eq',if_pos hm] at hsum
  refine hsum.congr' (Eventually.of_forall fun t => ?_)
  have he := congrArg (fun p => atTime t (polySeq a p)) (MvPolynomial.as_sum f)
  simp only [map_sum] at he
  change ∑ i ∈ f.support, F i t = atTime t (polySeq a f) * ray _ t
  rw [he,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  change F i t = (polySeq a _).val t * _
  unfold F
  rw [monomial_at,mul_assoc]
  simp [ray,sub_mul,Real.exp_sub,Real.exp_neg,div_eq_mul_inv]

theorem poly_unit {a : Fin k → ℝ} (ha : LinearIndependent ℤ a)
    {f : Poly k} (hf : f ≠ 0) : IsUnit (quotient (polySeq a f)) := by
  obtain ⟨r,c,hc,ht⟩ := normalized ha hf
  let b (t : ℕ) := ((polySeq a f).val t * ray (-r) t)⁻¹
  have hb : Moderate b := by
    let K := ‖c⁻¹‖+1
    have hK : 0 < K := by unfold K; positivity
    refine ⟨K,hK.le,?_⟩
    filter_upwards [(ht.inv₀ hc).norm.eventually (gt_mem_nhds (lt_add_one _)),
      eventually_ge_atTop 1] with t h1 h2
    have h3 : ‖b t‖ < K := h1
    exact h3.le.trans (by nlinarith [add_one_le_exp (K*t),show (1:ℝ) ≤ t by exact_mod_cast h2])
  let g : B := ⟨b,hb⟩
  apply isUnit_iff_exists_inv.mpr
  refine ⟨quotient (point (-r)*g),?_⟩
  rw [← map_mul,← map_one quotient,agree]
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds hc)] with t ht'
  change (polySeq a f).val t * (ray (-r) t * b t) = 1
  rw [← mul_assoc]
  exact mul_inv_cancel₀ ht'

end Flatness.Local.Seq
