import Flatness.Taylor
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Specialization in Section 5. Starting with actual points satisfying the
polynomial relations and their logarithmic growth, prove independence for
one common clearing of negative exponents. -/
noncomputable section
open MvPolynomial Filter Real
open scoped Topology Pointwise
namespace Flatness.Local
variable {n d : ℕ} {P : Ideal (Poly n)}

def dot (z : Z n) (ω : V n) := ∑ i, (z i : ℝ)*ω i

/-- A subsequence of points on the complex torus, before any choice of m. -/
structure LogPath (P : Ideal (Poly n)) where
  y : ℕ → Point n
  nonzero : ∀ t i, y t i ≠ 0
  relations : ∀ t f, f ∈ P → eval (y t) f = 0
  time : ℕ → ℝ
  large : Tendsto time atTop atTop
  ω : V n
  rates : ∀ i, Tendsto (fun t => log ‖y t i‖ / time t) atTop (𝓝 (ω i))

/-- Distinct images in the integer quotient have distinct growth rates. -/
structure Projection (P : Ideal (Poly n)) (d : ℕ) extends LogPath P where
  q : QuotientMap n d
  separates : ∀ z z', dot z ω = dot z' ω → q.q (grid z) = q.q (grid z')

def cleared (a z : Z n) : Poly n :=
  ∏ i, X i ^ (z i + a i).toNat

lemma eval_cleared (a z : Z n) (x : Point n) :
    eval x (cleared a z) = ∏ i, (x i) ^ (z i + a i).toNat := by
  simp [cleared]

lemma LogPath.nonzero_monomial (p : LogPath P) (a z : Z n) (t : ℕ) :
    eval (p.y t) (cleared a z) ≠ 0 := by
  rw [eval_cleared]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (p.nonzero t i)

lemma LogPath.monomial_rate (p : LogPath P) {a z : Z n} (ha : 0 ≤ z + a) :
    Tendsto (fun t => log ‖eval (p.y t) (cleared a z)‖ / p.time t) atTop
      (𝓝 (dot z p.ω + dot a p.ω)) := by
  have h := tendsto_finsetSum Finset.univ
    (fun i _ => (p.rates i).const_mul ((z i + a i : ℤ) : ℝ))
  have he : ∑ i, ((z i + a i : ℤ) : ℝ) * p.ω i = dot z p.ω + dot a p.ω := by
    simp only [dot, Int.cast_add,add_mul,Finset.sum_add_distrib]
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [eval_cleared,norm_prod, Real.log_prod (fun i _ =>
    norm_ne_zero_iff.mpr (pow_ne_zero _ (p.nonzero t i))),Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : 0 ≤ z i + a i := ha i
  rw [norm_pow,log_pow, ← Int.cast_natCast, Int.toNat_of_nonneg hi, mul_div_assoc]

lemma LogPath.ratio (p : LogPath P) {a z z' : Z n} (h : 0 ≤ z + a)
    (h' : 0 ≤ z' + a) (hlt : dot z p.ω < dot z' p.ω) :
    Tendsto (fun t => eval (p.y t) (cleared a z) / eval (p.y t) (cleared a z'))
      atTop (𝓝 0) := by
  have hlog := (p.monomial_rate h).sub (p.monomial_rate h')
  have hneg := sub_neg.mpr (add_lt_add_left hlt (dot a p.ω))
  have ht := p.large.atTop_mul_neg hneg hlog
  have hl := Real.tendsto_exp_atBot.comp ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hl.eventually (gt_mem_nhds hε), p.large.eventually (eventually_gt_atTop 0)]
    with t he htime
  rw [dist_zero_right,norm_div]
  simp only [Function.comp_apply] at he
  rw [← sub_div, mul_div_cancel₀ _ htime.ne', ← Real.log_div
    (norm_ne_zero_iff.mpr (p.nonzero_monomial a z t))
    (norm_ne_zero_iff.mpr (p.nonzero_monomial a z' t)),
    Real.exp_log (div_pos (norm_pos_iff.mpr (p.nonzero_monomial a z t))
      (norm_pos_iff.mpr (p.nonzero_monomial a z' t)))] at he
  exact he

def LogPath.evaluate (p : LogPath P) (t : ℕ) : (Poly n ⧸ P) →ₗ[ℂ] ℂ :=
  (Ideal.Quotient.liftₐ P (aeval (p.y t))
    (fun f hf => by rw [aeval_eq_eval]; exact p.relations t f hf)).toLinearMap

lemma LogPath.evaluate_mk (p : LogPath P) (t : ℕ) (f : Poly n) :
    p.evaluate t (Ideal.Quotient.mk P f) = eval (p.y t) f := by
  change aeval (p.y t) f = _
  rw [aeval_eq_eval]

theorem LogPath.independent (p : LogPath P) {ι : Type*} [Fintype ι]
    (z : ι → Z n) (a : Z n) (ha : ∀ i, 0 ≤ z i + a)
    (hd : Function.Injective fun i => dot (z i) p.ω) :
    LinearIndependent ℂ (fun i => Ideal.Quotient.mk P (cleared a (z i))) := by
  refine leading_independent _ _ hd p.evaluate ?_ ?_
  · intro i
    exact Eventually.of_forall fun t => by
      rw [p.evaluate_mk]
      exact p.nonzero_monomial _ _ _
  · intro i j hij
    simp_rw [p.evaluate_mk]
    exact p.ratio (ha i) (ha j) hij

end Flatness.Local
