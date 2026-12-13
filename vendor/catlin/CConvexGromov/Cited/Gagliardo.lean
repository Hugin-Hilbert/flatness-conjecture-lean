import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Standard.Gagliardo

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov MeasureTheory
open scoped ENNReal

/-- [cite:gagliardo] Di Nezza–Palatucci–Valdinoci (2012, Prop. 3.4) / Gagliardo (1957),
blueprint Theorem `cite:gagliardo`, now proved in `CConvexGromov.Standard.Gagliardo`
with zero custom axioms: for `n ≥ 1` and `0 < s < 1`, there is `A > 0`
such that `∬ |f(x+h) - f(x)|² |h|^{-(2n+2s)} dx dh = A ∫ |ξ|^{2s} |f̂(ξ)|² dξ` for all `f ∈ L²(ℂⁿ)`. -/
theorem gagliardo_equiv_core {n : ℕ} (hn : 1 ≤ n) (s : ℝ) (hs : 0 < s ∧ s < 1) :
    ∃ A : ℝ, 0 < A ∧
      ∀ f : L2Fn n, gagliardoSeminormSqFn s f =
        ENNReal.ofReal A * ∫⁻ ξ : Cn n,
          ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
            ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 :=
  Standard.gagliardo_equiv_core hn s hs

/-- Full two-sided Gagliardo–Sobolev norm equivalence derived from `gagliardo_equiv_core`
and Plancherel (`gagliardo_equiv_of_core`). -/
theorem gagliardo_equiv {n : ℕ} (hn : 1 ≤ n) (s : ℝ) (hs : 0 < s ∧ s < 1) :
    ∃ A c₁ c₂ : ℝ, 0 < A ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ f : L2Fn n, gagliardoSeminormSqFn s f =
        ENNReal.ofReal A * ∫⁻ ξ : Cn n,
          ENNReal.ofReal (‖ξ‖ ^ (2 * s)) *
            ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) ∧
      (∀ f : L2Fn n,
        ENNReal.ofReal c₁ * sobolevNormSqFn s 0 f ≤
          ENNReal.ofReal (‖f‖ ^ 2) + gagliardoSeminormSqFn s f ∧
        ENNReal.ofReal (‖f‖ ^ 2) + gagliardoSeminormSqFn s f ≤
          ENNReal.ofReal c₂ * sobolevNormSqFn s 0 f) :=
  gagliardo_equiv_of_core s hs (gagliardo_equiv_core hn s hs)

end CConvexGromov.Cited
