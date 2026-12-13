import CConvexGromov.Foundations.RealStructure
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Sobolev norms on `ℝ²ⁿ = ℂⁿ`, forms with `L²` coefficients, restriction norms

Paper, (1.2) and (1.5):
* `‖f‖²_{H^{s,-b}} = ∫ (1+|ξ|²)^s [log(e+|ξ|)]^{-2b} |f̂(ξ)|² dξ`, with the unitary Fourier
 transform. Mathlib's `𝓕` on `L²` is unitary with the kernel `e^{-2πi⟨x,ξ⟩}`; changing the
 frequency scale changes these norms by bounded factors only, so every estimate of the
 form "≤ C·…" is unaffected.
* `H^s(D)` is the space of restrictions, with the quotient norm.

Representation of forms: a `(0,q)`-form on `D` with `L²` coefficients is stored as an
`L²(ℂⁿ)` coefficient family indexed by increasing multi-indices `I` (`|I| = q`) that
vanishes a.e. outside `D` (`SupportedIn D`). With this convention the zero extension `E₀u`
is `u` itself, and `‖E₀u‖_{H^{s,-b}}` is `sobolevNormSq s b u`.
-/

namespace CConvexGromov

open MeasureTheory FourierTransform
open scoped ENNReal

variable {n : ℕ}

/-- Square-integrable functions on `ℂⁿ`. -/
abbrev L2Fn (n : ℕ) : Type := Lp (α := Cn n) ℂ 2

/-- Increasing multi-indices of length `q` in `{0, …, n-1}`. -/
abbrev MultiIdx (n q : ℕ) := {I : Finset (Fin n) // I.card = q}

/-- `(0,q)`-forms with `L²(ℂⁿ)` coefficients; the norm is `(∑'_I ‖u_I‖²)^{1/2}`. -/
abbrev L2Form (n q : ℕ) : Type := PiLp 2 (fun _ : MultiIdx n q => L2Fn n)

/-- All coefficients of `u` vanish a.e. outside `D`. -/
def SupportedIn (D : Set (Cn n)) {q : ℕ} (u : L2Form n q) : Prop :=
  ∀ I, ((u.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ] 0

/-- The weight `(1+|ξ|²)^s [log(e+|ξ|)]^{-2b}`. -/
noncomputable def sobolevWeight (s b : ℝ) (ξ : Cn n) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ s / (Real.log (Real.exp 1 + ‖ξ‖)) ^ (2 * b)

/-- `‖f‖²_{H^{s,-b}(ℝ²ⁿ)}` of an `L²` function (possibly `∞`). -/
noncomputable def sobolevNormSqFn (s b : ℝ) (f : L2Fn n) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (sobolevWeight s b ξ) * ‖((𝓕 f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2

/-- `[def:sobolev]` `‖u‖²_{H^{s,-b}(ℝ²ⁿ)}` of a form, coefficientwise. For a form supported
in `D` this is `‖E₀u‖²_{H^{s,-b}}`. -/
noncomputable def sobolevNormSq {q : ℕ} (s b : ℝ) (u : L2Form n q) : ℝ≥0∞ :=
  ∑ I, sobolevNormSqFn s b (u.ofLp I)

/-- The restriction norm `‖u‖²_{H^s(D)}`: the infimum of `‖U‖²_{H^s}` over forms `U` that
agree with `u` a.e. on `D`. -/
noncomputable def restrSobolevNormSq (D : Set (Cn n)) {q : ℕ} (s : ℝ) (u : L2Form n q) : ℝ≥0∞ :=
  ⨅ (U : L2Form n q) (_ : ∀ I, ((U.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D] ((u.ofLp I : L2Fn n) : Cn n → ℂ)),
    sobolevNormSq s 0 U

/-- The Gagliardo difference integral `∬ ‖f(x+h) - f(x)‖² ‖h‖^{-(2n+2s)} dx dh` on `ℂⁿ = ℝ²ⁿ`
(blueprint, Theorem `cite:gagliardo`). -/
noncomputable def gagliardoSeminormSqFn (s : ℝ) (f : L2Fn n) : ℝ≥0∞ :=
  ∫⁻ h : Cn n, ∫⁻ x : Cn n,
    ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
      ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))

/-- The Gagliardo seminorm squared of a `(0,q)`-form, coefficientwise. -/
noncomputable def gagliardoSeminormSq {q : ℕ} (s : ℝ) (u : L2Form n q) : ℝ≥0∞ :=
  ∑ I, gagliardoSeminormSqFn s (u.ofLp I)

/-- The logarithmic Gagliardo kernel `κ_{s,b}(y) = ‖y‖^{-2n-2s} ℓ(‖y‖)^{-2b}` for
`0 < ‖y‖ < 1` and `0` otherwise (paper, §10, Lemma 10.1). -/
noncomputable def logGagliardoKernel (n : ℕ) (s b : ℝ) (y : Cn n) : ℝ :=
  if 0 < ‖y‖ ∧ ‖y‖ < 1 then ‖y‖ ^ (-(2 * (n : ℝ) + 2 * s)) * ell ‖y‖ ^ (-2 * b) else 0

/-- The logarithmic Gagliardo difference integral of an `L²` function (paper, (10.1)). -/
noncomputable def logGagliardoSeminormSqFn (s b : ℝ) (f : L2Fn n) : ℝ≥0∞ :=
  ∫⁻ y : Cn n, ∫⁻ x : Cn n,
    ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
      ENNReal.ofReal (logGagliardoKernel n s b y)

/-- The logarithmic Gagliardo seminorm squared of a `(0,q)`-form, coefficientwise. -/
noncomputable def logGagliardoSeminormSq {q : ℕ} (s b : ℝ) (u : L2Form n q) : ℝ≥0∞ :=
  ∑ I, logGagliardoSeminormSqFn s b (u.ofLp I)

end CConvexGromov
