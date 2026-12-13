import CConvexGromov.Standard.KohnNirenberg.K11Shear

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The shear chart, node 18.27.11
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal NNReal InnerProductSpace ContDiff

/-- `[lem:K-shear]` For shear data `(e, h)` the shear `Φ(x) = x - h(x) e` (`S.shear`, inverse
`y ↦ y + h(y) e`) is a `C^∞` diffeomorphism, bi-Lipschitz and Lebesgue-measure preserving;
`C_Φ w = w ∘ Φ⁻¹` (`S.push`) is unitary on `L²` with inverse `S.pull`. The fields
`X_v = ∂_v + (∂_v h) ∂_e` (`S.field v`) satisfy `X_v (U ∘ Φ) = (∂_v U) ∘ Φ` and are divergence
free; `∂̄_k (U ∘ Φ) = (P⁰_k U) ∘ Φ + c_k (∂_e U) ∘ Φ` with `P⁰_k = tanDbar e k` constant-coefficient
tangential and `c_k = c⁰_k - ∂̄_k h` (`S.coeffC k`) smooth, `e`-invariant, equal to the constant
`c⁰_k` for large `|x'|`, with `|c| ≥ 1/2`. For a graph chart, `Φ` maps `D ∩ B(p, r)` into the
half space `{⟨y - p, e⟩ < 0}` and `B(p, r) \ D` into its complement. -/
theorem lem_18_27_11 {n : ℕ} (S : ShearData n) :
    ContDiff ℝ ∞ (S.shear : Cn n → Cn n) ∧ ContDiff ℝ ∞ (S.shear.symm : Cn n → Cn n) ∧
    (∃ K : ℝ≥0, LipschitzWith K S.shear ∧ LipschitzWith K S.shear.symm) ∧
    MeasurePreserving S.shear volume volume ∧ MeasurePreserving S.shear.symm volume volume ∧
    (∀ v w : L2Fn n, ⟪S.push v, S.push w⟫_ℂ = ⟪v, w⟫_ℂ) ∧
    (∀ w : L2Fn n, S.pull (S.push w) = w) ∧ (∀ w : L2Fn n, S.push (S.pull w) = w) ∧
    (∀ x : Cn n, fderiv ℝ S.h x S.e = 0) ∧
    (∀ U : Cn n → ℂ, Differentiable ℝ U → ∀ v x : Cn n,
      S.field v (U ∘ S.shear) x = fderiv ℝ U (S.shear x) v) ∧
    (∀ (v : Cn n) (φ ψ : Cn n → ℂ), ContDiff ℝ 1 φ → HasCompactSupport φ → ContDiff ℝ 1 ψ →
      HasCompactSupport ψ → ∫ x, S.field v φ x * ψ x = -∫ x, φ x * S.field v ψ x) ∧
    (∀ U : Cn n → ℂ, Differentiable ℝ U → ∀ (k : Fin n) (x : Cn n),
      dbarPartial k (U ∘ S.shear) x =
        tanDbar S.e k U (S.shear x) + S.coeffC k x * fderiv ℝ U (S.shear x) S.e) ∧
    (∀ k : Fin n, ContDiff ℝ ∞ (S.coeffC k)) ∧
    (∀ (k : Fin n) (x : Cn n) (t : ℝ), S.coeffC k (x + t • S.e) = S.coeffC k x) ∧
    (∃ R : ℝ, ∀ (k : Fin n) (x : Cn n), R ≤ ‖tanPart S.e x‖ →
      S.coeffC k x = dbarNormalCoeff S.e k) ∧
    (∀ x : Cn n, (1 / 4 : ℝ) ≤ ∑ k, ‖S.coeffC k x‖ ^ 2) ∧
    (∀ (D : Set (Cn n)) (p : Cn n) (χ : GraphChart D p), χ.toShearData = S →
      ∀ x ∈ Metric.ball p χ.r, (x ∈ D ↔ inner ℝ (S.shear x - p) S.e < 0)) := by
  exact ⟨S.k11_contDiff_shear, S.k11_contDiff_shear_symm, S.k11_lipschitz,
    S.k11_measurePreserving_shear, S.k11_measurePreserving_shear_symm, S.k11_inner_push,
    S.k11_pull_push, S.k11_push_pull, S.k11_fderiv_h_e, S.k11_field_comp, S.k11_field_ibp,
    S.k11_dbar_comp, S.k11_contDiff_coeffC, S.k11_coeffC_add, S.k11_coeffC_far,
    S.k11_coeffC_sq_sum, fun D p χ hχ x hx => k11_graphChart_mem_iff S D p χ hχ x hx⟩

end CConvexGromov.Paper
