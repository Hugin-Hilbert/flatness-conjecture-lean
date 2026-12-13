import Flatness.Exterior

/-! Add an integral vector to the requested exponent so that the weight
extends as a plurisubharmonic function across each coordinate hyperplane.
Dividing the holomorphic solution by the corresponding monomial restores
the original integrand away from the hyperplanes. -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {x : Point n} {ψ : Weight n} {ε R : ℝ}

def PositiveExterior (n : ℕ) : Prop :=
  ∀ {x : Point n} {ψ : Weight n}, OnTorus x → LogForm ψ → IsolatedFailure x ψ →
    ∀ a : V n, 0 ≤ a → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ H : Point n → ℂ, Differentiable ℂ H ∧ H x = 1 ∧
      ∃ R : ℝ, 0 < R ∧ (∀ z, ‖z-x‖ ≤ R → OnTorus z) ∧
        (∫⁻ z in {z | R ≤ ‖z-x‖},
          ENNReal.ofReal (‖H z‖^2 * (1 + ∑ i, ‖z i‖^2)^(-ε)) *
          ENNReal.ofReal (exp (-2 * (ψ z + pairing a (logModuli z))))) < ⊤

namespace Exterior

def monoFactor (k : Fin n → ℕ) (z : Point n) : ℂ := ∏ i, z i ^ k i

lemma monoFactor_ne (k : Fin n → ℕ) {z : Point n} (hz : OnTorus z) : monoFactor k z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i)

lemma log_factor (k : Fin n → ℕ) {z : Point n} (hz : OnTorus z) :
    log ‖monoFactor k z‖ = pairing (fun i => k i) (logModuli z) := by
  rw [monoFactor,norm_prod,Real.log_prod (fun i _ =>
    norm_ne_zero_iff.mpr (pow_ne_zero _ (hz i)))]
  exact Finset.sum_congr rfl fun i _ => by rw [norm_pow,Real.log_pow]; rfl

lemma ae_onTorus (n : ℕ) : ∀ᵐ z ∂(volume : Measure (Point n)), OnTorus z := by
  unfold OnTorus
  rw [ae_all_iff]
  intro i
  simpa using nullLoci n (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)

lemma unshift (F : Point n → ℂ) (b : V n) (k : Fin n → ℕ)
    {z : Point n} (hz : OnTorus z) :
    exteriorDensity (fun u => F u / monoFactor k u) ψ b ε z =
      ENNReal.ofReal (‖F z‖^2 * (1 + ∑ i, ‖z i‖^2)^(-ε)) *
        ENNReal.ofReal (exp (-2 * (ψ z +
          pairing (b + 1 + (fun i => (k i : ℝ))) (logModuli z)))) := by
  have hp : 0 < 1 + ∑ i, ‖z i‖^2 := by positivity
  have hx : 0 < ‖monoFactor k z‖ := norm_pos_iff.mpr (monoFactor_ne k hz)
  rw [exteriorDensity, norm_div,div_pow,pairing_add (b+1),← log_factor k hz,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    show -2 * (ψ z + (pairing (b+1) (logModuli z) + log ‖monoFactor k z‖)) =
      -2 * (ψ z + pairing (b+1) (logModuli z)) + -(log ‖monoFactor k z‖ + log ‖monoFactor k z‖)
      by ring, exp_add _ (-(_ + _)), exp_neg, exp_add, exp_log hx]
  congr 1
  ring

end Exterior

theorem PositiveExterior.ordinary (p : PositiveExterior n) : ExteriorEstimate n := by
  intro x ψ hx hψ hi b ε he he'
  let k (i : Fin n) := ⌈-(b i + 1)⌉₊
  let a := b + 1 + fun i => (k i:ℝ)
  have ha : 0 ≤ a := by
    intro i
    change 0 ≤ b i + 1 + k i
    linarith only [show -(b i + 1) ≤ (k i:ℝ) from Nat.le_ceil _]
  obtain ⟨F,hF,hFx,R,hR,hball,hfi⟩ := p hx hψ hi a ha ε he he'
  have hd : Differentiable ℂ (Exterior.monoFactor k) := by
    unfold Exterior.monoFactor
    fun_prop
  refine ⟨fun z => F z / Exterior.monoFactor k z,
    fun z hz => by
      simp only [div_eq_mul_inv]
      exact (hF z).mul ((hd z).inv (Exterior.monoFactor_ne k hz)),
    div_ne_zero (by rw [hFx]; norm_num) (Exterior.monoFactor_ne k hx),R,hR,hball,?_⟩
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hfi
  filter_upwards [ae_restrict_of_ae (Exterior.ae_onTorus n)] with z hz
  exact Exterior.unshift F b k hz

end Flatness.Local
