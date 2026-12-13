import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.33 (K2.2(i),(iv), `lem:K2-chain`): chain rule, Leibniz, `Ď` on test functions

Lemma 18.27.33. `Ď_k = dbarY S k`, `div̄ = divbarY S`,
`δ̃ = deltaTildeY S`; Schwartz level `Ď^S_k = dbarYS S k`, `P^S_k = tanDbarS S.e k`,
`P̄^S_k = tanDzS S.e k`, `div̄_S = divbarYS S`, `δ̃_S = deltaTildeYS S`.
Clause (b) also states the Leibniz rule for `div̄` and `δ̃` (the vector/matrix forms used in 58, 60, 61),
clause (d) also the identities for `P̄^S_k`, `div̄_S`, `δ̃_S`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg
open scoped ContDiff SchwartzMap LineDeriv

variable {n : ℕ}

/-- `Ď_k` depends on `ψ` only through `fderiv ℝ ψ y`. -/
theorem k33_dbarY_eq (S : ShearData n) (k : Fin n) (ψ : Cn n → ℂ) (y : Cn n) :
    dbarY S k ψ y = (1 / 2 : ℂ) * (fderiv ℝ ψ y (tanPart S.e (EuclideanSpace.single k 1)) +
      Complex.I * fderiv ℝ ψ y (tanPart S.e (EuclideanSpace.single k Complex.I))) +
      S.coeffC k y * fderiv ℝ ψ y S.e := rfl

/-- Leibniz rule for `Ď_k`. -/
theorem k33_dbarY_mul (S : ShearData n) {θ ψ : Cn n → ℂ} (hθ : Differentiable ℝ θ)
    (hψ : Differentiable ℝ ψ) (k : Fin n) (y : Cn n) :
    dbarY S k (fun x => θ x * ψ x) y = θ y * dbarY S k ψ y + ψ y * dbarY S k θ y := by
  have h : ∀ v, fderiv ℝ (fun x => θ x * ψ x) y v =
      θ y * fderiv ℝ ψ y v + ψ y * fderiv ℝ θ y v := by
    intro v
    change fderiv ℝ (θ * ψ) y v = _
    rw [fderiv_mul (hθ y) (hψ y)]
    simp only [add_apply, smul_apply, smul_eq_mul]
  simp only [k33_dbarY_eq, h]
  ring

/-- Additivity of `Ď_k`. -/
theorem k33_dbarY_add (S : ShearData n) {ψ ψ' : Cn n → ℂ} (hψ : Differentiable ℝ ψ)
    (hψ' : Differentiable ℝ ψ') (k : Fin n) (y : Cn n) :
    dbarY S k (fun x => ψ x + ψ' x) y = dbarY S k ψ y + dbarY S k ψ' y := by
  have h : ∀ v, fderiv ℝ (fun x => ψ x + ψ' x) y v = fderiv ℝ ψ y v + fderiv ℝ ψ' y v := by
    intro v
    change fderiv ℝ (ψ + ψ') y v = _
    rw [fderiv_add (hψ y) (hψ' y)]
    rfl
  simp only [k33_dbarY_eq, h]
  ring

/-- Homogeneity of `Ď_k`. -/
theorem k33_dbarY_const_mul (S : ShearData n) (c : ℂ) {ψ : Cn n → ℂ} (hψ : Differentiable ℝ ψ)
    (k : Fin n) (y : Cn n) : dbarY S k (fun x => c * ψ x) y = c * dbarY S k ψ y := by
  have h : ∀ v, fderiv ℝ (fun x => c * ψ x) y v = c * fderiv ℝ ψ y v := by
    intro v
    rw [fderiv_const_mul (hψ y) c]
    simp only [smul_apply, smul_eq_mul]
  simp only [k33_dbarY_eq, h]
  ring

/-- Leibniz rule for `div̄`. -/
theorem k33_divbarY_mul (S : ShearData n) {θ : Cn n → ℂ} {Ψ : Fin n → Cn n → ℂ}
    (hθ : Differentiable ℝ θ) (hΨ : ∀ k, Differentiable ℝ (Ψ k)) (y : Cn n) :
    divbarY S (fun k x => θ x * Ψ k x) y =
      θ y * divbarY S Ψ y + ∑ k, Ψ k y * dbarY S k θ y := by
  unfold divbarY
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => k33_dbarY_mul S hθ (hΨ k) k y

/-- Leibniz rule for `δ̃`. -/
theorem k33_deltaTildeY_mul (S : ShearData n) {θ : Cn n → ℂ} {Θ : Fin n → Fin n → Cn n → ℂ}
    (hθ : Differentiable ℝ θ) (hΘ : ∀ j k, Differentiable ℝ (Θ j k)) (k : Fin n) (y : Cn n) :
    deltaTildeY S (fun j k x => θ x * Θ j k x) k y =
      θ y * deltaTildeY S Θ k y + ∑ j, Θ j k y * dbarY S j θ y := by
  unfold deltaTildeY
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => k33_dbarY_mul S hθ (hΘ j k) j y

/-- Clause (c): `Ď_kθ` of a test function. -/
theorem k33_dbarY_testFn (S : ShearData n) {θ : Cn n → ℂ} (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (k : Fin n) :
    ContDiff ℝ ∞ (dbarY S k θ) ∧ HasCompactSupport (dbarY S k θ) ∧
      tsupport (dbarY S k θ) ⊆ tsupport θ ∧ IsTanCoeff S.e (dbarY S k θ) ∧
      IsTanCoeff S.e (fun y => star (dbarY S k θ y)) := by
  have hd : ∀ v, ContDiff ℝ ∞ (fun y => fderiv ℝ θ y v) := fun v =>
    (contDiff_infty_iff_fderiv.mp hθ).2.clm_apply contDiff_const
  have hsmooth : ContDiff ℝ ∞ (dbarY S k θ) := by
    have hcC : ContDiff ℝ ∞ (S.coeffC k) := S.k11_contDiff_coeffC k
    have : dbarY S k θ = fun y => (1 / 2 : ℂ) *
        (fderiv ℝ θ y (tanPart S.e (EuclideanSpace.single k 1)) +
          Complex.I * fderiv ℝ θ y (tanPart S.e (EuclideanSpace.single k Complex.I))) +
        S.coeffC k y * fderiv ℝ θ y S.e := funext fun y => k33_dbarY_eq S k θ y
    rw [this]
    exact (contDiff_const.mul ((hd _).add (contDiff_const.mul (hd _)))).add (hcC.mul (hd _))
  have hsupp : Function.support (dbarY S k θ) ⊆ tsupport θ := by
    intro y hy
    apply support_fderiv_subset (𝕜 := ℝ)
    intro h0
    apply hy
    simp [k33_dbarY_eq, h0]
  have hts : tsupport (dbarY S k θ) ⊆ tsupport θ :=
    closure_minimal hsupp (isClosed_tsupport θ)
  have hcs : HasCompactSupport (dbarY S k θ) := hc.mono' hsupp
  have htc : IsTanCoeff S.e (dbarY S k θ) := IsTanCoeff.of_hasCompactSupport S.e hsmooth hcs
  exact ⟨hsmooth, hcs, hts, htc, htc.star⟩

/-- Node 18.27.33: the sheared `∂̄`: chain rule, Leibniz rule, linearity, test functions, and the
Schwartz-level operators. -/
theorem lem_18_27_33 {n : ℕ} (S : ShearData n) :
    -- (a)
    (∀ U : Cn n → ℂ, Differentiable ℝ U → ∀ (k : Fin n) (x : Cn n),
      dbarPartial k (U ∘ S.shear) x = dbarY S k U (S.shear x)) ∧
    -- (b)
    ((∀ θ ψ : Cn n → ℂ, Differentiable ℝ θ → Differentiable ℝ ψ → ∀ (k : Fin n) (y : Cn n),
        dbarY S k (fun x => θ x * ψ x) y = θ y * dbarY S k ψ y + ψ y * dbarY S k θ y) ∧
      (∀ ψ ψ' : Cn n → ℂ, Differentiable ℝ ψ → Differentiable ℝ ψ' → ∀ (k : Fin n) (y : Cn n),
        dbarY S k (fun x => ψ x + ψ' x) y = dbarY S k ψ y + dbarY S k ψ' y) ∧
      (∀ (c : ℂ) (ψ : Cn n → ℂ), Differentiable ℝ ψ → ∀ (k : Fin n) (y : Cn n),
        dbarY S k (fun x => c * ψ x) y = c * dbarY S k ψ y) ∧
      (∀ (θ : Cn n → ℂ) (Ψ : Fin n → Cn n → ℂ), Differentiable ℝ θ →
        (∀ k, Differentiable ℝ (Ψ k)) → ∀ y : Cn n,
          divbarY S (fun k x => θ x * Ψ k x) y =
            θ y * divbarY S Ψ y + ∑ k, Ψ k y * dbarY S k θ y) ∧
      (∀ (θ : Cn n → ℂ) (Θ : Fin n → Fin n → Cn n → ℂ), Differentiable ℝ θ →
        (∀ j k, Differentiable ℝ (Θ j k)) → ∀ (k : Fin n) (y : Cn n),
          deltaTildeY S (fun j k x => θ x * Θ j k x) k y =
            θ y * deltaTildeY S Θ k y + ∑ j, Θ j k y * dbarY S j θ y)) ∧
    -- (c)
    (∀ θ : Cn n → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ → ∀ k : Fin n,
      ContDiff ℝ ∞ (dbarY S k θ) ∧ HasCompactSupport (dbarY S k θ) ∧
      tsupport (dbarY S k θ) ⊆ tsupport θ ∧ IsTanCoeff S.e (dbarY S k θ) ∧
      IsTanCoeff S.e (fun y => star (dbarY S k θ y))) ∧
    -- (d)
    ((∀ (ψ : 𝓢(Cn n, ℂ)) (k : Fin n), ⇑(dbarYS S k ψ) = dbarY S k ⇑ψ) ∧
      (∀ (ψ : 𝓢(Cn n, ℂ)) (k : Fin n), ⇑(tanDbarS S.e k ψ) = tanDbar S.e k ⇑ψ) ∧
      (∀ (ψ : 𝓢(Cn n, ℂ)) (k : Fin n), ⇑(tanDzS S.e k ψ) = tanDz S.e k ⇑ψ) ∧
      (∀ (ψ : 𝓢(Cn n, ℂ)) (y v : Cn n), fderiv ℝ (⇑ψ) y v = (∂_{v} ψ) y) ∧
      (∀ Ψ : Fin n → 𝓢(Cn n, ℂ), ⇑(divbarYS S Ψ) = divbarY S (fun k => ⇑(Ψ k))) ∧
      (∀ (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (k : Fin n),
        ⇑(deltaTildeYS S Θ k) = deltaTildeY S (fun i j => ⇑(Θ i j)) k)) := by
  refine ⟨fun U hU k x => k2d_dbarPartial_comp_shear S U hU k x,
    ⟨fun θ ψ hθ hψ k y => k33_dbarY_mul S hθ hψ k y,
      fun ψ ψ' hψ hψ' k y => k33_dbarY_add S hψ hψ' k y,
      fun c ψ hψ k y => k33_dbarY_const_mul S c hψ k y,
      fun θ Ψ hθ hΨ y => k33_divbarY_mul S hθ hΨ y,
      fun θ Θ hθ hΘ k y => k33_deltaTildeY_mul S hθ hΘ k y⟩,
    fun θ hθ hc k => k33_dbarY_testFn S hθ hc k,
    ⟨fun ψ k => k2d_coe_dbarYS S k ψ,
      fun ψ k => k2d_coe_tanDbarS S.e k ψ,
      fun ψ k => k2d_coe_tanDzS S.e k ψ,
      fun ψ y v => (SchwartzMap.lineDerivOp_apply_eq_fderiv v ψ y).symm,
      fun Ψ => k2d_coe_divbarYS S Ψ,
      fun Θ k => k2d_coe_deltaTildeYS S Θ k⟩⟩

end CConvexGromov.Paper
