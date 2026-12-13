-- Adapted for Lean 4.32.0. Retain the two Wirtinger/Laplacian sections used in W9.
import Mathlib
import Catlin.Core.Poly
import Catlin.Standard.Holomorphic.WirtingerChain

set_option autoImplicit false

open scoped ContDiff ComplexConjugate

namespace Catlin

/-! ### Isometric identification between `ℂ` and `Cn 1` -/

section Cn1Equiv

/-- Canonical embedding `ζ ↦ (ζ) ∈ Cn 1`. -/
abbrev cn1OfC (ζ : ℂ) : Cn 1 :=
  Cn.mk (fun _ => ζ)

@[simp] theorem cn1OfC_apply (ζ : ℂ) (j : Fin 1) : cn1OfC ζ j = ζ := rfl

@[simp] theorem cn1OfC_coord_zero (z : Cn 1) : cn1OfC (z 0) = z := by
  apply Cn.ext
  intro j
  rw [Subsingleton.elim j 0]

theorem cn1OfC_eq_smul_e (ζ : ℂ) : cn1OfC ζ = ζ • (Cn.e 0 : Cn 1) := by
  apply Cn.ext
  intro j
  rw [Subsingleton.elim j 0]
  simp [Cn.e]

@[simp] theorem cn1OfC_one : cn1OfC 1 = (Cn.e 0 : Cn 1) := by
  rw [cn1OfC_eq_smul_e, one_smul]

theorem cn1OfC_I : cn1OfC Complex.I = Complex.I • (Cn.e 0 : Cn 1) :=
  cn1OfC_eq_smul_e Complex.I

/-- `ℂ`-linear isometric equivalence `ℂ ≃ₗᵢ[ℂ] Cn 1`. -/
noncomputable def cn1LinearIsometryEquiv : ℂ ≃ₗᵢ[ℂ] Cn 1 where
  toFun := cn1OfC
  map_add' _ _ := by apply Cn.ext; intro _; simp
  map_smul' _ _ := by apply Cn.ext; intro _; simp
  invFun z := z 0
  left_inv _ := rfl
  right_inv := cn1OfC_coord_zero
  norm_map' ζ := by
    change ‖cn1OfC ζ‖ = ‖ζ‖
    rw [cn1OfC_eq_smul_e, norm_smul, PiLp.norm_single, norm_one, mul_one]

/-- `ℝ`-linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] Cn 1`. -/
noncomputable def cn1RealLinearIsometryEquiv : ℂ ≃ₗᵢ[ℝ] Cn 1 where
  toFun := cn1OfC
  map_add' _ _ := by apply Cn.ext; intro _; simp
  map_smul' _ _ := by apply Cn.ext; intro _; simp
  invFun z := z 0
  left_inv _ := rfl
  right_inv := cn1OfC_coord_zero
  norm_map' ζ := by
    change ‖cn1OfC ζ‖ = ‖ζ‖
    exact cn1LinearIsometryEquiv.norm_map' ζ

/-- Real orthonormal basis `![Cn.e 0, I • Cn.e 0]` of `Cn 1` transported from
`Complex.orthonormalBasisOneI`. -/
noncomputable def cn1OrthonormalBasis : OrthonormalBasis (Fin 2) ℝ (Cn 1) :=
  Complex.orthonormalBasisOneI.map cn1RealLinearIsometryEquiv

@[simp] theorem cn1OrthonormalBasis_zero :
    cn1OrthonormalBasis 0 = (Cn.e 0 : Cn 1) := by
  change cn1OfC (Complex.orthonormalBasisOneI 0) = Cn.e 0
  simp [cn1OfC_one]

@[simp] theorem cn1OrthonormalBasis_one :
    cn1OrthonormalBasis 1 = Complex.I • (Cn.e 0 : Cn 1) := by
  change cn1OfC (Complex.orthonormalBasisOneI 1) = Complex.I • Cn.e 0
  simp [cn1OfC_I]

@[simp] theorem Poly.toFn_cn1OfC (p : Poly (Fin 1)) (ζ : ℂ) :
    Poly.toFn p (cn1OfC ζ) = Poly.zeval p (fun _ => ζ) := rfl

theorem Poly.zeval_coord_zero (p : Poly (Fin 1)) (z : Cn 1) :
    Poly.zeval p (fun _ : Fin 1 => z 0) = Poly.toFn p z := by
  rw [← Poly.toFn_cn1OfC, cn1OfC_coord_zero]

end Cn1Equiv

/-! ### Real Laplacian `Δ` versus Wirtinger `4 ∂_ζ ∂_{ζ̄}` -/

section LaplacianWirtinger

private theorem fderiv_fderiv_apply_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (a b : E) :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y a) x ∧
      fderiv ℝ (fun y => fderiv ℝ f y a) x b = fderiv ℝ (fderiv ℝ f) x b a := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun y => fderiv ℝ f y a)
      ((ContinuousLinearMap.apply ℝ ℂ a).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp x hf1.hasFDerivAt
  exact ⟨hd.differentiableAt, congrArg (fun L : E →L[ℝ] ℂ => L b) hd.fderiv⟩

/-- Directional identity `4 ∂_v ∂̄_v f(x) = D²f(x)(v, v) + D²f(x)(i • v, i • v)` for any `C²`
function `f : E → ℂ` on a complex normed space `E`. -/
theorem four_mul_dzDir_dzbarDir_eq_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    4 * dzDir v (dzbarDir v f) x =
      iteratedFDeriv ℝ 2 f x ![v, v] +
        iteratedFDeriv ℝ 2 f x ![Complex.I • v, Complex.I • v] := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hexp : ∀ b : E, fderiv ℝ (dzbarDir v f) x b =
      (1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ f) x b v +
        Complex.I * fderiv ℝ (fderiv ℝ f) x b (Complex.I • v)) := by
    intro b
    have h1 := (fderiv_fderiv_apply_aux hf v b).1.hasFDerivAt
    have h2 := ((fderiv_fderiv_apply_aux hf (Complex.I • v) b).1.hasFDerivAt).const_mul Complex.I
    have h3 := (h1.add h2).const_mul (1 / 2 : ℂ)
    have hval : fderiv ℝ (dzbarDir v f) x b =
        (1 / 2 : ℂ) * (fderiv ℝ (fun y => fderiv ℝ f y v) x b +
          Complex.I * fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • v)) x b) :=
      congrArg (fun L : E →L[ℝ] ℂ => L b) h3.fderiv
    rw [hval, (fderiv_fderiv_apply_aux hf v b).2,
      (fderiv_fderiv_apply_aux hf (Complex.I • v) b).2]
  have hi1 : iteratedFDeriv ℝ 2 f x ![v, v] = fderiv ℝ (fderiv ℝ f) x v v := by
    simp [iteratedFDeriv_two_apply]
  have hi2 : iteratedFDeriv ℝ 2 f x ![Complex.I • v, Complex.I • v] =
      fderiv ℝ (fderiv ℝ f) x (Complex.I • v) (Complex.I • v) := by
    simp [iteratedFDeriv_two_apply]
  rw [hi1, hi2, dzDir, hexp v, hexp (Complex.I • v), hsymm.eq (Complex.I • v) v]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- On `ℂ`, `Δ f(ζ) = 4 ∂_ζ ∂_{ζ̄} f(ζ)` for any `C²` function `f : ℂ → ℂ`. -/
theorem laplacian_complex_eq_four_mul_dzDir_dzbarDir {f : ℂ → ℂ} {ζ : ℂ}
    (hf : ContDiffAt ℝ 2 f ζ) :
    Laplacian.laplacian f ζ = 4 * dzDir (1 : ℂ) (dzbarDir (1 : ℂ) f) ζ := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane f) ζ
  have hw := four_mul_dzDir_dzbarDir_eq_iteratedFDeriv hf (1 : ℂ)
  simp only [smul_eq_mul, mul_one] at hw
  exact hlap.trans hw.symm

/-- On `ℂ`, `(Δ g(ζ) : ℂ) = 4 ∂_ζ ∂_{ζ̄} (cplx g)(ζ)` for any real `C²` function `g : ℂ → ℝ`. -/
theorem laplacian_complex_real_eq_four_mul_dzDir_dzbarDir {g : ℂ → ℝ} {ζ : ℂ}
    (hg : ContDiffAt ℝ 2 g ζ) :
    (Laplacian.laplacian g ζ : ℂ) = 4 * dzDir (1 : ℂ) (dzbarDir (1 : ℂ) (cplx g)) ζ := by
  have hcplx : ContDiffAt ℝ 2 (cplx g) ζ := Complex.ofRealCLM.contDiff.contDiffAt.comp ζ hg
  have hclm := hg.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  change Laplacian.laplacian (cplx g) ζ = (Laplacian.laplacian g ζ : ℂ) at hclm
  rw [← hclm, laplacian_complex_eq_four_mul_dzDir_dzbarDir hcplx]

/-- On `Cn 1`, `Δ f(z) = 4 ∂_{z_0} ∂_{z̄_0} f(z)` for any `C²` function `f : Cn 1 → ℂ`. -/
theorem laplacian_cn1_eq_four_mul_dz_dzbar {f : Cn 1 → ℂ} {z : Cn 1}
    (hf : ContDiffAt ℝ 2 f z) :
    Laplacian.laplacian f z = 4 * dz 0 (dzbar 0 f) z := by
  have hlap := congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f cn1OrthonormalBasis) z
  simp only [Fin.sum_univ_two, cn1OrthonormalBasis_zero, cn1OrthonormalBasis_one] at hlap
  have hw := four_mul_dzDir_dzbarDir_eq_iteratedFDeriv hf (Cn.e 0)
  exact hlap.trans hw.symm

/-- On `Cn 1`, `(Δ g(z) : ℂ) = 4 ∂_{z_0} ∂_{z̄_0} (cplx g)(z)` for any real `C²` function
`g : Cn 1 → ℝ`. -/
theorem laplacian_cn1_real_eq_four_mul_dz_dzbar {g : Cn 1 → ℝ} {z : Cn 1}
    (hg : ContDiffAt ℝ 2 g z) :
    (Laplacian.laplacian g z : ℂ) = 4 * dz 0 (dzbar 0 (cplx g)) z := by
  have hcplx : ContDiffAt ℝ 2 (cplx g) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hg
  have hclm := hg.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  change Laplacian.laplacian (cplx g) z = (Laplacian.laplacian g z : ℂ) at hclm
  rw [← hclm, laplacian_cn1_eq_four_mul_dz_dzbar hcplx]

end LaplacianWirtinger

end Catlin
