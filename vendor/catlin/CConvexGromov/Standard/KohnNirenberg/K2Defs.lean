import CConvexGromov.Standard.KohnNirenberg.K2Bridge
import CConvexGromov.Standard.KohnNirenberg.K2Smooth
import CConvexGromov.Standard.KohnNirenberg.K17Char

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Boundary Kohn–Nirenberg operator definitions

Core operator and pairing definitions for the boundary Kohn–Nirenberg estimate. Existing library objects are reused:
`k2Form0/1/2`, `k2Coeff2`, `singleIdx`, `S.coeffC`, `S.cNormSq`, `S.beta`, `S.bcoef`, `S.Ncoef`
(`N̄_{jk}` is `star (S.Ncoef j k x)`), `tanDbar`, `tanDz`, `tanBessel`, `tanBesselSchwartz`,
`tanCommutator`, `mulFn`, `mulForm`.

Conventions: `Φ = S.shear`, `e = S.e`, `Λ = tanBessel S.e s δ`, `Λ_S = tanBesselSchwartz e s δ`,
`M_a = mulFn a`, Schwartz multiplication `a • φ = SchwartzMap.smulLeftCLM ℂ a φ`,
`a_k = tanPart e (single k 1)`, `a'_k = tanPart e (single k I)`; `Σ_{j<k}` is written
`∑ j, ∑ k, if j < k then … else 0`.

Only definitions and `rfl` unfolding lemmas are here; the bridge lemmas are in `K2DefsAPI.lean`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap LineDeriv ComplexConjugate

variable {n : ℕ}

/-! ## §2.1 Sets and cut-offs -/

/-- `Ω := Φ '' D`. -/
def k2Omega (S : ShearData n) (D : Set (Cn n)) : Set (Cn n) := S.shear '' D

/-- `B̃ := Φ '' Metric.ball p r`. -/
def k2BallY (S : ShearData n) (p : Cn n) (r : ℝ) : Set (Cn n) := S.shear '' Metric.ball p r

/-- `H := slab e (Iio ⟨p,e⟩)` (`⟨p,e⟩ = inner ℝ p e`). -/
noncomputable def k2H (S : ShearData n) (p : Cn n) : Set (Cn n) := slab S.e (Set.Iio (inner ℝ p S.e))

/-- `H_η := slab e (Iic (⟨p,e⟩ − η))`. -/
noncomputable def k2Heta (S : ShearData n) (p : Cn n) (η : ℝ) : Set (Cn n) :=
  slab S.e (Set.Iic (inner ℝ p S.e - η))

/-- `χ̌ := χ ∘ Φ⁻¹`. -/
noncomputable def k2ChiY (S : ShearData n) (χ : Cn n → ℂ) : Cn n → ℂ := χ ∘ S.shear.symm

/-- `cutΩ w := mulFn (Ω.indicator 1) w`. -/
noncomputable def k2CutOmega (S : ShearData n) (D : Set (Cn n)) (w : L2Fn n) : L2Fn n :=
  mulFn ((k2Omega S D).indicator 1) w

/-- `cutΩ` componentwise on forms (`= mulForm (Ω.indicator 1)`). -/
noncomputable def k2CutOmegaForm (S : ShearData n) (D : Set (Cn n)) {q : ℕ} (u : L2Form n q) :
    L2Form n q :=
  mulForm ((k2Omega S D).indicator 1) u

@[simp] lemma k2d_cutOmegaForm_ofLp (S : ShearData n) (D : Set (Cn n)) {q : ℕ} (u : L2Form n q)
    (I : MultiIdx n q) : (k2CutOmegaForm S D u).ofLp I = k2CutOmega S D (u.ofLp I) := rfl

lemma k2d_chiY_apply (S : ShearData n) (χ : Cn n → ℂ) (y : Cn n) :
    k2ChiY S χ y = χ (S.shear.symm y) := rfl

/-! ## §2.2 The sheared `∂̄` and the coefficients -/

/-- `Ď_kψ = dbarY S k ψ y := tanDbar e k ψ y + S.coeffC k y * fderiv ℝ ψ y e`. -/
noncomputable def dbarY (S : ShearData n) (k : Fin n) (ψ : Cn n → ℂ) (y : Cn n) : ℂ :=
  tanDbar S.e k ψ y + S.coeffC k y * fderiv ℝ ψ y S.e

/-- `div̄ Ψ := Σ_k Ď_k ψ_k`. -/
noncomputable def divbarY (S : ShearData n) (Ψ : Fin n → Cn n → ℂ) (y : Cn n) : ℂ :=
  ∑ k, dbarY S k (Ψ k) y

/-- `(δ̃Θ)_k := Σ_j Ď_j Θ_{jk}`. -/
noncomputable def deltaTildeY (S : ShearData n) (Θ : Fin n → Fin n → Cn n → ℂ) (k : Fin n)
    (y : Cn n) : ℂ :=
  ∑ j, dbarY S j (Θ j k) y

namespace ShearData

variable (S : ShearData n)

/-- `ϱ := 1/|c|²`, written `(|c|² : ℂ)⁻¹`. -/
noncomputable def rho (x : Cn n) : ℂ := (S.cNormSq x : ℂ)⁻¹

/-- `m_{kj} := N̄_{kj} − [k = j]`. -/
noncomputable def mcoef (k j : Fin n) (x : Cn n) : ℂ :=
  star (S.Ncoef k j x) - if k = j then (1 : ℂ) else 0

/-- `(I−N)_{kj} := [k = j] − N_{kj}`. -/
noncomputable def IsubN (k j : Fin n) (x : Cn n) : ℂ :=
  (if k = j then (1 : ℂ) else 0) - S.Ncoef k j x

/-- `(I−N̄)_{kj} := [k = j] − N̄_{kj}` (`N̄_{kj} = star N_{kj}`). -/
noncomputable def IsubNbar (k j : Fin n) (x : Cn n) : ℂ :=
  (if k = j then (1 : ℂ) else 0) - star (S.Ncoef k j x)

/-! ## §2.3 Forms: push and pull -/

/-- `pushForm u := toLp (fun I ↦ S.push (u.ofLp I))`. -/
noncomputable def pushForm {q : ℕ} (u : L2Form n q) : L2Form n q :=
  WithLp.toLp 2 fun I => S.push (u.ofLp I)

/-- `pullForm u := toLp (fun I ↦ S.pull (u.ofLp I))`. -/
noncomputable def pullForm {q : ℕ} (u : L2Form n q) : L2Form n q :=
  WithLp.toLp 2 fun I => S.pull (u.ofLp I)

end ShearData

@[simp] lemma k2d_pushForm_ofLp (S : ShearData n) {q : ℕ} (u : L2Form n q) (I : MultiIdx n q) :
    (S.pushForm u).ofLp I = S.push (u.ofLp I) := rfl

@[simp] lemma k2d_pullForm_ofLp (S : ShearData n) {q : ℕ} (u : L2Form n q) (I : MultiIdx n q) :
    (S.pullForm u).ofLp I = S.pull (u.ofLp I) := rfl

/-! ## §2.3 Norms and pairings -/

/-- `tanNormSqForm e s u := Σ_I tanNormSq e s (u.ofLp I)`. -/
noncomputable def tanNormSqForm (e : Cn n) (s : ℝ) {q : ℕ} (u : L2Form n q) : ℝ≥0∞ :=
  ∑ I, tanNormSq e s (u.ofLp I)

/-- `pair1 z Ψ := Σ_k (∫ z_k ψ_k)` (bilinear). -/
noncomputable def pair1 (z : L2Form n 1) (Ψ : Fin n → Cn n → ℂ) : ℂ :=
  ∑ k, (∫ x, ((z.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * Ψ k x)

/-- `pair2 ζ Θ := Σ_{j<k} (∫ ζ_{jk} Θ_{jk})`, with the
`j < k` sum convention for 2-form pairings, so that `k2b_isDbar_one_iff_testForm_lt` and
`k2b_sum_lt_integral_k2Form2` apply literally. -/
noncomputable def pair2 (ζ : L2Form n 2) (Θ : Fin n → Fin n → Cn n → ℂ) : ℂ :=
  ∑ j, ∑ k, if j < k then (∫ x, ((k2Coeff2 ζ j k : L2Fn n) : Cn n → ℂ) x * Θ j k x) else 0

/-! ## §2.4 Pointwise operations on `L²` vectors and 2-forms (`M_a = mulFn a`) -/

/-- `a·z := Σ_k M_{a_k} z_k`. -/
noncomputable def k2DotL2 (a : Fin n → Cn n → ℂ) (z : L2Form n 1) : L2Fn n :=
  ∑ k, mulFn (a k) (z.ofLp (singleIdx k))

/-- `a w := vec1 (k ↦ M_{a_k} w)`. -/
noncomputable def k2SmulL2 (a : Fin n → Cn n → ℂ) (w : L2Fn n) : L2Form n 1 :=
  k2Form1 fun k => mulFn (a k) w

/-- `A z := vec1 (k ↦ Σ_l M_{A_{kl}} z_l)`. -/
noncomputable def k2MatL2 (A : Fin n → Fin n → Cn n → ℂ) (z : L2Form n 1) : L2Form n 1 :=
  k2Form1 fun k => ∑ l, mulFn (A k l) (z.ofLp (singleIdx l))

/-- `a ∧ z := form2 (j k ↦ M_{a_j} z_k − M_{a_k} z_j)`. -/
noncomputable def k2WedgeL2 (a : Fin n → Cn n → ℂ) (z : L2Form n 1) : L2Form n 2 :=
  k2Form2 fun j k => mulFn (a j) (z.ofLp (singleIdx k)) - mulFn (a k) (z.ofLp (singleIdx j))

/-- `a ⌟ ζ := vec1 (k ↦ Σ_j M_{a_j} ζ_{jk})`. -/
noncomputable def k2ContrL2 (a : Fin n → Cn n → ℂ) (ζ : L2Form n 2) : L2Form n 1 :=
  k2Form1 fun k => ∑ j, mulFn (a j) (k2Coeff2 ζ j k)

/-- `Λz := vec1 (k ↦ Λ z_k)`. -/
noncomputable def k2LamVec (e : Cn n) (s δ : ℝ) (z : L2Form n 1) : L2Form n 1 :=
  k2Form1 fun k => tanBessel e s δ (z.ofLp (singleIdx k))

/-- `Λζ := form2 (j k ↦ Λ ζ_{jk})`. -/
noncomputable def k2LamForm2 (e : Cn n) (s δ : ℝ) (ζ : L2Form n 2) : L2Form n 2 :=
  k2Form2 fun j k => tanBessel e s δ (k2Coeff2 ζ j k)

/-- `(Ďθ)w := vec1 (k ↦ M_{Ď_kθ} w)`. -/
noncomputable def k2DbarYSmul (S : ShearData n) (θ : Cn n → ℂ) (w : L2Fn n) : L2Form n 1 :=
  k2SmulL2 (fun k => dbarY S k θ) w

/-- `(Ďθ)^*·z := Σ_k M_{conj ∘ Ď_kθ} z_k`. -/
noncomputable def k2DbarYStarDot (S : ShearData n) (θ : Cn n → ℂ) (z : L2Form n 1) : L2Fn n :=
  k2DotL2 (fun k y => star (dbarY S k θ y)) z

/-- `(Ďθ)∧z`. -/
noncomputable def k2DbarYWedge (S : ShearData n) (θ : Cn n → ℂ) (z : L2Form n 1) : L2Form n 2 :=
  k2WedgeL2 (fun k => dbarY S k θ) z

/-! ## §2.5 The operators `T̃`, `T̃^*` as continuous linear maps

`mulFn` is not linear in general (junk branch), so the continuous linear maps are built from the
operator `mulLinf a` (multiplication by an `L^∞` function, a CLM for every `a`); for bounded
continuous `a`, `mulLinf a = mulFn a` (`k17_mulFn_eq_mulLinf`), and `K2DefsAPI` proves that
`k2Ttilde`, `k2TtildeStar` are given by the formulas of v2 lines 183–184 with `mulFn`
(`k2d_Ttilde_apply`, `k2d_TtildeStar_apply`). -/

/-- The coordinate `z ↦ z_k` of a 1-form, as a CLM. -/
noncomputable def k2CoordCLM (k : Fin n) : L2Form n 1 →L[ℂ] L2Fn n :=
  PiLp.proj 2 (fun _ : MultiIdx n 1 => L2Fn n) (singleIdx k)

/-- `vec1 = k2Form1` as a CLM. -/
noncomputable def k2Form1CLM : (Fin n → L2Fn n) →L[ℂ] L2Form n 1 :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : MultiIdx n 1 => L2Fn n)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun I => ContinuousLinearMap.proj (k2Idx1Equiv I)

/-- CLM version of `k2DotL2` (`a·z`), with `mulLinf` in place of `mulFn`. -/
noncomputable def k2DotCLM (a : Fin n → Cn n → ℂ) : L2Form n 1 →L[ℂ] L2Fn n :=
  ∑ k, mulLinf (a k) ∘L k2CoordCLM k

/-- CLM version of `k2SmulL2` (`a w`). -/
noncomputable def k2SmulCLM (a : Fin n → Cn n → ℂ) : L2Fn n →L[ℂ] L2Form n 1 :=
  k2Form1CLM ∘L ContinuousLinearMap.pi fun k => mulLinf (a k)

/-- CLM version of `k2MatL2` (`A z`). -/
noncomputable def k2MatCLM (A : Fin n → Fin n → Cn n → ℂ) : L2Form n 1 →L[ℂ] L2Form n 1 :=
  k2Form1CLM ∘L ContinuousLinearMap.pi fun k => ∑ l, mulLinf (A k l) ∘L k2CoordCLM l

/-- CLM version of `k2LamVec` (`Λz`). -/
noncomputable def k2LamVecCLM (e : Cn n) (s δ : ℝ) : L2Form n 1 →L[ℂ] L2Form n 1 :=
  k2Form1CLM ∘L ContinuousLinearMap.pi fun k => tanBessel e s δ ∘L k2CoordCLM k

/-- `(T̃ z)_k := Σ_j M_{(I−N)_{kj}} Λ(Σ_l M_{(I−N)_{jl}} z_l) + M_{β_k} Λ(Σ_l M_{conj c_l} z_l)`,
i.e. `T̃ = (I−N)Λ(I−N) + βΛ(c^*·)`; `Λ = tanBessel S.e s δ`. -/
noncomputable def k2Ttilde (S : ShearData n) (s δ : ℝ) : L2Form n 1 →L[ℂ] L2Form n 1 :=
  k2MatCLM S.IsubN ∘L k2LamVecCLM S.e s δ ∘L k2MatCLM S.IsubN +
    k2SmulCLM S.beta ∘L tanBessel S.e s δ ∘L k2DotCLM (fun l x => star (S.coeffC l x))

/-- `(T̃^* F)_k := Σ_j M_{(I−N)_{kj}} Λ(Σ_l M_{(I−N)_{jl}} F_l) + M_{c_k} Λ(Σ_l M_{b_l} F_l)`,
i.e. `T̃^* = (I−N)Λ(I−N) + cΛ(b·)`. -/
noncomputable def k2TtildeStar (S : ShearData n) (s δ : ℝ) : L2Form n 1 →L[ℂ] L2Form n 1 :=
  k2MatCLM S.IsubN ∘L k2LamVecCLM S.e s δ ∘L k2MatCLM S.IsubN +
    k2SmulCLM S.coeffC ∘L tanBessel S.e s δ ∘L k2DotCLM S.bcoef

@[simp] lemma k2d_coordCLM_apply (k : Fin n) (z : L2Form n 1) :
    k2CoordCLM k z = z.ofLp (singleIdx k) := rfl

@[simp] lemma k2d_form1CLM_apply (F : Fin n → L2Fn n) : k2Form1CLM F = k2Form1 F := rfl

/-! ## §2.6 The first-order commutators -/

/-- `weakDeriv v f := if h : ∃ G, IsWeakDeriv v f G then h.choose else 0`. -/
noncomputable def weakDeriv (v : Cn n) (f : L2Fn n) : L2Fn n :=
  open Classical in if h : ∃ G, IsWeakDeriv v f G then h.choose else 0

/-- `K'_{a,v} w := weakDeriv v (tanCommutator e s δ a w)`. -/
noncomputable def k2KPrime (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (v : Cn n) (w : L2Fn n) :
    L2Fn n :=
  weakDeriv v (tanCommutator e s δ a w)

/-- `K_{a,v} := K'_{a,v} − tanCommutator e s δ (∂_v a)`,
`∂_v a = fun y ↦ fderiv ℝ a y v` (line 155). -/
noncomputable def k2K (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (v : Cn n) (w : L2Fn n) : L2Fn n :=
  k2KPrime e s δ a v w - tanCommutator e s δ (fun y => fderiv ℝ a y v) w

/-- `K'_{a,P_k} := ½K'_{a,a_k} + (i/2)K'_{a,a'_k}`. -/
noncomputable def k2KPrimeP (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (k : Fin n) (w : L2Fn n) :
    L2Fn n :=
  (1 / 2 : ℂ) • k2KPrime e s δ a (tanPart e (EuclideanSpace.single k 1)) w +
    (Complex.I / 2) • k2KPrime e s δ a (tanPart e (EuclideanSpace.single k Complex.I)) w

/-- `K'_{a,P̄_k} := ½K'_{a,a_k} − (i/2)K'_{a,a'_k}`. -/
noncomputable def k2KPrimePbar (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (k : Fin n) (w : L2Fn n) :
    L2Fn n :=
  (1 / 2 : ℂ) • k2KPrime e s δ a (tanPart e (EuclideanSpace.single k 1)) w -
    (Complex.I / 2) • k2KPrime e s δ a (tanPart e (EuclideanSpace.single k Complex.I)) w

/-- `K_{a,P_k} := ½K_{a,a_k} + (i/2)K_{a,a'_k}`. -/
noncomputable def k2KP (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (k : Fin n) (w : L2Fn n) : L2Fn n :=
  (1 / 2 : ℂ) • k2K e s δ a (tanPart e (EuclideanSpace.single k 1)) w +
    (Complex.I / 2) • k2K e s δ a (tanPart e (EuclideanSpace.single k Complex.I)) w

/-- `K_{a,P̄_k} := ½K_{a,a_k} − (i/2)K_{a,a'_k}`. -/
noncomputable def k2KPbar (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (k : Fin n) (w : L2Fn n) :
    L2Fn n :=
  (1 / 2 : ℂ) • k2K e s δ a (tanPart e (EuclideanSpace.single k 1)) w -
    (Complex.I / 2) • k2K e s δ a (tanPart e (EuclideanSpace.single k Complex.I)) w

/-- The directions `X ∈ 𝒳`: `∂_v` (`v` real; the hypothesis `inner ℝ v e = 0` is
`K2Dir.IsTangent`), `P_k`, `P̄_k`. Used as the `X` argument of `Y`, `Y'` (§2.6) and `τ₁` (§2.7). -/
inductive K2Dir (n : ℕ) : Type where
  /-- `∂_v`, `v` real. -/
  | real (v : Cn n) : K2Dir n
  /-- `P_k = ½∂_{a_k} + (i/2)∂_{a'_k}`. -/
  | P (k : Fin n) : K2Dir n
  /-- `P̄_k = ½∂_{a_k} − (i/2)∂_{a'_k}`. -/
  | Pbar (k : Fin n) : K2Dir n

namespace K2Dir

/-- `X ∈ 𝒳` (v2 line 116, with line 117): `inner ℝ v e = 0` for `∂_v`; no condition for `P_k`,
`P̄_k`. -/
def IsTangent (e : Cn n) : K2Dir n → Prop
  | real v => inner ℝ v e = 0
  | P _ => True
  | Pbar _ => True

/-- `X̄` (v2 line 116): `∂_v ↦ ∂_v`, `P_k ↔ P̄_k`. -/
def bar : K2Dir n → K2Dir n
  | real v => real v
  | P k => Pbar k
  | Pbar k => P k

/-- `X a` (lines 155–157): `∂_v a = fun y ↦ fderiv ℝ a y v`, `P_k a = tanDbar e k a`,
`P̄_k a = tanDz e k a`. -/
noncomputable def onCoeff (e : Cn n) : K2Dir n → (Cn n → ℂ) → Cn n → ℂ
  | real v, a => fun y => fderiv ℝ a y v
  | P k, a => tanDbar e k a
  | Pbar k, a => tanDz e k a

end K2Dir

/-- `K'_{a,X}` for `X ∈ 𝒳` (lines 191–196). -/
noncomputable def k2KPrimeDir (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) : K2Dir n → L2Fn n → L2Fn n
  | .real v => k2KPrime e s δ a v
  | .P k => k2KPrimeP e s δ a k
  | .Pbar k => k2KPrimePbar e s δ a k

/-- `K_{a,X}` for `X ∈ 𝒳` (lines 194–196). -/
noncomputable def k2KDir (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) : K2Dir n → L2Fn n → L2Fn n
  | .real v => k2K e s δ a v
  | .P k => k2KP e s δ a k
  | .Pbar k => k2KPbar e s δ a k

/-- `Z(a₁,a₂,a₃) w := M_{a₁} [Λ,a₂] (M_{a₃} w)`. -/
noncomputable def k2Z (e : Cn n) (s δ : ℝ) (a₁ a₂ a₃ : Cn n → ℂ) (w : L2Fn n) : L2Fn n :=
  mulFn a₁ (tanCommutator e s δ a₂ (mulFn a₃ w))

/-- `Y(a₁,a₂,X,a₃) w := M_{a₁} K_{a₂,X} (M_{a₃} w)`. -/
noncomputable def k2Y (e : Cn n) (s δ : ℝ) (a₁ a₂ : Cn n → ℂ) (X : K2Dir n) (a₃ : Cn n → ℂ)
    (w : L2Fn n) : L2Fn n :=
  mulFn a₁ (k2KDir e s δ a₂ X (mulFn a₃ w))

/-- `Y'(a₁,a₂,X,a₃) w := M_{a₁} K'_{a₂,X} (M_{a₃} w)`. -/
noncomputable def k2Y' (e : Cn n) (s δ : ℝ) (a₁ a₂ : Cn n → ℂ) (X : K2Dir n) (a₃ : Cn n → ℂ)
    (w : L2Fn n) : L2Fn n :=
  mulFn a₁ (k2KPrimeDir e s δ a₂ X (mulFn a₃ w))

@[simp] lemma k2d_KPrimeDir_real (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (v : Cn n) :
    k2KPrimeDir e s δ a (.real v) = k2KPrime e s δ a v := rfl
@[simp] lemma k2d_KPrimeDir_P (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (k : Fin n) :
    k2KPrimeDir e s δ a (.P k) = k2KPrimeP e s δ a k := rfl
@[simp] lemma k2d_KPrimeDir_Pbar (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (k : Fin n) :
    k2KPrimeDir e s δ a (.Pbar k) = k2KPrimePbar e s δ a k := rfl
@[simp] lemma k2d_KDir_real (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (v : Cn n) :
    k2KDir e s δ a (.real v) = k2K e s δ a v := rfl
@[simp] lemma k2d_KDir_P (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (k : Fin n) :
    k2KDir e s δ a (.P k) = k2KP e s δ a k := rfl
@[simp] lemma k2d_KDir_Pbar (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (k : Fin n) :
    k2KDir e s δ a (.Pbar k) = k2KPbar e s δ a k := rfl
@[simp] lemma k2d_onCoeff_real (e v : Cn n) (a : Cn n → ℂ) :
    K2Dir.onCoeff e (.real v) a = fun y => fderiv ℝ a y v := rfl
@[simp] lemma k2d_onCoeff_P (e : Cn n) (k : Fin n) (a : Cn n → ℂ) :
    K2Dir.onCoeff e (.P k) a = tanDbar e k a := rfl
@[simp] lemma k2d_onCoeff_Pbar (e : Cn n) (k : Fin n) (a : Cn n → ℂ) :
    K2Dir.onCoeff e (.Pbar k) a = tanDz e k a := rfl
@[simp] lemma k2d_isTangent_real (e v : Cn n) :
    K2Dir.IsTangent e (.real v) ↔ inner ℝ v e = 0 := Iff.rfl
@[simp] lemma k2d_bar_real (v : Cn n) : K2Dir.bar (.real v) = .real v := rfl
@[simp] lemma k2d_bar_P (k : Fin n) : K2Dir.bar (.P k : K2Dir n) = .Pbar k := rfl
@[simp] lemma k2d_bar_Pbar (k : Fin n) : K2Dir.bar (.Pbar k : K2Dir n) = .P k := rfl

/-! ## §2.7 Schwartz-level objects (`𝓢 = 𝓢(Cn n, ℂ)`, `𝓢ⁿ = Fin n → 𝓢`) -/

/-- `P^S_k := ½∂_{a_k} + (i/2)∂_{a'_k}`, written
`(1/2) • (∂_{a_k} + I • ∂_{a'_k})` (the form of `k2s_tanBesselSchwartz_comb_add`). -/
noncomputable def tanDbarS (e : Cn n) (k : Fin n) : 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ) :=
  (1 / 2 : ℂ) • (LineDeriv.lineDerivOpCLM ℂ 𝓢(Cn n, ℂ) (tanPart e (EuclideanSpace.single k 1)) +
    Complex.I • LineDeriv.lineDerivOpCLM ℂ 𝓢(Cn n, ℂ)
      (tanPart e (EuclideanSpace.single k Complex.I)))

/-- `P̄^S_k := ½∂_{a_k} − (i/2)∂_{a'_k}`. -/
noncomputable def tanDzS (e : Cn n) (k : Fin n) : 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ) :=
  (1 / 2 : ℂ) • (LineDeriv.lineDerivOpCLM ℂ 𝓢(Cn n, ℂ) (tanPart e (EuclideanSpace.single k 1)) -
    Complex.I • LineDeriv.lineDerivOpCLM ℂ 𝓢(Cn n, ℂ)
      (tanPart e (EuclideanSpace.single k Complex.I)))

/-- `Ď^S_k := P^S_k + c_k • ∂_e`. -/
noncomputable def dbarYS (S : ShearData n) (k : Fin n) : 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ) :=
  tanDbarS S.e k +
    SchwartzMap.smulLeftCLM ℂ (S.coeffC k) ∘L LineDeriv.lineDerivOpCLM ℂ 𝓢(Cn n, ℂ) S.e

/-- `X` at Schwartz level for `X ∈ 𝒳` (line 206): `∂_v`, `P^S_k`, `P̄^S_k`. -/
noncomputable def K2Dir.toSchwartz (e : Cn n) : K2Dir n → 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ)
  | .real v => LineDeriv.lineDerivOpCLM ℂ 𝓢(Cn n, ℂ) v
  | .P k => tanDbarS e k
  | .Pbar k => tanDzS e k

/-- `[Λ_S, a] φ := Λ_S (a • φ) − a • Λ_S φ`. -/
noncomputable def k2CommS (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) : 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ) :=
  tanBesselSchwartz e s δ ∘L SchwartzMap.smulLeftCLM ℂ a -
    SchwartzMap.smulLeftCLM ℂ a ∘L tanBesselSchwartz e s δ

/-- `τ₀(a₁,a₂,a₃) φ := a₁ • [Λ_S,a₂] (a₃ • φ)`. -/
noncomputable def k2Tau0 (e : Cn n) (s δ : ℝ) (a₁ a₂ a₃ : Cn n → ℂ) :
    𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ a₁ ∘L k2CommS e s δ a₂ ∘L SchwartzMap.smulLeftCLM ℂ a₃

/-- `τ₁(a₁,a₂,X,a₃) φ := a₁ • X ([Λ_S,a₂] (a₃ • φ))`. -/
noncomputable def k2Tau1 (e : Cn n) (s δ : ℝ) (a₁ a₂ : Cn n → ℂ) (X : K2Dir n)
    (a₃ : Cn n → ℂ) : 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ a₁ ∘L X.toSchwartz e ∘L k2CommS e s δ a₂ ∘L
    SchwartzMap.smulLeftCLM ℂ a₃

/-- `div̄_S Ψ := Σ_k Ď^S_k ψ_k`. -/
noncomputable def divbarYS (S : ShearData n) : (Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] 𝓢(Cn n, ℂ) :=
  ∑ k, dbarYS S k ∘L ContinuousLinearMap.proj k

/-- `a·Ψ := Σ_k a_k • ψ_k` (`c·Ψ` with `a = S.coeffC`, `β·Ψ` with `a = S.beta`). -/
noncomputable def k2DotS (a : Fin n → Cn n → ℂ) : (Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] 𝓢(Cn n, ℂ) :=
  ∑ k, SchwartzMap.smulLeftCLM ℂ (a k) ∘L ContinuousLinearMap.proj k

/-- `(AΨ)_k := Σ_l A_{kl} • ψ_l`. -/
noncomputable def k2MatS (A : Fin n → Fin n → Cn n → ℂ) :
    (Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → 𝓢(Cn n, ℂ)) :=
  ContinuousLinearMap.pi fun k => ∑ l, SchwartzMap.smulLeftCLM ℂ (A k l) ∘L
    ContinuousLinearMap.proj l

/-- `(a • φ)_k := a_k • φ` (a vector times a scalar Schwartz function; used for `b_k • Λ_S(c·Ψ)` and
`conj(c_k) • Λ_S(β·α)` in v2 lines 213–214). -/
noncomputable def k2SmulS (a : Fin n → Cn n → ℂ) : 𝓢(Cn n, ℂ) →L[ℂ] (Fin n → 𝓢(Cn n, ℂ)) :=
  ContinuousLinearMap.pi fun k => SchwartzMap.smulLeftCLM ℂ (a k)

/-- `Λ_S` entrywise on `𝓢ⁿ`. -/
noncomputable def k2LamS (e : Cn n) (s δ : ℝ) :
    (Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → 𝓢(Cn n, ℂ)) :=
  ContinuousLinearMap.pi fun k => tanBesselSchwartz e s δ ∘L ContinuousLinearMap.proj k

/-- `(a⌟Θ)_k := Σ_j a_j • Θ_{jk}` (`c⌟Θ` with `a = S.coeffC`). -/
noncomputable def k2ContrS (a : Fin n → Cn n → ℂ) :
    (Fin n → Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → 𝓢(Cn n, ℂ)) :=
  ContinuousLinearMap.pi fun k => ∑ j, SchwartzMap.smulLeftCLM ℂ (a j) ∘L
    (ContinuousLinearMap.proj k ∘L ContinuousLinearMap.proj j)

/-- `(P⌟Θ)_k := Σ_j P^S_j Θ_{jk}`. -/
noncomputable def k2PContrS (e : Cn n) :
    (Fin n → Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → 𝓢(Cn n, ℂ)) :=
  ContinuousLinearMap.pi fun k => ∑ j, tanDbarS e j ∘L
    (ContinuousLinearMap.proj k ∘L ContinuousLinearMap.proj j)

/-- `(δ̃_S Θ)_k := Σ_j Ď^S_j Θ_{jk}`. -/
noncomputable def deltaTildeYS (S : ShearData n) :
    (Fin n → Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → 𝓢(Cn n, ℂ)) :=
  ContinuousLinearMap.pi fun k => ∑ j, dbarYS S j ∘L
    (ContinuousLinearMap.proj k ∘L ContinuousLinearMap.proj j)

/-- `(a∧y)_{jk} := a_j • y_k − a_k • y_j` (`b∧y` with `a = S.bcoef`). -/
noncomputable def k2WedgeS (a : Fin n → Cn n → ℂ) :
    (Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → Fin n → 𝓢(Cn n, ℂ)) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun k =>
    SchwartzMap.smulLeftCLM ℂ (a j) ∘L ContinuousLinearMap.proj k -
      SchwartzMap.smulLeftCLM ℂ (a k) ∘L ContinuousLinearMap.proj j

/-- `([Λ_S, a⌟]Θ)_k := Σ_j [Λ_S, a_j] Θ_{jk}` (`a = S.coeffC`). -/
noncomputable def k2CommContrS (e : Cn n) (s δ : ℝ) (a : Fin n → Cn n → ℂ) :
    (Fin n → Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → 𝓢(Cn n, ℂ)) :=
  ContinuousLinearMap.pi fun k => ∑ j, k2CommS e s δ (a j) ∘L
    (ContinuousLinearMap.proj k ∘L ContinuousLinearMap.proj j)

/-- `Λ_S Θ` entrywise. -/
noncomputable def k2LamS2 (e : Cn n) (s δ : ℝ) :
    (Fin n → Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → Fin n → 𝓢(Cn n, ℂ)) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun k => tanBesselSchwartz e s δ ∘L
    (ContinuousLinearMap.proj k ∘L ContinuousLinearMap.proj j)

/-- `(T̃^c_cl Ψ)_k := Σ_j (I−N̄)_{kj} • Λ_S(Σ_l (I−N̄)_{jl} • ψ_l) + b_k • Λ_S(c·Ψ)`. -/
noncomputable def k2TcCl (S : ShearData n) (s δ : ℝ) :
    (Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → 𝓢(Cn n, ℂ)) :=
  k2MatS S.IsubNbar ∘L k2LamS S.e s δ ∘L k2MatS S.IsubNbar +
    k2SmulS S.bcoef ∘L tanBesselSchwartz S.e s δ ∘L k2DotS S.coeffC

/-- `(T̃^t_cl α)_k := Σ_j (I−N̄)_{kj} • Λ_S(Σ_l (I−N̄)_{jl} • α_l) + conj(c_k) • Λ_S(β·α)`. -/
noncomputable def k2TtCl (S : ShearData n) (s δ : ℝ) :
    (Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → 𝓢(Cn n, ℂ)) :=
  k2MatS S.IsubNbar ∘L k2LamS S.e s δ ∘L k2MatS S.IsubNbar +
    k2SmulS (fun k x => star (S.coeffC k x)) ∘L tanBesselSchwartz S.e s δ ∘L k2DotS S.beta

/-- `(E^c_cl Ψ)_k := Σ_l τ₀(b_k, c_l, 1) ψ_l + Σ_{j,l} τ₀(m_{kj}, N̄_{jl}, 1) ψ_l`. -/
noncomputable def k2EcCl (S : ShearData n) (s δ : ℝ) :
    (Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → 𝓢(Cn n, ℂ)) :=
  ContinuousLinearMap.pi fun k =>
    ∑ l, k2Tau0 S.e s δ (S.bcoef k) (S.coeffC l) (fun _ => 1) ∘L ContinuousLinearMap.proj l +
      ∑ j, ∑ l, k2Tau0 S.e s δ (S.mcoef k j) (fun x => star (S.Ncoef j l x)) (fun _ => 1) ∘L
        ContinuousLinearMap.proj l

/-- `(E^t_cl α)_k := Σ_l τ₀(conj c_k, β_l, 1) α_l + Σ_{j,l} τ₀(m_{kj}, N̄_{jl}, 1) α_l`. -/
noncomputable def k2EtCl (S : ShearData n) (s δ : ℝ) :
    (Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → 𝓢(Cn n, ℂ)) :=
  ContinuousLinearMap.pi fun k =>
    ∑ l, k2Tau0 S.e s δ (fun x => star (S.coeffC k x)) (S.beta l) (fun _ => 1) ∘L
        ContinuousLinearMap.proj l +
      ∑ j, ∑ l, k2Tau0 S.e s δ (S.mcoef k j) (fun x => star (S.Ncoef j l x)) (fun _ => 1) ∘L
        ContinuousLinearMap.proj l

/-- `γ(Θ) := T̃^t_cl (c⌟Θ) − c⌟(Λ_S Θ)`. -/
noncomputable def k2GammaS (S : ShearData n) (s δ : ℝ) :
    (Fin n → Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → 𝓢(Cn n, ℂ)) :=
  k2TtCl S s δ ∘L k2ContrS S.coeffC - k2ContrS S.coeffC ∘L k2LamS2 S.e s δ

/-- `Θ'(Θ) := Λ_S Θ + b ∧ γ(Θ)`. -/
noncomputable def k2ThetaPrimeS (S : ShearData n) (s δ : ℝ) :
    (Fin n → Fin n → 𝓢(Cn n, ℂ)) →L[ℂ] (Fin n → Fin n → 𝓢(Cn n, ℂ)) :=
  k2LamS2 S.e s δ + k2WedgeS S.bcoef ∘L k2GammaS S s δ

end CConvexGromov.Standard.KohnNirenberg
