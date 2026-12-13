-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.Flat
import CConvexGromov.Paper.S18.Lem_18_23_31
import CConvexGromov.Paper.S18.Lem_18_23_11

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-! ### Helpers for `lem_18_23_32` -/

namespace Lem32

variable {n : ℕ}

lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

/-! #### `L²` bookkeeping with real numbers -/

/-- The `L²` norm of a function, as a real number. -/
noncomputable def l2n (φ : Cn n → ℂ) : ℝ := Real.sqrt (∫ x, ‖φ x‖ ^ 2)

lemma l2n_nonneg (φ : Cn n → ℂ) : 0 ≤ l2n φ := Real.sqrt_nonneg _

/-- The pointwise size of the `1`-jet of `ψ`. -/
noncomputable def jet (ψ : Cn n → ℂ) (x : Cn n) : ℝ :=
  Real.sqrt (‖ψ x‖ ^ 2 + ∑ i, ‖fderiv ℝ ψ x (stdOrthonormalBasis ℝ (Cn n) i)‖ ^ 2)

lemma jet_nonneg (ψ : Cn n → ℂ) (x : Cn n) : 0 ≤ jet ψ x := Real.sqrt_nonneg _

lemma norm_le_jet (ψ : Cn n → ℂ) (x : Cn n) : ‖ψ x‖ ≤ jet ψ x := by
  unfold jet
  calc ‖ψ x‖ = Real.sqrt (‖ψ x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- Cauchy–Schwarz for a real-linear functional, with an orthonormal basis. -/
lemma clm_apply_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (Cn n))
    (L : Cn n →L[ℝ] ℂ) (v : Cn n) : ‖L v‖ ≤ ‖v‖ * Real.sqrt (∑ i, ‖L (b i)‖ ^ 2) := by
  have hv : L v = ∑ i, inner ℝ (b i) v • L (b i) := by
    have h := congrArg L (b.sum_repr' v)
    rw [map_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => L.map_smul _ _
  have h1 : ‖L v‖ ≤ ∑ i, |inner ℝ (b i) v| * ‖L (b i)‖ := by
    rw [hv]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have h2 : ∑ i, |inner ℝ (b i) v| * ‖L (b i)‖ ≤
      Real.sqrt (∑ i, |inner ℝ (b i) v| ^ 2) * Real.sqrt (∑ i, ‖L (b i)‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h3 : ∑ i, |inner ℝ (b i) v| ^ 2 = ‖v‖ ^ 2 := by
    simp only [sq_abs]
    exact b.sum_sq_inner_right v
  rw [h3, Real.sqrt_sq (norm_nonneg v)] at h2
  exact h1.trans h2

lemma fderiv_le_jet (ψ : Cn n → ℂ) (x v : Cn n) : ‖fderiv ℝ ψ x v‖ ≤ ‖v‖ * jet ψ x :=
  (clm_apply_le (stdOrthonormalBasis ℝ (Cn n)) (fderiv ℝ ψ x) v).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
      (norm_nonneg v))

lemma dPartial_le_jet (ψ : Cn n → ℂ) (l : Fin n) (x : Cn n) : ‖dPartial l ψ x‖ ≤ jet ψ x := by
  have h1 := fderiv_le_jet ψ x (EuclideanSpace.single l (1 : ℂ))
  have h2 := fderiv_le_jet ψ x (EuclideanSpace.single l Complex.I)
  have e1 : ‖(EuclideanSpace.single l (1 : ℂ) : Cn n)‖ = 1 := by simp
  have e2 : ‖(EuclideanSpace.single l Complex.I : Cn n)‖ = 1 := by simp
  rw [e1, one_mul] at h1
  rw [e2, one_mul] at h2
  unfold dPartial
  rw [norm_mul]
  have h3 := norm_sub_le (fderiv ℝ ψ x (EuclideanSpace.single l 1))
    (Complex.I * fderiv ℝ ψ x (EuclideanSpace.single l Complex.I))
  rw [norm_mul, Complex.norm_I, one_mul] at h3
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h4]
  linarith

lemma dbarPartial_le_jet (ψ : Cn n → ℂ) (l : Fin n) (x : Cn n) :
    ‖dbarPartial l ψ x‖ ≤ jet ψ x := by
  have h1 := fderiv_le_jet ψ x (EuclideanSpace.single l (1 : ℂ))
  have h2 := fderiv_le_jet ψ x (EuclideanSpace.single l Complex.I)
  have e1 : ‖(EuclideanSpace.single l (1 : ℂ) : Cn n)‖ = 1 := by simp
  have e2 : ‖(EuclideanSpace.single l Complex.I : Cn n)‖ = 1 := by simp
  rw [e1, one_mul] at h1
  rw [e2, one_mul] at h2
  unfold dbarPartial
  rw [norm_mul]
  have h3 := norm_add_le (fderiv ℝ ψ x (EuclideanSpace.single l 1))
    (Complex.I * fderiv ℝ ψ x (EuclideanSpace.single l Complex.I))
  rw [norm_mul, Complex.norm_I, one_mul] at h3
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h4]
  linarith

lemma integrable_normsq {φ : Cn n → ℂ} (hc : Continuous φ) (hcs : HasCompactSupport φ) :
    Integrable (fun x => ‖φ x‖ ^ 2) volume := by
  have h1 : Continuous (fun x => ‖φ x‖ ^ 2) := hc.norm.pow 2
  have h2 : HasCompactSupport (fun x => ‖φ x‖ ^ 2) := by
    refine HasCompactSupport.intro hcs fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  exact h1.integrable_of_hasCompactSupport h2

lemma integral_jet_sq {ψ : Cn n → ℂ} (hψ : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ) :
    Integrable (fun x => jet ψ x ^ 2) volume ∧
      ∫ x, jet ψ x ^ 2 = l2n ψ ^ 2 + gradL2 ψ ^ 2 := by
  have hsq : ∀ x, jet ψ x ^ 2 =
      ‖ψ x‖ ^ 2 + ∑ i, ‖fderiv ℝ ψ x (stdOrthonormalBasis ℝ (Cn n) i)‖ ^ 2 := fun x =>
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have i0 : Integrable (fun x => ‖ψ x‖ ^ 2) volume := integrable_normsq hψ.continuous hcs
  have iG : ∀ i, Integrable
      (fun x => ‖fderiv ℝ ψ x (stdOrthonormalBasis ℝ (Cn n) i)‖ ^ 2) volume := fun i =>
    integrable_normsq (cont_fderiv_apply_of_c1 hψ _) (hasCompactSupport_fderiv_apply hcs _)
  have iS : Integrable
      (fun x => ∑ i, ‖fderiv ℝ ψ x (stdOrthonormalBasis ℝ (Cn n) i)‖ ^ 2) volume :=
    integrable_finsetSum _ fun i _ => iG i
  refine ⟨?_, ?_⟩
  · simp only [hsq]
    exact i0.add iS
  · simp only [hsq]
    rw [integral_add i0 iS, integral_finsetSum _ fun i _ => iG i]
    unfold l2n gradL2
    rw [Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)]

/-- A function dominated pointwise by the `1`-jet of `ψ` has `L²` norm at most
`‖∇ψ‖₂ + ‖ψ‖₂`. -/
lemma l2n_le_of_jet {ψ : Cn n → ℂ} (hψ : ContDiff ℝ 1 ψ) (hcs : HasCompactSupport ψ)
    {φ : Cn n → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖φ x‖ ≤ C * jet ψ x) :
    l2n φ ≤ C * (gradL2 ψ + l2n ψ) := by
  obtain ⟨hi, he⟩ := integral_jet_sq hψ hcs
  have h1 : ∫ x, ‖φ x‖ ^ 2 ≤ ∫ x, C ^ 2 * jet ψ x ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) (hi.const_mul _)
      (Eventually.of_forall fun x => ?_)
    show ‖φ x‖ ^ 2 ≤ C ^ 2 * jet ψ x ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2
  rw [integral_const_mul, he] at h1
  have ha := l2n_nonneg ψ
  have hb : 0 ≤ gradL2 ψ := Real.sqrt_nonneg _
  show Real.sqrt (∫ x, ‖φ x‖ ^ 2) ≤ C * (gradL2 ψ + l2n ψ)
  rw [Real.sqrt_le_left (mul_nonneg hC (add_nonneg hb ha))]
  calc ∫ x, ‖φ x‖ ^ 2 ≤ C ^ 2 * (l2n ψ ^ 2 + gradL2 ψ ^ 2) := h1
    _ ≤ (C * (gradL2 ψ + l2n ψ)) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg hC hC) (mul_nonneg ha hb)]

/-- Cauchy–Schwarz. -/
lemma norm_integral_mul_le {a φ : Cn n → ℂ} (ha : MemLp a 2 volume) (hφ : MemLp φ 2 volume) :
    ‖∫ x, a x * φ x‖ ≤ l2n a * l2n φ := by
  have h1 : ‖∫ x, a x * φ x‖ ≤ ∫ x, ‖a x‖ * ‖φ x‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_mul]
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (μ := volume)
    (f := fun x => ‖a x‖) (g := fun x => ‖φ x‖)
    (Eventually.of_forall fun x => norm_nonneg _) (Eventually.of_forall fun x => norm_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact ha.norm) (by rw [ENNReal.ofReal_ofNat]; exact hφ.norm)
  refine h1.trans (h2.trans (le_of_eq ?_))
  unfold l2n
  simp only [Real.rpow_two, Real.sqrt_eq_rpow]

/-! #### Test functions -/

/-- `□ = ∑_l ∂_l ∂̄_l`. -/
noncomputable def bx (φ : Cn n → ℂ) (x : Cn n) : ℂ :=
  ∑ l : Fin n, dPartial l (dbarPartial l φ) x

lemma isTestFn_bx {D : Set (Cn n)} {φ : Cn n → ℂ} (hφ : IsTestFn D φ) : IsTestFn D (bx φ) := by
  have h : IsTestFn D (fun x => ∑ l : Fin n, dPartial l (dbarPartial l φ) x) :=
    IsTestFn.finset_sum Finset.univ fun l _ => (hφ.dbarPartial l).dPartial l
  exact h

lemma isTestFn_mul {D : Set (Cn n)} {c ψ : Cn n → ℂ} (hc : ContDiff ℝ ∞ c)
    (hψ : IsTestFn D ψ) : IsTestFn D (fun x => c x * ψ x) :=
  ⟨hc.mul hψ.1, hψ.2.1.mul_left, tsupport_mul_subset_right.trans hψ.2.2⟩

lemma memLp_of_isTestFn {D : Set (Cn n)} {φ : Cn n → ℂ} (hφ : IsTestFn D φ) :
    MemLp φ 2 volume :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1

/-- A smooth compactly supported function is bounded together with its derivatives. -/
lemma exists_bound_c {c : Cn n → ℂ} (hc : ContDiff ℝ ∞ c) (hcs : HasCompactSupport c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖c x‖ ≤ A ∧ ∀ l : Fin n, ‖dPartial l c x‖ ≤ A ∧
      ‖dbarPartial l c x‖ ≤ A ∧ ‖dPartial l (dbarPartial l c) x‖ ≤ A := by
  have hT : IsTestFn Set.univ c := ⟨hc, hcs, Set.subset_univ _⟩
  obtain ⟨B0, h0⟩ := hc.continuous.bounded_above_of_compact_support hcs
  have h1 : ∀ l : Fin n, ∃ C, ∀ x, ‖dPartial l c x‖ ≤ C := fun l =>
    (hT.dPartial l).1.continuous.bounded_above_of_compact_support (hT.dPartial l).2.1
  have h2 : ∀ l : Fin n, ∃ C, ∀ x, ‖dbarPartial l c x‖ ≤ C := fun l =>
    (hT.dbarPartial l).1.continuous.bounded_above_of_compact_support (hT.dbarPartial l).2.1
  have h3 : ∀ l : Fin n, ∃ C, ∀ x, ‖dPartial l (dbarPartial l c) x‖ ≤ C := fun l =>
    ((hT.dbarPartial l).dPartial l).1.continuous.bounded_above_of_compact_support
      ((hT.dbarPartial l).dPartial l).2.1
  choose B1 h1 using h1
  choose B2 h2 using h2
  choose B3 h3 using h3
  have p0 : 0 ≤ B0 := (norm_nonneg _).trans (h0 0)
  have p1 : ∀ l, 0 ≤ B1 l := fun l => (norm_nonneg _).trans (h1 l 0)
  have p2 : ∀ l, 0 ≤ B2 l := fun l => (norm_nonneg _).trans (h2 l 0)
  have p3 : ∀ l, 0 ≤ B3 l := fun l => (norm_nonneg _).trans (h3 l 0)
  have ps : 0 ≤ ∑ l, (B1 l + B2 l + B3 l) :=
    Finset.sum_nonneg fun l _ => add_nonneg (add_nonneg (p1 l) (p2 l)) (p3 l)
  have hs : ∀ l, B1 l + B2 l + B3 l ≤ ∑ l, (B1 l + B2 l + B3 l) := fun l =>
    Finset.single_le_sum (f := fun l => B1 l + B2 l + B3 l)
      (fun i _ => add_nonneg (add_nonneg (p1 i) (p2 i)) (p3 i)) (Finset.mem_univ l)
  refine ⟨B0 + ∑ l, (B1 l + B2 l + B3 l), add_nonneg p0 ps, fun x => ⟨?_, fun l => ⟨?_, ?_, ?_⟩⟩⟩
  · linarith [h0 x]
  · linarith [h1 l x, hs l, p2 l, p3 l]
  · linarith [h2 l x, hs l, p1 l, p3 l]
  · linarith [h3 l x, hs l, p1 l, p2 l]

/-! #### The product rule for `□` -/

lemma dPartial_add' {f g : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    dPartial j (fun y => f y + g y) x = dPartial j f x + dPartial j g x := by
  unfold dPartial
  have h : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  rw [h]
  simp only [add_apply]
  ring

lemma bx_mul {c ψ : Cn n → ℂ} (hc : ContDiff ℝ 2 c) (hψ : ContDiff ℝ 2 ψ) (x : Cn n) :
    bx (fun y => c y * ψ y) x = c x * bx ψ x + ∑ l : Fin n,
      (dPartial l (dbarPartial l c) x * ψ x + dbarPartial l c x * dPartial l ψ x +
        dPartial l c x * dbarPartial l ψ x) := by
  unfold bx
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have dc : ∀ y, DifferentiableAt ℝ c y := fun y => (hc.differentiable (by norm_num)) y
  have dψ : ∀ y, DifferentiableAt ℝ ψ y := fun y => (hψ.differentiable (by norm_num)) y
  have dbc : DifferentiableAt ℝ (dbarPartial l c) x :=
    ((contDiff_dbarPartial hc h12 l).differentiable one_ne_zero) x
  have dbψ : DifferentiableAt ℝ (dbarPartial l ψ) x :=
    ((contDiff_dbarPartial hψ h12 l).differentiable one_ne_zero) x
  have e : dbarPartial l (fun y => c y * ψ y) =
      fun y => dbarPartial l c y * ψ y + c y * dbarPartial l ψ y :=
    funext fun y => dbarPartial_mul (dc y) (dψ y) l
  rw [e, dPartial_add' (f := fun y => dbarPartial l c y * ψ y)
      (g := fun y => c y * dbarPartial l ψ y) (dbc.mul (dψ x)) ((dc x).mul dbψ) l,
    dPartial_mul (f := dbarPartial l c) (g := ψ) dbc (dψ x) l,
    dPartial_mul (f := c) (g := dbarPartial l ψ) (dc x) dbψ l]
  ring

lemma norm_d_mul_le {c ψ : Cn n → ℂ} {A : ℝ} (hc1 : ContDiff ℝ 1 c) (hψ1 : ContDiff ℝ 1 ψ)
    (hA : ∀ x, ‖c x‖ ≤ A ∧ ∀ l : Fin n, ‖dPartial l c x‖ ≤ A ∧
      ‖dbarPartial l c x‖ ≤ A ∧ ‖dPartial l (dbarPartial l c) x‖ ≤ A)
    (k : Fin n) (x : Cn n) :
    ‖dPartial k (fun y => c y * ψ y) x‖ ≤ 2 * A * jet ψ x ∧
      ‖dbarPartial k (fun y => c y * ψ y) x‖ ≤ 2 * A * jet ψ x := by
  have dc : DifferentiableAt ℝ c x := (hc1.differentiable one_ne_zero) x
  have dψ : DifferentiableAt ℝ ψ x := (hψ1.differentiable one_ne_zero) x
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x).1
  have j0 := norm_le_jet ψ x
  have j1 := dPartial_le_jet ψ k x
  have j2 := dbarPartial_le_jet ψ k x
  obtain ⟨a0, a⟩ := hA x
  obtain ⟨a1, a2, -⟩ := a k
  constructor
  · rw [dPartial_mul (f := c) (g := ψ) dc dψ k]
    calc ‖dPartial k c x * ψ x + c x * dPartial k ψ x‖
        ≤ ‖dPartial k c x * ψ x‖ + ‖c x * dPartial k ψ x‖ := norm_add_le _ _
      _ = ‖dPartial k c x‖ * ‖ψ x‖ + ‖c x‖ * ‖dPartial k ψ x‖ := by rw [norm_mul, norm_mul]
      _ ≤ A * jet ψ x + A * jet ψ x :=
          add_le_add (mul_le_mul a1 j0 (norm_nonneg _) hA0) (mul_le_mul a0 j1 (norm_nonneg _) hA0)
      _ = 2 * A * jet ψ x := by ring
  · rw [dbarPartial_mul (f := c) (g := ψ) dc dψ k]
    calc ‖dbarPartial k c x * ψ x + c x * dbarPartial k ψ x‖
        ≤ ‖dbarPartial k c x * ψ x‖ + ‖c x * dbarPartial k ψ x‖ := norm_add_le _ _
      _ = ‖dbarPartial k c x‖ * ‖ψ x‖ + ‖c x‖ * ‖dbarPartial k ψ x‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ A * jet ψ x + A * jet ψ x :=
          add_le_add (mul_le_mul a2 j0 (norm_nonneg _) hA0) (mul_le_mul a0 j2 (norm_nonneg _) hA0)
      _ = 2 * A * jet ψ x := by ring

/-! #### The test form `Θ` -/

variable {q : ℕ}

lemma norm_wedgeSign (J : Finset (Fin n)) (j : Fin n) : ‖wedgeSign J j‖ = 1 := by
  unfold wedgeSign
  simp

lemma norm_extMul_le {m : ℕ} (k : Fin n) (α : MultiIdx n m → ℂ) (J : MultiIdx n (m + 1))
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ I, ‖α I‖ ≤ B) : ‖extMul k α J‖ ≤ B := by
  by_cases hk : k ∈ J.1
  · rw [extMul_of_mem k α hk, norm_mul, norm_wedgeSign, one_mul]
    exact h _
  · rw [extMul_of_notMem k α hk, norm_zero]
    exact hB

lemma norm_formCoeffExt_le {m : ℕ} (η : MultiIdx n (m + 1) → ℂ) (j : Fin n) (K : MultiIdx n m)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ I, ‖η I‖ ≤ B) : ‖formCoeffExt η j K‖ ≤ B := by
  by_cases hj : j ∈ K.1
  · rw [formCoeffExt_of_mem η hj, norm_zero]
    exact hB
  · rw [formCoeffExt_of_notMem η hj, norm_mul, norm_wedgeSign, one_mul]
    exact h _

/-- The constants `ε_j(I) = (e_j 1_K)_I`. -/
noncomputable def eps (K : MultiIdx n q) (j : Fin n) (I : MultiIdx n (q + 1)) : ℂ :=
  extMul j (fun I' : MultiIdx n q => if I' = K then (1 : ℂ) else 0) I

lemma norm_eps_le (K : MultiIdx n q) (j : Fin n) (I : MultiIdx n (q + 1)) : ‖eps K j I‖ ≤ 1 :=
  norm_extMul_le j _ I zero_le_one fun I' => by split_ifs <;> simp

lemma sum_mul_star_eps (K : MultiIdx n q) (j : Fin n) (β : MultiIdx n (q + 1) → ℂ) :
    ∑ I, β I * star (eps K j I) = formCoeffExt β j K := by
  have h := sum_extMul_mul_star j (fun I' : MultiIdx n q => if I' = K then (1 : ℂ) else 0) β
  have hR : ∑ K' : MultiIdx n q, (if K' = K then (1 : ℂ) else 0) * star (formCoeffExt β j K') =
      star (formCoeffExt β j K) := by
    rw [Finset.sum_eq_single K]
    · simp
    · intro K' _ hK'
      simp [hK']
    · intro h
      exact absurd (Finset.mem_univ K) h
  rw [hR] at h
  have h' := congrArg star h
  rw [star_star, star_sum] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [star_mul', star_star, mul_comm]
  rfl

lemma dPartial_comb (a : Fin n → ℂ) (h : Fin n → Cn n → ℂ) (x : Cn n)
    (hd : ∀ j, DifferentiableAt ℝ (h j) x) (k : Fin n) :
    dPartial k (fun y => ∑ j, a j * star (h j y)) x =
      ∑ j, a j * star (dbarPartial k (h j) x) := by
  have hs : ∀ j, DifferentiableAt ℝ (fun y => star (h j y)) x := fun j =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x (hd j)
  rw [dPartial_sum Finset.univ (f := fun j y => a j * star (h j y))
    (fun j _ => (differentiableAt_const (a j)).mul (hs j)) k]
  refine Finset.sum_congr rfl fun j _ => ?_
  show dPartial k (fun y => a j * star (h j y)) x = a j * star (dbarPartial k (h j) x)
  rw [dPartial_const_mul (f := fun y => star (h j y)) (hs j) (a j) k, dPartial_star]

lemma dbarPartial_comb (a : Fin n → ℂ) (h : Fin n → Cn n → ℂ) (x : Cn n)
    (hd : ∀ j, DifferentiableAt ℝ (h j) x) (k : Fin n) :
    dbarPartial k (fun y => ∑ j, a j * star (h j y)) x =
      ∑ j, a j * star (dPartial k (h j) x) := by
  have hs : ∀ j, DifferentiableAt ℝ (fun y => star (h j y)) x := fun j =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x (hd j)
  rw [dbarPartial_sum Finset.univ (f := fun j y => a j * star (h j y))
    (fun j _ => (differentiableAt_const (a j)).mul (hs j)) k]
  refine Finset.sum_congr rfl fun j _ => ?_
  show dbarPartial k (fun y => a j * star (h j y)) x = a j * star (dPartial k (h j) x)
  rw [dbarPartial_const_mul (f := fun y => star (h j y)) (hs j) (a j) k, dbarPartial_star]

lemma norm_comb_le (a z : Fin n → ℂ) (ha : ∀ j, ‖a j‖ ≤ 1) :
    ‖∑ j, a j * star (z j)‖ ≤ ∑ j, ‖z j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_star]
  calc ‖a j‖ * ‖z j‖ ≤ 1 * ‖z j‖ := mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _)
    _ = ‖z j‖ := one_mul _

/-- The test form `Θ = ∑_j e_j (conj θ_j · 1_K)`: `Θ_I = ∑_j ε_j(I) conj θ_j`. -/
noncomputable def Th (K : MultiIdx n q) (θ : Fin n → Cn n → ℂ) : CForm n (q + 1) :=
  fun I x => ∑ j, eps K j I * star (θ j x)

lemma isTestFn_Th {D : Set (Cn n)} (K : MultiIdx n q) {θ : Fin n → Cn n → ℂ}
    (hθ : ∀ j, IsTestFn D (θ j)) (I : MultiIdx n (q + 1)) : IsTestFn D (Th K θ I) := by
  have h : IsTestFn D (fun x => ∑ j : Fin n, (eps K j I • fun y => star (θ j y)) x) :=
    IsTestFn.finset_sum Finset.univ fun j _ => (isTestFn_star (hθ j)).smul (eps K j I)
  exact h

lemma contDiff_Th (K : MultiIdx n q) {θ : Fin n → Cn n → ℂ} {k : WithTop ℕ∞}
    (hθ : ∀ j, ContDiff ℝ k (θ j)) (I : MultiIdx n (q + 1)) : ContDiff ℝ k (Th K θ I) := by
  have hs : ∀ j, ContDiff ℝ k (fun x => star (θ j x)) := fun j =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hθ j)
  unfold Th
  exact ContDiff.sum fun j _ => contDiff_const.mul (hs j)

lemma bx_Th (K : MultiIdx n q) {θ : Fin n → Cn n → ℂ} (hθ : ∀ j, ContDiff ℝ 2 (θ j))
    (I : MultiIdx n (q + 1)) (x : Cn n) :
    bx (Th K θ I) x = ∑ j, eps K j I * star (bx (θ j) x) := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have e : ∀ l : Fin n, dbarPartial l (Th K θ I) =
      fun y => ∑ j, eps K j I * star (dPartial l (θ j) y) := fun l =>
    funext fun y => dbarPartial_comb (fun j => eps K j I) θ y
      (fun j => ((hθ j).differentiable (by norm_num)) y) l
  have e2 : ∀ l : Fin n,
      dPartial l (fun y => ∑ j, eps K j I * star (dPartial l (θ j) y)) x =
        ∑ j, eps K j I * star (dbarPartial l (dPartial l (θ j)) x) := fun l =>
    dPartial_comb (fun j => eps K j I) (fun j => dPartial l (θ j)) x
      (fun j => ((contDiff_dPartial (hθ j) h12 l).differentiable one_ne_zero) x) l
  unfold bx
  simp only [e, e2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dPartial_dbarPartial_comm (hθ j) l l x]

lemma sum_mul_star_bx_Th (K : MultiIdx n q) {θ : Fin n → Cn n → ℂ}
    (hθ : ∀ j, ContDiff ℝ 2 (θ j)) (v : CForm n (q + 1)) (x : Cn n) :
    ∑ I, v I x * star (bx (Th K θ I) x) = ∑ j, cext v j K x * bx (θ j) x := by
  have h1 : ∀ I, v I x * star (bx (Th K θ I) x) =
      ∑ j, v I x * star (eps K j I) * bx (θ j) x := by
    intro I
    rw [bx_Th K hθ, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', star_star, mul_assoc]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : cext v j K x = ∑ I, v I x * star (eps K j I) :=
    (sum_mul_star_eps K j (fun I => v I x)).symm
  rw [h2, Finset.sum_mul]

lemma norm_thetaC_Th_le (K : MultiIdx n q) {θ : Fin n → Cn n → ℂ}
    (hθ : ∀ j, ContDiff ℝ 1 (θ j)) (K' : MultiIdx n q) (x : Cn n) :
    ‖thetaC (Th K θ) K' x‖ ≤ ∑ k : Fin n, ∑ j : Fin n, ‖dbarPartial k (θ j) x‖ := by
  have dT : ∀ I, DifferentiableAt ℝ (Th K θ I) x := fun I =>
    ((contDiff_Th K hθ I).differentiable one_ne_zero) x
  unfold thetaC
  rw [norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [dPartial_cext (Th K θ) x dT k k K']
  refine norm_formCoeffExt_le _ k K' (Finset.sum_nonneg fun j _ => norm_nonneg _) fun I => ?_
  show ‖dPartial k (Th K θ I) x‖ ≤ ∑ j : Fin n, ‖dbarPartial k (θ j) x‖
  have e : dPartial k (Th K θ I) x = ∑ j, eps K j I * star (dbarPartial k (θ j) x) :=
    dPartial_comb (fun j => eps K j I) θ x (fun j => ((hθ j).differentiable one_ne_zero) x) k
  rw [e]
  exact norm_comb_le _ _ fun j => norm_eps_le K j I

lemma norm_dbar_Th_le (K : MultiIdx n q) {θ : Fin n → Cn n → ℂ}
    (hθ : ∀ j, ContDiff ℝ 1 (θ j)) (J : MultiIdx n (q + 1 + 1)) (x : Cn n) :
    ‖classicalDbarCoeff (Th K θ) J x‖ ≤ ∑ k : Fin n, ∑ j : Fin n, ‖dPartial k (θ j) x‖ := by
  rw [classicalDbarCoeff_eq_sum_extMul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine norm_extMul_le k _ J (Finset.sum_nonneg fun j _ => norm_nonneg _) fun I => ?_
  show ‖dbarPartial k (Th K θ I) x‖ ≤ ∑ j : Fin n, ‖dPartial k (θ j) x‖
  have e : dbarPartial k (Th K θ I) x = ∑ j, eps K j I * star (dPartial k (θ j) x) :=
    dbarPartial_comb (fun j => eps K j I) θ x (fun j => ((hθ j).differentiable one_ne_zero) x) k
  rw [e]
  exact norm_comb_le _ _ fun j => norm_eps_le K j I

lemma isTestFn_cext {D : Set (Cn n)} {a : CForm n (q + 1)} (ha : ∀ I, IsTestFn D (a I))
    (j : Fin n) (K : MultiIdx n q) : IsTestFn D (cext a j K) := by
  rcases isCoord_formCoeffExt (q := q) j K with h | ⟨c, I, h⟩
  · have e : cext a j K = (0 : Cn n → ℂ) := by
      funext y
      exact h _
    rw [e]
    exact isTestFn_zero D
  · have e : cext a j K = c • a I := by
      funext y
      exact h _
    rw [e]
    exact (ha I).smul c

lemma isTestFn_thetaC {D : Set (Cn n)} {a : CForm n (q + 1)} (ha : ∀ I, IsTestFn D (a I))
    (K : MultiIdx n q) : IsTestFn D (thetaC a K) := by
  have h : IsTestFn D (fun x => ∑ j : Fin n, dPartial j (cext a j K) x) :=
    IsTestFn.finset_sum Finset.univ fun j _ => (isTestFn_cext ha j K).dPartial j
  have e : thetaC a K = (-1 : ℂ) • fun x => ∑ j : Fin n, dPartial j (cext a j K) x := by
    funext x
    simp [thetaC]
  rw [e]
  exact h.smul (-1)

/-! #### The main term -/

/-- `∑_j ∫ u_{jK} □θ_j = -((g, ϑΘ) + (f, ∂̄Θ))`, written with integrals. -/
lemma main_identity (U : Set (Cn n)) (u : L2Form n (q + 1)) (f : L2Form n (q + 1 + 1))
    (g : L2Form n q) (hf : IsDbar U u f) (hg : IsDbarStar U u g) (K : MultiIdx n q)
    (θ : Fin n → Cn n → ℂ) (hθ : ∀ j, IsTestFn U (θ j)) :
    ∑ j, ∫ x, cext (frm u) j K x * bx (θ j) x =
      -((∑ K' : MultiIdx n q, ∫ x, frm g K' x * star (thetaC (Th K θ) K' x)) +
        ∑ J : MultiIdx n (q + 1 + 1), ∫ x, frm f J x * star (classicalDbarCoeff (Th K θ) J x)) := by
  have hΘ : ∀ I, IsTestFn U (Th K θ I) := isTestFn_Th K hθ
  have hw : ∀ K', IsTestFn U (thetaC (Th K θ) K') := isTestFn_thetaC hΘ
  have hΦ : ∀ J, IsTestFn U (classicalDbarCoeff (Th K θ) J) := isTestFn_classicalDbarCoeff hΘ
  have hθΦ : ∀ I, IsTestFn U (thetaC (classicalDbarCoeff (Th K θ)) I) := isTestFn_thetaC hΦ
  have hdw : ∀ I, IsTestFn U (classicalDbarCoeff (thetaC (Th K θ)) I) :=
    isTestFn_classicalDbarCoeff hw
  obtain ⟨p1, p2, -⟩ := lem_18_23_31 (n := n) (q := q)
  have k2 := (p2 U u g hg).2 (thetaC (Th K θ)) hw
  have k1 := p1 U u f hf (classicalDbarCoeff (Th K θ)) hΦ hθΦ
  rw [inner_testFormToL2, inner_testFormToL2] at k1 k2
  rw [← k2, k1]
  have hIa : ∀ I, Integrable
      (fun x => frm u I x * star (classicalDbarCoeff (thetaC (Th K θ)) I x)) volume := fun I =>
    integrable_frm_mul_star u I (hdw I).1.continuous (hdw I).2.1
  have hIb : ∀ I, Integrable
      (fun x => frm u I x * star (thetaC (classicalDbarCoeff (Th K θ)) I x)) volume := fun I =>
    integrable_frm_mul_star u I (hθΦ I).1.continuous (hθΦ I).2.1
  have hIc : ∀ I, Integrable (fun x => frm u I x * star (bx (Th K θ I) x)) volume := fun I =>
    integrable_frm_mul_star u I (isTestFn_bx (hΘ I)).1.continuous (isTestFn_bx (hΘ I)).2.1
  have hIj : ∀ j, Integrable (fun x => cext (frm u) j K x * bx (θ j) x) volume := fun j =>
    integrable_l2_mul_cs (memLp_cext (fun I => Lp.memLp _) j K)
      (isTestFn_bx (hθ j)).1.continuous (isTestFn_bx (hθ j)).2.1
  have hsum : ∀ I, (∫ x, frm u I x * star (classicalDbarCoeff (thetaC (Th K θ)) I x)) +
      ∫ x, frm u I x * star (thetaC (classicalDbarCoeff (Th K θ)) I x) =
        -∫ x, frm u I x * star (bx (Th K θ I) x) := by
    intro I
    rw [← integral_add (hIa I) (hIb I), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show frm u I x * star (classicalDbarCoeff (thetaC (Th K θ)) I x) +
        frm u I x * star (thetaC (classicalDbarCoeff (Th K θ)) I x) =
      -(frm u I x * star (bx (Th K θ I) x))
    have h11 := lem_18_23_11 (Th K θ) (fun I => (hΘ I).1.of_le two_le_infty) I x
    rw [← mul_add, ← star_add, h11, star_neg, mul_neg]
    rfl
  rw [← Finset.sum_add_distrib]
  simp only [hsum]
  rw [Finset.sum_neg_distrib, neg_neg, ← integral_finsetSum _ fun I _ => hIc I,
    ← integral_finsetSum _ fun j _ => hIj j]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (sum_mul_star_bx_Th K (fun j => (hθ j).1.of_le two_le_infty) (frm u) x).symm

/-- The bound of the main term, for test functions `θ_j` whose first derivatives are dominated by
the `1`-jet of `ψ`. -/
lemma main_bound_core (U : Set (Cn n)) (u : L2Form n (q + 1)) (f : L2Form n (q + 1 + 1))
    (g : L2Form n q) (hf : IsDbar U u f) (hg : IsDbarStar U u g) (K : MultiIdx n q)
    (θ : Fin n → Cn n → ℂ) (hθ : ∀ j, IsTestFn U (θ j))
    (ψ : Cn n → ℂ) (hψ1 : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (B : Fin n → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hd : ∀ (k j : Fin n) (x : Cn n), ‖dPartial k (θ j) x‖ ≤ B j * jet ψ x ∧
      ‖dbarPartial k (θ j) x‖ ≤ B j * jet ψ x) :
    ‖∑ j, ∫ x, cext (frm u) j K x * bx (θ j) x‖ ≤
      ((∑ K' : MultiIdx n q, l2n (frm g K')) * ((n : ℝ) * ∑ j, B j) +
        (∑ J : MultiIdx n (q + 1 + 1), l2n (frm f J)) * ((n : ℝ) * ∑ j, B j)) *
          (gradL2 ψ + l2n ψ) := by
  have hC0 : 0 ≤ (n : ℝ) * ∑ j, B j :=
    mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun j _ => hB j)
  have hθ1 : ∀ j, ContDiff ℝ 1 (θ j) := fun j => (hθ j).1.of_le (by simp)
  have hΘ : ∀ I, IsTestFn U (Th K θ I) := isTestFn_Th K hθ
  have hw : ∀ K', IsTestFn U (thetaC (Th K θ) K') := isTestFn_thetaC hΘ
  have hΦ : ∀ J, IsTestFn U (classicalDbarCoeff (Th K θ) J) := isTestFn_classicalDbarCoeff hΘ
  have hsumC : ∀ x, ∑ _k : Fin n, ∑ j : Fin n, B j * jet ψ x =
      (n : ℝ) * (∑ j, B j) * jet ψ x := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
      mul_assoc]
  have b1 : ∀ K', l2n (fun x => star (thetaC (Th K θ) K' x)) ≤
      (n : ℝ) * (∑ j, B j) * (gradL2 ψ + l2n ψ) := by
    intro K'
    refine l2n_le_of_jet hψ1 hψc hC0 fun x => ?_
    rw [norm_star, ← hsumC x]
    exact (norm_thetaC_Th_le K hθ1 K' x).trans
      (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => (hd k j x).2)
  have b2 : ∀ J, l2n (fun x => star (classicalDbarCoeff (Th K θ) J x)) ≤
      (n : ℝ) * (∑ j, B j) * (gradL2 ψ + l2n ψ) := by
    intro J
    refine l2n_le_of_jet hψ1 hψc hC0 fun x => ?_
    rw [norm_star, ← hsumC x]
    exact (norm_dbar_Th_le K hθ1 J x).trans
      (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => (hd k j x).1)
  have m1 : ∀ K', MemLp (fun x => star (thetaC (Th K θ) K' x)) 2 volume := fun K' =>
    memLp_of_isTestFn (isTestFn_star (hw K'))
  have m2 : ∀ J, MemLp (fun x => star (classicalDbarCoeff (Th K θ) J x)) 2 volume := fun J =>
    memLp_of_isTestFn (isTestFn_star (hΦ J))
  have mg : ∀ K', MemLp (frm g K') 2 volume := fun K' => Lp.memLp _
  have mf : ∀ J, MemLp (frm f J) 2 volume := fun J => Lp.memLp _
  rw [main_identity U u f g hf hg K θ hθ, norm_neg]
  calc ‖(∑ K' : MultiIdx n q, ∫ x, frm g K' x * star (thetaC (Th K θ) K' x)) +
        ∑ J : MultiIdx n (q + 1 + 1), ∫ x, frm f J x * star (classicalDbarCoeff (Th K θ) J x)‖
      ≤ ‖∑ K' : MultiIdx n q, ∫ x, frm g K' x * star (thetaC (Th K θ) K' x)‖ +
        ‖∑ J : MultiIdx n (q + 1 + 1),
          ∫ x, frm f J x * star (classicalDbarCoeff (Th K θ) J x)‖ := norm_add_le _ _
    _ ≤ (∑ K' : MultiIdx n q,
          l2n (frm g K') * ((n : ℝ) * (∑ j, B j) * (gradL2 ψ + l2n ψ))) +
        ∑ J : MultiIdx n (q + 1 + 1),
          l2n (frm f J) * ((n : ℝ) * (∑ j, B j) * (gradL2 ψ + l2n ψ)) := by
        refine add_le_add
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun K' _ => ?_))
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_))
        · exact (norm_integral_mul_le (mg K') (m1 K')).trans
            (mul_le_mul_of_nonneg_left (b1 K') (l2n_nonneg _))
        · exact (norm_integral_mul_le (mf J) (m2 J)).trans
            (mul_le_mul_of_nonneg_left (b2 J) (l2n_nonneg _))
    _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring

/-- Step C: the main term `∑_j ∫ u_{jK} □(c_j ψ)`. -/
lemma main_bound (U : Set (Cn n)) (u : L2Form n (q + 1)) (f : L2Form n (q + 1 + 1))
    (g : L2Form n q) (hf : IsDbar U u f) (hg : IsDbarStar U u g)
    (c : Fin n → Cn n → ℂ) (hc : ∀ j, ContDiff ℝ ∞ (c j)) (hcs : ∀ j, HasCompactSupport (c j))
    (K : MultiIdx n q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ψ : Cn n → ℂ, IsTestFn U ψ →
      ‖∑ j : Fin n, ∫ x, cext (frm u) j K x * bx (fun y => c j y * ψ y) x‖ ≤
        M * (gradL2 ψ + l2n ψ) := by
  have hb := fun j => exists_bound_c (hc j) (hcs j)
  choose A hA0 hA using hb
  have hB : ∀ j, 0 ≤ 2 * A j := fun j => mul_nonneg (by norm_num) (hA0 j)
  have hC0 : 0 ≤ (n : ℝ) * ∑ j, 2 * A j :=
    mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun j _ => hB j)
  refine ⟨(∑ K' : MultiIdx n q, l2n (frm g K')) * ((n : ℝ) * ∑ j, 2 * A j) +
    (∑ J : MultiIdx n (q + 1 + 1), l2n (frm f J)) * ((n : ℝ) * ∑ j, 2 * A j),
    add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => l2n_nonneg _) hC0)
      (mul_nonneg (Finset.sum_nonneg fun _ _ => l2n_nonneg _) hC0), fun ψ hψ => ?_⟩
  have hψ1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by simp)
  exact main_bound_core U u f g hf hg K (fun j y => c j y * ψ y)
    (fun j => isTestFn_mul (hc j) hψ) ψ hψ1 hψ.2.1 (fun j => 2 * A j) hB
    (fun k j x => norm_d_mul_le ((hc j).of_le (by simp)) hψ1 (hA j) k x)

/-! #### The remainder -/

/-- Step B: the remainder `∫ v (□(cψ) - c □ψ)`. -/
lemma rem_bound (U : Set (Cn n)) (v : Cn n → ℂ) (hv : MemLp v 2 volume) (c : Cn n → ℂ)
    (hc : ContDiff ℝ ∞ c) (hcs : HasCompactSupport c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ψ : Cn n → ℂ, IsTestFn U ψ →
      ‖∫ x, v x * (bx (fun y => c y * ψ y) x - c x * bx ψ x)‖ ≤ M * (gradL2 ψ + l2n ψ) := by
  obtain ⟨A, hA0, hA⟩ := exists_bound_c hc hcs
  have hC0 : 0 ≤ (n : ℝ) * (3 * A) :=
    mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (by norm_num) hA0)
  refine ⟨l2n v * ((n : ℝ) * (3 * A)), mul_nonneg (l2n_nonneg v) hC0, fun ψ hψ => ?_⟩
  have hψ1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by simp)
  have hψ2 : ContDiff ℝ 2 ψ := hψ.1.of_le two_le_infty
  have hc2 : ContDiff ℝ 2 c := hc.of_le two_le_infty
  have t1 : IsTestFn U (bx (fun y => c y * ψ y)) := isTestFn_bx (isTestFn_mul hc hψ)
  have t2 : IsTestFn U (fun x => c x * bx ψ x) := isTestFn_mul hc (isTestFn_bx hψ)
  have hm : MemLp (fun x => bx (fun y => c y * ψ y) x - c x * bx ψ x) 2 volume :=
    (memLp_of_isTestFn t1).sub (memLp_of_isTestFn t2)
  have hb : l2n (fun x => bx (fun y => c y * ψ y) x - c x * bx ψ x) ≤
      (n : ℝ) * (3 * A) * (gradL2 ψ + l2n ψ) := by
    refine l2n_le_of_jet hψ1 hψ.2.1 hC0 fun x => ?_
    rw [bx_mul hc2 hψ2 x, add_sub_cancel_left]
    have hterm : ∀ l : Fin n, ‖dPartial l (dbarPartial l c) x * ψ x +
        dbarPartial l c x * dPartial l ψ x + dPartial l c x * dbarPartial l ψ x‖ ≤
          3 * A * jet ψ x := by
      intro l
      obtain ⟨-, a⟩ := hA x
      obtain ⟨a1, a2, a3⟩ := a l
      have j0 := norm_le_jet ψ x
      have j1 := dPartial_le_jet ψ l x
      have j2 := dbarPartial_le_jet ψ l x
      calc ‖dPartial l (dbarPartial l c) x * ψ x +
            dbarPartial l c x * dPartial l ψ x + dPartial l c x * dbarPartial l ψ x‖
          ≤ ‖dPartial l (dbarPartial l c) x * ψ x‖ + ‖dbarPartial l c x * dPartial l ψ x‖ +
            ‖dPartial l c x * dbarPartial l ψ x‖ := norm_add₃_le
        _ = ‖dPartial l (dbarPartial l c) x‖ * ‖ψ x‖ + ‖dbarPartial l c x‖ * ‖dPartial l ψ x‖ +
            ‖dPartial l c x‖ * ‖dbarPartial l ψ x‖ := by rw [norm_mul, norm_mul, norm_mul]
        _ ≤ A * jet ψ x + A * jet ψ x + A * jet ψ x :=
            add_le_add (add_le_add (mul_le_mul a3 j0 (norm_nonneg _) hA0)
              (mul_le_mul a2 j1 (norm_nonneg _) hA0)) (mul_le_mul a1 j2 (norm_nonneg _) hA0)
        _ = 3 * A * jet ψ x := by ring
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hterm l).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  calc ‖∫ x, v x * (bx (fun y => c y * ψ y) x - c x * bx ψ x)‖
      ≤ l2n v * l2n (fun x => bx (fun y => c y * ψ y) x - c x * bx ψ x) :=
        norm_integral_mul_le hv hm
    _ ≤ l2n v * ((n : ℝ) * (3 * A) * (gradL2 ψ + l2n ψ)) :=
        mul_le_mul_of_nonneg_left hb (l2n_nonneg v)
    _ = l2n v * ((n : ℝ) * (3 * A)) * (gradL2 ψ + l2n ψ) := by ring

end Lem32

/-- `[lem:R-weak-laplace]` Interior Laplace bound for a contraction. Let `∂̄u = f` and `∂̄*u = g`
weakly on the open set `U`, let `c_1, …, c_n` be smooth with compact support and `|K| = q`, and
put `N = ∑_j c_j u_{jK}`. Then `|∫ N □ψ| ≤ M (‖∇ψ‖₂ + ‖ψ‖₂)` for all test functions `ψ` on `U`,
where `□ = ∑_l ∂_l ∂̄_l`. (The plan's constant `C (‖f‖ + ‖g‖ + ‖u‖)` is not recorded; the
coefficients are taken compactly supported, which gives the bounds on their derivatives.) -/
theorem lem_18_23_32 {n q : ℕ} (U : Set (Cn n)) (hU : IsOpen U)
    (u : L2Form n (q + 1)) (f : L2Form n (q + 1 + 1)) (g : L2Form n q)
    (hf : IsDbar U u f) (hg : IsDbarStar U u g)
    (c : Fin n → Cn n → ℂ) (hc : ∀ j, ContDiff ℝ ∞ (c j)) (hcs : ∀ j, HasCompactSupport (c j))
    (K : MultiIdx n q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ψ : Cn n → ℂ, IsTestFn U ψ →
      ‖∫ x, (∑ j : Fin n, c j x * cext (frm u) j K x) *
          (∑ l : Fin n, dPartial l (dbarPartial l ψ) x)‖ ≤
        M * (gradL2 ψ + Real.sqrt (∫ x, ‖ψ x‖ ^ 2)) := by
  have hmu : ∀ j, MemLp (cext (frm u) j K) 2 volume := fun j =>
    memLp_cext (fun I => Lp.memLp _) j K
  obtain ⟨M1, hM1, h1⟩ := Lem32.main_bound U u f g hf hg c hc hcs K
  have h2 := fun j => Lem32.rem_bound U (cext (frm u) j K) (hmu j) (c j) (hc j) (hcs j)
  choose M2 hM2 h2 using h2
  refine ⟨M1 + ∑ j, M2 j, add_nonneg hM1 (Finset.sum_nonneg fun j _ => hM2 j), fun ψ hψ => ?_⟩
  show ‖∫ x, (∑ j : Fin n, c j x * cext (frm u) j K x) * Lem32.bx ψ x‖ ≤
    (M1 + ∑ j, M2 j) * (gradL2 ψ + Lem32.l2n ψ)
  have t1 : ∀ j, IsTestFn U (Lem32.bx (fun y => c j y * ψ y)) := fun j =>
    Lem32.isTestFn_bx (Lem32.isTestFn_mul (hc j) hψ)
  have t2 : ∀ j, IsTestFn U (fun x => c j x * Lem32.bx ψ x) := fun j =>
    Lem32.isTestFn_mul (hc j) (Lem32.isTestFn_bx hψ)
  have ia : ∀ j, Integrable
      (fun x => cext (frm u) j K x * Lem32.bx (fun y => c j y * ψ y) x) volume := fun j =>
    integrable_l2_mul_cs (hmu j) (t1 j).1.continuous (t1 j).2.1
  have ib : ∀ j, Integrable (fun x => cext (frm u) j K x *
      (Lem32.bx (fun y => c j y * ψ y) x - c j x * Lem32.bx ψ x)) volume := fun j =>
    integrable_l2_mul_cs (hmu j) ((t1 j).1.continuous.sub (t2 j).1.continuous)
      ((t1 j).2.1.sub (t2 j).2.1)
  have key : ∫ x, (∑ j : Fin n, c j x * cext (frm u) j K x) * Lem32.bx ψ x =
      (∑ j, ∫ x, cext (frm u) j K x * Lem32.bx (fun y => c j y * ψ y) x) -
        ∑ j, ∫ x, cext (frm u) j K x *
          (Lem32.bx (fun y => c j y * ψ y) x - c j x * Lem32.bx ψ x) := by
    rw [← integral_finsetSum _ (fun j _ => ia j), ← integral_finsetSum _ (fun j _ => ib j),
      ← integral_sub (integrable_finsetSum _ fun j _ => ia j)
        (integrable_finsetSum _ fun j _ => ib j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (∑ j : Fin n, c j x * cext (frm u) j K x) * Lem32.bx ψ x =
      (∑ j, cext (frm u) j K x * Lem32.bx (fun y => c j y * ψ y) x) -
        ∑ j, cext (frm u) j K x * (Lem32.bx (fun y => c j y * ψ y) x - c j x * Lem32.bx ψ x)
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [key]
  calc ‖(∑ j, ∫ x, cext (frm u) j K x * Lem32.bx (fun y => c j y * ψ y) x) -
        ∑ j, ∫ x, cext (frm u) j K x *
          (Lem32.bx (fun y => c j y * ψ y) x - c j x * Lem32.bx ψ x)‖
      ≤ ‖∑ j, ∫ x, cext (frm u) j K x * Lem32.bx (fun y => c j y * ψ y) x‖ +
        ‖∑ j, ∫ x, cext (frm u) j K x *
          (Lem32.bx (fun y => c j y * ψ y) x - c j x * Lem32.bx ψ x)‖ := norm_sub_le _ _
    _ ≤ M1 * (gradL2 ψ + Lem32.l2n ψ) + ∑ j, M2 j * (gradL2 ψ + Lem32.l2n ψ) :=
        add_le_add (h1 ψ hψ)
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h2 j ψ hψ))
    _ = (M1 + ∑ j, M2 j) * (gradL2 ψ + Lem32.l2n ψ) := by rw [add_mul, Finset.sum_mul]

end CConvexGromov.Paper
