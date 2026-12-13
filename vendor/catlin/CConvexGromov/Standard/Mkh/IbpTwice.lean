import CConvexGromov.Standard.Mkh.Defs
import CConvexGromov.Standard.Mkh.Wirtinger

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- `∂̄_j δ_k g = δ_k ∂̄_j g - conj(φ_{j k̄}) g`. -/
theorem dbarPartial_deltaW {n : ℕ} (φ : Cn n → ℝ) (hφ : ContDiff ℝ 2 φ) (g : Cn n → ℂ)
    (hg : ContDiff ℝ 2 g) (j k : Fin n) (x : Cn n) :
    dbarPartial j (deltaW φ k g) x =
      deltaW φ k (dbarPartial j g) x - star (ddbarTest φ j k x) * g x := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have d1 : DifferentiableAt ℝ (dPartial k g) x :=
    ((contDiff_dPartial hg h12 k).differentiable one_ne_zero) x
  have d2 : DifferentiableAt ℝ (dPartial k (fun y => (φ y : ℂ))) x :=
    ((contDiff_dPartial (contDiff_ofReal hφ) h12 k).differentiable one_ne_zero) x
  have d3 : DifferentiableAt ℝ g x := (hg.differentiable (by norm_num)) x
  have e : deltaW φ k g = fun y => dPartial k g y - dPartial k (fun y => (φ y : ℂ)) y * g y := rfl
  rw [e, dbarPartial_sub (f := dPartial k g)
      (g := fun y => dPartial k (fun y => (φ y : ℂ)) y * g y) d1 (d2.mul d3),
    dbarPartial_mul (f := dPartial k (fun y => (φ y : ℂ))) (g := g) d2 d3,
    ← dPartial_dbarPartial_comm hg k j x,
    dbarPartial_dPartial_ofReal_eq_star_ddbarTest φ k j x]
  unfold deltaW
  ring

/-- `[lem:mkh-ibp-twice]` Two weighted integrations by parts with a compactly supported `C¹` cut-off
`χ`: `∫ χ δ_j f conj(δ_k g) e^{-φ} = ∫ χ ∂̄_k f conj(∂̄_j g) e^{-φ} + ∫ χ φ_{j k̄} f conj g e^{-φ}
+ ∫ ∂̄_k χ f conj(∂̄_j g) e^{-φ} - ∫ ∂_j χ f conj(δ_k g) e^{-φ}`. -/
theorem ibp_twice_cutoff {n : ℕ} (φ : Cn n → ℝ) (hφ : ContDiff ℝ 2 φ) (χ : Cn n → ℝ)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (f g : Cn n → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (j k : Fin n) :
    (∫ x, (χ x : ℂ) * deltaW φ j f x * star (deltaW φ k g x) * (Real.exp (-φ x) : ℂ)) =
      (∫ x, (χ x : ℂ) * dbarPartial k f x * star (dbarPartial j g x) * (Real.exp (-φ x) : ℂ)) +
      (∫ x, (χ x : ℂ) * ddbarTest φ j k x * f x * star (g x) * (Real.exp (-φ x) : ℂ)) +
      (∫ x, dbarPartial k (fun y => (χ y : ℂ)) x * f x * star (dbarPartial j g x) *
        (Real.exp (-φ x) : ℂ)) -
      (∫ x, dPartial j (fun y => (χ y : ℂ)) x * f x * star (deltaW φ k g x) *
        (Real.exp (-φ x) : ℂ)) := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ 1 := by norm_num
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  let χc : Cn n → ℂ := fun y => (χ y : ℂ)
  have hχ1 : ContDiff ℝ 1 χc := contDiff_ofReal hχ
  have hχcs : HasCompactSupport χc :=
    hχc.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  let h : Cn n → ℂ := dbarPartial j g
  have hh1 : ContDiff ℝ 1 h := contDiff_dbarPartial hg h12 j
  have hδg : ContDiff ℝ 1 (deltaW φ k g) := contDiff_deltaW hφ hg k
  let B1 : Cn n → ℂ := fun x => χc x * deltaW φ k g x
  let B2 : Cn n → ℂ := fun x => χc x * f x
  have hB1 : ContDiff ℝ 1 B1 := hχ1.mul hδg
  have hB2 : ContDiff ℝ 1 B2 := hχ1.mul hf1
  have hB1c : HasCompactSupport B1 := hχcs.mul_right
  have hB2c : HasCompactSupport B2 := hχcs.mul_right
  have W1 := integral_deltaW_mul_star hφ1 hf1 hB1 hB1c j
  have W2 := integral_deltaW_mul_star hφ1 hh1 hB2 hB2c k
  -- continuity
  have cχ : Continuous χc := hχ1.continuous
  have cdχ : Continuous (dPartial j χc) := (contDiff_dPartial hχ1 h01 j).continuous
  have cdbχ : Continuous (dbarPartial k χc) := (contDiff_dbarPartial hχ1 h01 k).continuous
  have cf : Continuous f := hf1.continuous
  have cg : Continuous g := hg1.continuous
  have cE : Continuous (wE φ) := (contDiff_wE hφ1).continuous
  have cδg : Continuous (deltaW φ k g) := hδg.continuous
  have cδh : Continuous (deltaW φ k h) := continuous_deltaW hφ1 hh1 k
  have ch : Continuous h := hh1.continuous
  have cdbf : Continuous (dbarPartial k f) := (contDiff_dbarPartial hf1 h01 k).continuous
  have cL : Continuous (ddbarTest φ j k) :=
    (contDiff_dPartial (contDiff_dbarPartial (contDiff_ofReal hφ) h12 k) h01 j).continuous
  have cs : ∀ {u : Cn n → ℂ}, Continuous u → Continuous fun x => star (u x) :=
    fun hu => continuous_star.comp hu
  -- vanishing outside the support of χ
  have hv : ∀ x, x ∉ tsupport χc →
      χc x = 0 ∧ dbarPartial k χc x = 0 ∧ dPartial j χc x = 0 := fun x hx =>
    ⟨(eq_zero_of_notMem_tsupport hx j).1, (eq_zero_of_notMem_tsupport hx k).2.1,
      (eq_zero_of_notMem_tsupport hx j).2.2⟩
  let Td : Cn n → ℂ := fun x => dPartial j χc x * f x * star (deltaW φ k g x) * wE φ x
  let Th : Cn n → ℂ := fun x => χc x * f x * star (deltaW φ k h x) * wE φ x
  let TL : Cn n → ℂ := fun x => χc x * ddbarTest φ j k x * f x * star (g x) * wE φ x
  let Q1 : Cn n → ℂ := fun x => dbarPartial k χc x * f x * star (h x) * wE φ x
  let Q2 : Cn n → ℂ := fun x => χc x * dbarPartial k f x * star (h x) * wE φ x
  have iTd : Integrable Td volume := integrable_of_vanish hχcs
    (((cdχ.mul cf).mul (cs cδg)).mul cE) fun x hx => by simp [Td, (hv x hx).2.2]
  have iTh : Integrable Th volume := integrable_of_vanish hχcs
    (((cχ.mul cf).mul (cs cδh)).mul cE) fun x hx => by simp [Th, (hv x hx).1]
  have iTL : Integrable TL volume := integrable_of_vanish hχcs
    ((((cχ.mul cL).mul cf).mul (cs cg)).mul cE) fun x hx => by simp [TL, (hv x hx).1]
  have iQ1 : Integrable Q1 volume := integrable_of_vanish hχcs
    (((cdbχ.mul cf).mul (cs ch)).mul cE) fun x hx => by simp [Q1, (hv x hx).2.1]
  have iQ2 : Integrable Q2 volume := integrable_of_vanish hχcs
    (((cχ.mul cdbf).mul (cs ch)).mul cE) fun x hx => by simp [Q2, (hv x hx).1]
  have hχstar : ∀ x, star (χc x) = χc x := fun x => Complex.conj_ofReal (χ x)
  have hEstar : ∀ x, star (wE φ x) = wE φ x := fun x => Complex.conj_ofReal _
  have dχ : ∀ x, DifferentiableAt ℝ χc x := fun x => (hχ1.differentiable one_ne_zero) x
  have e1 : (∫ x, (χ x : ℂ) * deltaW φ j f x * star (deltaW φ k g x) * (Real.exp (-φ x) : ℂ)) =
      ∫ x, deltaW φ j f x * star (B1 x) * wE φ x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show χc x * deltaW φ j f x * star (deltaW φ k g x) * wE φ x =
      deltaW φ j f x * star (χc x * deltaW φ k g x) * wE φ x
    rw [star_mul', hχstar]; ring
  have e2 : (∫ x, f x * star (dbarPartial j B1 x) * wE φ x) =
      (∫ x, Td x) + (∫ x, Th x) - ∫ x, TL x := by
    rw [← integral_add (f := Td) (g := Th) iTd iTh,
      ← integral_sub (f := fun x => Td x + Th x) (g := TL) (iTd.add iTh) iTL]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hd : DifferentiableAt ℝ (deltaW φ k g) x := (hδg.differentiable one_ne_zero) x
    show f x * star (dbarPartial j (fun y => χc y * deltaW φ k g y) x) * wE φ x =
      dPartial j χc x * f x * star (deltaW φ k g x) * wE φ x +
        χc x * f x * star (deltaW φ k h x) * wE φ x -
        χc x * ddbarTest φ j k x * f x * star (g x) * wE φ x
    rw [dbarPartial_mul (f := χc) (g := deltaW φ k g) (dχ x) hd,
      dbarPartial_deltaW φ hφ g hg j k x, star_add, star_mul', star_mul', star_sub, star_mul',
      star_star, hχstar, star_dbarPartial_ofReal χ j x]
    ring
  have W2' : (∫ x, star (deltaW φ k h x * star (B2 x) * wE φ x)) =
      -∫ x, star (h x * star (dbarPartial k B2 x) * wE φ x) := by
    have h1 : ∀ F : Cn n → ℂ, (∫ x, star (F x)) = star (∫ x, F x) := fun F => integral_conj
    rw [h1, h1, W2, star_neg]
  have e3 : (∫ x, Th x) = -((∫ x, Q1 x) + ∫ x, Q2 x) := by
    rw [← integral_add (f := Q1) (g := Q2) iQ1 iQ2]
    have a1 : (∫ x, Th x) = ∫ x, star (deltaW φ k h x * star (B2 x) * wE φ x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show χc x * f x * star (deltaW φ k h x) * wE φ x =
        star (deltaW φ k h x * star (χc x * f x) * wE φ x)
      rw [star_mul', star_mul', star_star, hEstar]; ring
    have a2 : (∫ x, star (h x * star (dbarPartial k B2 x) * wE φ x)) = ∫ x, (Q1 x + Q2 x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hdf : DifferentiableAt ℝ f x := (hf1.differentiable one_ne_zero) x
      show star (h x * star (dbarPartial k (fun y => χc y * f y) x) * wE φ x) =
        dbarPartial k χc x * f x * star (h x) * wE φ x +
          χc x * dbarPartial k f x * star (h x) * wE φ x
      rw [dbarPartial_mul (f := χc) (g := f) (dχ x) hdf, star_mul', star_mul', star_star, hEstar]
      ring
    rw [a1, W2', a2]
  rw [e1, W1, e2, e3]
  show -(((∫ x, Td x) + -((∫ x, Q1 x) + ∫ x, Q2 x)) - ∫ x, TL x) =
    (∫ x, Q2 x) + (∫ x, TL x) + (∫ x, Q1 x) - ∫ x, Td x
  ring

end CConvexGromov.Standard.Mkh
