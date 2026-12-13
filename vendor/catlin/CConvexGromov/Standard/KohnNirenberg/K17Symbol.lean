import CConvexGromov.Standard.KohnNirenberg.K1Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.17, part 1: the symbol estimate

`m_δ(ξ) = f_δ(ξ')` with `f_δ(y) = (1+|y|²)^{s/2} (1+δ(1+|y|²))^{-1/2}`.
* `k17_f_sub_le`: `|f_δ(p+q) - f_δ(p)| ≤ 2 (1+|q|)³ (1+|p|²)^{(s-1)/2}` (mean value theorem
 along the segment, `|∇f_δ(y)| ≤ (1+|y|²)^{(s-1)/2}`, and Peetre's inequality);
* `k17_symbol_sub_le`: `|m_δ(ξ) - m_δ(ξ-ζ)| ≤ 2 (1+|ζ|)³ (1+|(ξ-ζ)'|²)^{(s-1)/2}`, uniformly in
 `δ ≥ 0`;
* `k17_symbol_sub_le_one`, `k17_symbol_sub_inner_le`, `k17_symbol_sub_inner_le'`: the three
 pointwise bounds used for the three commutator estimates.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory
open scoped ENNReal InnerProductSpace

variable {n : ℕ}

lemma k17_tanPart_sub (e ξ ζ : Cn n) : tanPart e (ξ - ζ) = tanPart e ξ - tanPart e ζ := by
  unfold tanPart
  rw [inner_sub_left, sub_smul]
  abel

lemma k17_inner_tanPart_e {e : Cn n} (he : ‖e‖ = 1) (ξ : Cn n) :
    inner ℝ (tanPart e ξ) e = 0 := by
  unfold tanPart
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  ring

lemma k17_norm_tanPart_le {e : Cn n} (he : ‖e‖ = 1) (ξ : Cn n) : ‖tanPart e ξ‖ ≤ ‖ξ‖ := by
  have h0 : inner ℝ (tanPart e ξ) (inner ℝ ξ e • e) = 0 := by
    rw [real_inner_smul_right, k17_inner_tanPart_e he, mul_zero]
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  have h2 : tanPart e ξ + inner ℝ ξ e • e = ξ := by
    unfold tanPart
    abel
  rw [h2] at h1
  nlinarith [norm_nonneg (tanPart e ξ), norm_nonneg ξ, mul_self_nonneg ‖inner ℝ ξ e • e‖]

lemma k17_inner_tanPart {e v : Cn n} (hv : inner ℝ v e = 0) (ξ : Cn n) :
    inner ℝ v (tanPart e ξ) = inner ℝ v ξ := by
  unfold tanPart
  rw [inner_sub_right, real_inner_smul_right, hv, mul_zero, sub_zero]

/-- `f_δ(y) = (1+|y|²)^{s/2} (1+δ(1+|y|²))^{-1/2}`, so that `m_δ(ξ) = f_δ(ξ')`. -/
noncomputable def k17f (s δ : ℝ) (y : Cn n) : ℝ :=
  (1 + ‖y‖ ^ 2) ^ (s / 2) * (1 + δ * (1 + ‖y‖ ^ 2)) ^ (-(1 / 2 : ℝ))

lemma k17_tanSymbol_eq (e : Cn n) (s δ : ℝ) (ξ : Cn n) :
    tanSymbol e s δ ξ = k17f s δ (tanPart e ξ) := rfl

/-- The derivative of `g(q) = q^{s/2} (1+δq)^{-1/2}`. -/
noncomputable def k17gd (s δ q : ℝ) : ℝ :=
  s / 2 * q ^ (s / 2 - 1) * (1 + δ * q) ^ (-(1 / 2 : ℝ)) +
    q ^ (s / 2) * (δ * (-(1 / 2 : ℝ)) * (1 + δ * q) ^ (-(1 / 2 : ℝ) - 1))

lemma k17_g_hasDerivAt {s δ q : ℝ} (hq : 0 < q) (hδ : 0 ≤ δ) :
    HasDerivAt (fun q : ℝ => q ^ (s / 2) * (1 + δ * q) ^ (-(1 / 2 : ℝ))) (k17gd s δ q) q := by
  have h1 : HasDerivAt (fun q : ℝ => q ^ (s / 2)) (s / 2 * q ^ (s / 2 - 1)) q :=
    Real.hasDerivAt_rpow_const (Or.inl hq.ne')
  have hu : HasDerivAt (fun q : ℝ => 1 + δ * q) δ q := by
    simpa using ((hasDerivAt_id q).const_mul δ).const_add 1
  have hu0 : 1 + δ * q ≠ 0 := by
    have : 0 ≤ δ * q := mul_nonneg hδ hq.le
    linarith
  have h2 : HasDerivAt (fun q : ℝ => (1 + δ * q) ^ (-(1 / 2 : ℝ)))
      (δ * (-(1 / 2 : ℝ)) * (1 + δ * q) ^ (-(1 / 2 : ℝ) - 1)) q :=
    hu.rpow_const (Or.inl hu0)
  exact h1.mul h2

lemma k17_gd_le {s δ q : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hδ : 0 ≤ δ) (hq : 1 ≤ q) :
    |k17gd s δ q| ≤ q ^ (s / 2 - 1) / 2 := by
  unfold k17gd
  have hq0 : 0 < q := by linarith
  have hdq : 0 ≤ δ * q := mul_nonneg hδ hq0.le
  set u := 1 + δ * q with hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  set A := q ^ (s / 2 - 1) with hA
  set B := u ^ (-(1 / 2 : ℝ)) with hB
  have hA0 : 0 < A := Real.rpow_pos_of_pos hq0 _
  have hB0 : 0 < B := Real.rpow_pos_of_pos hu0 _
  have hB1 : B ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
  have e1 : q ^ (s / 2) = A * q := by
    rw [hA, Real.rpow_sub_one hq0.ne']
    field_simp
  have e2 : u ^ (-(1 / 2 : ℝ) - 1) = B / u := by
    rw [hB, Real.rpow_sub_one hu0.ne']
  have hexpr : s / 2 * A * B + A * q * (δ * (-(1 / 2 : ℝ)) * (B / u)) =
      A * B / 2 * (s - δ * q / u) := by
    field_simp
    ring
  rw [e1, e2, hexpr, abs_mul, abs_of_pos (by positivity : 0 < A * B / 2)]
  have ht0 : 0 ≤ δ * q / u := div_nonneg hdq hu0.le
  have ht1 : δ * q / u ≤ 1 := by rw [div_le_one hu0]; linarith
  have habs : |s - δ * q / u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc A * B / 2 * |s - δ * q / u| ≤ A * 1 / 2 * 1 := by gcongr
    _ = A / 2 := by ring

lemma k17_norm_le_rpow_half (y : Cn n) : ‖y‖ ≤ (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  have := Real.abs_le_sqrt (x := ‖y‖) (y := 1 + ‖y‖ ^ 2) (by linarith)
  rwa [abs_of_nonneg (norm_nonneg y)] at this

lemma k17_hasFDerivAt_f {s δ : ℝ} (hδ : 0 ≤ δ) (y : Cn n) :
    ∃ L : Cn n →L[ℝ] ℝ, HasFDerivAt (k17f s δ) L y ∧
      ‖L‖ ≤ |k17gd s δ (1 + ‖y‖ ^ 2)| * (2 * ‖y‖) := by
  have hQ : HasFDerivAt (fun y : Cn n => 1 + ‖y‖ ^ 2)
      (2 • ((innerSL ℝ) y).comp (ContinuousLinearMap.id ℝ (Cn n))) y :=
    ((hasFDerivAt_id y).norm_sq).const_add 1
  have hg := k17_g_hasDerivAt (s := s) (q := 1 + ‖y‖ ^ 2) (by positivity) hδ
  have e : k17f s δ = (fun q : ℝ => q ^ (s / 2) * (1 + δ * q) ^ (-(1 / 2 : ℝ))) ∘
      (fun y : Cn n => 1 + ‖y‖ ^ 2) := rfl
  refine ⟨k17gd s δ (1 + ‖y‖ ^ 2) • (2 • ((innerSL ℝ) y).comp (ContinuousLinearMap.id ℝ (Cn n))),
    e ▸ hg.comp_hasFDerivAt y hQ, ?_⟩
  rw [norm_smul, Real.norm_eq_abs]
  gcongr
  refine norm_nsmul_le.trans ?_
  push_cast
  gcongr
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [innerSL_apply_norm]
  exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg y)).trans
    (le_of_eq (mul_one _))

lemma k17_norm_fderiv_le {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hδ : 0 ≤ δ) (y : Cn n) :
    |k17gd s δ (1 + ‖y‖ ^ 2)| * (2 * ‖y‖) ≤ (1 + ‖y‖ ^ 2) ^ ((s - 1) / 2) := by
  have hq : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  have hq0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by linarith
  calc |k17gd s δ (1 + ‖y‖ ^ 2)| * (2 * ‖y‖)
      ≤ (1 + ‖y‖ ^ 2) ^ (s / 2 - 1) / 2 * (2 * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) := by
        gcongr
        · exact k17_gd_le hs0 hs1 hδ hq
        · exact k17_norm_le_rpow_half y
    _ = (1 + ‖y‖ ^ 2) ^ (s / 2 - 1) * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by ring
    _ = (1 + ‖y‖ ^ 2) ^ ((s - 1) / 2) := by
        rw [← Real.rpow_add hq0]
        congr 1
        ring

/-- Peetre: `(1+|y|²)^{(s-1)/2} ≤ 2 (1+|y-p|²) (1+|p|²)^{(s-1)/2}` for `s ≤ 1`. -/
lemma k17_peetre {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (y p : Cn n) :
    (1 + ‖y‖ ^ 2) ^ ((s - 1) / 2) ≤ 2 * (1 + ‖y - p‖ ^ 2) * (1 + ‖p‖ ^ 2) ^ ((s - 1) / 2) := by
  set r : ℝ := (1 - s) / 2 with hr
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hr1 : r ≤ 1 := by rw [hr]; linarith
  have hexp : (s - 1) / 2 = -r := by rw [hr]; ring
  rw [hexp]
  set Y : ℝ := 1 + ‖y‖ ^ 2 with hY
  set P : ℝ := 1 + ‖p‖ ^ 2 with hP
  set A : ℝ := 1 + ‖y - p‖ ^ 2 with hA
  have hY0 : 0 < Y := by positivity
  have hP0 : 0 < P := by positivity
  have hA1 : 1 ≤ A := by nlinarith [sq_nonneg ‖y - p‖]
  have hkey : P ≤ 2 * A * Y := by
    have h1 : ‖p‖ ≤ ‖y‖ + ‖y - p‖ := by
      calc ‖p‖ = ‖y - (y - p)‖ := by congr 1; abel
        _ ≤ ‖y‖ + ‖y - p‖ := norm_sub_le _ _
    have h2 : ‖p‖ ^ 2 ≤ (‖y‖ + ‖y - p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖y‖ - ‖y - p‖), mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg ‖y - p‖),
      norm_nonneg y, norm_nonneg (y - p)]
  have hPr : 0 < P ^ r := Real.rpow_pos_of_pos hP0 r
  have hYr : 0 < Y ^ r := Real.rpow_pos_of_pos hY0 r
  have hpow : P ^ r ≤ (2 * A) ^ r * Y ^ r := by
    rw [← Real.mul_rpow (by positivity) hY0.le]
    exact Real.rpow_le_rpow hP0.le hkey hr0
  have h2A : (2 * A) ^ r ≤ 2 * A := by
    calc (2 * A) ^ r ≤ (2 * A) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hr1
      _ = 2 * A := Real.rpow_one _
  rw [Real.rpow_neg hY0.le, Real.rpow_neg hP0.le]
  calc (Y ^ r)⁻¹ = P ^ r / Y ^ r * (P ^ r)⁻¹ := by field_simp
    _ ≤ (2 * A) ^ r * (P ^ r)⁻¹ := by
        gcongr
        rw [div_le_iff₀ hYr]
        exact hpow
    _ ≤ 2 * A * (P ^ r)⁻¹ := by gcongr

/-- The mean value estimate for `f_δ`, uniformly in `δ ≥ 0`. -/
theorem k17_f_sub_le {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hδ : 0 ≤ δ) (p q : Cn n) :
    |k17f s δ (p + q) - k17f s δ p| ≤ 2 * (1 + ‖q‖) ^ 3 * (1 + ‖p‖ ^ 2) ^ ((s - 1) / 2) := by
  choose L hL hLn using fun y : Cn n => k17_hasFDerivAt_f (s := s) hδ y
  have hmem : ∀ y ∈ segment ℝ p (p + q), ‖y - p‖ ≤ ‖q‖ := by
    intro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg q) hθ.2
  have hbound : ∀ y ∈ segment ℝ p (p + q),
      ‖L y‖ ≤ 2 * (1 + ‖q‖ ^ 2) * (1 + ‖p‖ ^ 2) ^ ((s - 1) / 2) := by
    intro y hy
    refine (hLn y).trans ((k17_norm_fderiv_le hs0 hs1 hδ y).trans ?_)
    refine (k17_peetre hs0 hs1 y p).trans ?_
    gcongr
    exact hmem y hy
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (hL y).hasFDerivWithinAt) hbound (convex_segment p (p + q))
    (left_mem_segment ℝ p (p + q)) (right_mem_segment ℝ p (p + q))
  rw [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  refine hmvt.trans ?_
  have hX : 0 ≤ (1 + ‖p‖ ^ 2) ^ ((s - 1) / 2) := by positivity
  have hq : (1 + ‖q‖ ^ 2) * ‖q‖ ≤ (1 + ‖q‖) ^ 3 := by
    nlinarith [norm_nonneg q, sq_nonneg ‖q‖, pow_nonneg (norm_nonneg q) 3]
  calc 2 * (1 + ‖q‖ ^ 2) * (1 + ‖p‖ ^ 2) ^ ((s - 1) / 2) * ‖q‖
      = 2 * ((1 + ‖q‖ ^ 2) * ‖q‖) * (1 + ‖p‖ ^ 2) ^ ((s - 1) / 2) := by ring
    _ ≤ 2 * (1 + ‖q‖) ^ 3 * (1 + ‖p‖ ^ 2) ^ ((s - 1) / 2) := by gcongr

/-- The symbol estimate: `|m_δ(ξ) - m_δ(ξ-ζ)| ≤ 2 (1+|ζ|)³ (1+|(ξ-ζ)'|²)^{(s-1)/2}`. -/
theorem k17_symbol_sub_le {e : Cn n} (he : ‖e‖ = 1) {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hδ : 0 ≤ δ) (ξ ζ : Cn n) :
    |tanSymbol e s δ ξ - tanSymbol e s δ (ξ - ζ)| ≤
      2 * (1 + ‖ζ‖) ^ 3 * (1 + ‖tanPart e (ξ - ζ)‖ ^ 2) ^ ((s - 1) / 2) := by
  rw [k17_tanSymbol_eq, k17_tanSymbol_eq]
  have hξ : tanPart e ξ = tanPart e (ξ - ζ) + tanPart e ζ := by
    rw [k17_tanPart_sub]
    abel
  rw [hξ]
  refine (k17_f_sub_le hs0 hs1 hδ _ _).trans ?_
  gcongr
  exact k17_norm_tanPart_le he ζ

/-- (for `[Λ, χ]`) `|m_δ(ξ) - m_δ(ξ-ζ)| ≤ 2 (1+|ζ|)³`. -/
theorem k17_symbol_sub_le_one {e : Cn n} (he : ‖e‖ = 1) {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hδ : 0 ≤ δ) (ξ ζ : Cn n) :
    |tanSymbol e s δ ξ - tanSymbol e s δ (ξ - ζ)| ≤ 2 * (1 + ‖ζ‖) ^ 3 := by
  refine (k17_symbol_sub_le he hs0 hs1 hδ ξ ζ).trans ?_
  have h1 : (1 + ‖tanPart e (ξ - ζ)‖ ^ 2) ^ ((s - 1) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖tanPart e (ξ - ζ)‖])
      (by linarith)
  calc 2 * (1 + ‖ζ‖) ^ 3 * (1 + ‖tanPart e (ξ - ζ)‖ ^ 2) ^ ((s - 1) / 2)
      ≤ 2 * (1 + ‖ζ‖) ^ 3 * 1 := by gcongr
    _ = 2 * (1 + ‖ζ‖) ^ 3 := mul_one _

/-- (for `[Λ, χ] ∂_v`) `|m_δ(ξ) - m_δ(ξ-ζ)| |⟨v, ξ-ζ⟩| ≤ 2 (1+|ζ|)³ |v| (1+|(ξ-ζ)'|²)^{s/2}`. -/
theorem k17_symbol_sub_inner_le {e : Cn n} (he : ‖e‖ = 1) {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hδ : 0 ≤ δ) {v : Cn n} (hv : inner ℝ v e = 0) (ξ ζ : Cn n) :
    |tanSymbol e s δ ξ - tanSymbol e s δ (ξ - ζ)| * |inner ℝ v (ξ - ζ)| ≤
      2 * (1 + ‖ζ‖) ^ 3 * ‖v‖ * (1 + ‖tanPart e (ξ - ζ)‖ ^ 2) ^ (s / 2) := by
  set Q : ℝ := 1 + ‖tanPart e (ξ - ζ)‖ ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  have hin : |inner ℝ v (ξ - ζ)| ≤ ‖v‖ * Q ^ (1 / 2 : ℝ) := by
    rw [← k17_inner_tanPart hv]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (k17_norm_le_rpow_half _) (norm_nonneg v))
  calc |tanSymbol e s δ ξ - tanSymbol e s δ (ξ - ζ)| * |inner ℝ v (ξ - ζ)|
      ≤ (2 * (1 + ‖ζ‖) ^ 3 * Q ^ ((s - 1) / 2)) * (‖v‖ * Q ^ (1 / 2 : ℝ)) :=
        mul_le_mul (k17_symbol_sub_le he hs0 hs1 hδ ξ ζ) hin (abs_nonneg _) (by positivity)
    _ = 2 * (1 + ‖ζ‖) ^ 3 * ‖v‖ * (Q ^ ((s - 1) / 2) * Q ^ (1 / 2 : ℝ)) := by ring
    _ = 2 * (1 + ‖ζ‖) ^ 3 * ‖v‖ * Q ^ (s / 2) := by
        rw [← Real.rpow_add hQ0]
        congr 2
        ring

/-- (for `∂_v [Λ, χ]`) `|m_δ(ξ) - m_δ(ξ-ζ)| |⟨v, ξ⟩| ≤ 2 (1+|ζ|)⁴ |v| (1+|(ξ-ζ)'|²)^{s/2}`. -/
theorem k17_symbol_sub_inner_le' {e : Cn n} (he : ‖e‖ = 1) {s δ : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hδ : 0 ≤ δ) {v : Cn n} (hv : inner ℝ v e = 0) (ξ ζ : Cn n) :
    |tanSymbol e s δ ξ - tanSymbol e s δ (ξ - ζ)| * |inner ℝ v ξ| ≤
      2 * (1 + ‖ζ‖) ^ 4 * ‖v‖ * (1 + ‖tanPart e (ξ - ζ)‖ ^ 2) ^ (s / 2) := by
  set Q : ℝ := 1 + ‖tanPart e (ξ - ζ)‖ ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  have hQ1 : 1 ≤ Q ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg ‖tanPart e (ξ - ζ)‖]) (by norm_num)
  have hin : |inner ℝ v ξ| ≤ ‖v‖ * ((1 + ‖ζ‖) * Q ^ (1 / 2 : ℝ)) := by
    have e1 : inner ℝ v ξ = inner ℝ v (tanPart e (ξ - ζ)) + inner ℝ v ζ := by
      rw [k17_inner_tanPart hv, ← inner_add_right, sub_add_cancel]
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have h1 := (abs_real_inner_le_norm v (tanPart e (ξ - ζ))).trans
      (mul_le_mul_of_nonneg_left (k17_norm_le_rpow_half (tanPart e (ξ - ζ))) (norm_nonneg v))
    have h2 := abs_real_inner_le_norm v ζ
    have h3 : ‖v‖ * ‖ζ‖ ≤ ‖v‖ * (‖ζ‖ * Q ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (norm_nonneg ζ) hQ1) (norm_nonneg v)
    nlinarith
  calc |tanSymbol e s δ ξ - tanSymbol e s δ (ξ - ζ)| * |inner ℝ v ξ|
      ≤ (2 * (1 + ‖ζ‖) ^ 3 * Q ^ ((s - 1) / 2)) * (‖v‖ * ((1 + ‖ζ‖) * Q ^ (1 / 2 : ℝ))) :=
        mul_le_mul (k17_symbol_sub_le he hs0 hs1 hδ ξ ζ) hin (abs_nonneg _) (by positivity)
    _ = 2 * (1 + ‖ζ‖) ^ 4 * ‖v‖ * (Q ^ ((s - 1) / 2) * Q ^ (1 / 2 : ℝ)) := by ring
    _ = 2 * (1 + ‖ζ‖) ^ 4 * ‖v‖ * Q ^ (s / 2) := by
        rw [← Real.rpow_add hQ0]
        congr 2
        ring

end CConvexGromov.Standard.KohnNirenberg
