import CConvexGromov.Paper.S18.Lem_18_27_11

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The coefficient classes of the hard block (blueprint K2.7, K2.11, K2.12; audit T4)

* `IsTanCoeffInv e a`: `a = a₀ + a₁` with `a₀ ∈ ℂ` and `a₁` smooth, `e`-invariant and vanishing for
 large `|x'|` (the class `𝒜_e` of K2.7). Equivalently (`isTanCoeffInv_iff`): `a` is smooth,
 `e`-invariant and constant for large `|x'|`. It is a subclass of `IsTanCoeff e` (`= 𝒜_e + 𝒮`,
 which contains `𝒜 = 𝒜_e + C_c^∞`).
* Both classes are closed under constants, sums, finite sums, scalar multiples, products, complex
 conjugation and directional derivatives; `IsTanCoeffInv` also under inverses of nonvanishing
 elements and under `|a|²`. All derivatives of all orders of an element are bounded; the
 elements have temperate growth (`IsTanCoeffInv.hasTemperateGrowth`), which gives
 `IsTanCoeffInv · 𝒮 ⊂ 𝒮`.
* For shear data `S` with `c_k = S.coeffC k`: `|c|² = S.cNormSq`, `β_k = S.beta k = c_k/|c|²`,
 `b_k = S.bcoef k = c̄_k/|c|²`, `N_{jk} = S.Ncoef j k = c_j c̄_k/|c|²`; all of them (and their
 conjugates) are in `IsTanCoeffInv S.e`; and the pointwise identities of K2.11, K2.12 and the
 audit §3.4, written with explicit sums.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff SchwartzMap

variable {n : ℕ}

/-! ### Functions that are `e`-invariant and constant for large `|x'|` -/

section Invariant

variable {F : Type*}

/-- An `e`-invariant function only depends on the tangential part. -/
theorem k2c_apply_tanPart {e : Cn n} {g : Cn n → F}
    (hinv : ∀ (x : Cn n) (t : ℝ), g (x + t • e) = g x) (x : Cn n) : g (tanPart e x) = g x := by
  rw [tanPart, sub_eq_add_neg, ← neg_smul, hinv]

/-- A continuous `e`-invariant function that is constant for large `|x'|` is bounded. -/
theorem k2c_bounded [NormedAddCommGroup F] {e : Cn n} {g : Cn n → F} (hg : Continuous g)
    (hinv : ∀ (x : Cn n) (t : ℝ), g (x + t • e) = g x) {R : ℝ} {c : F}
    (hR : ∀ x, R ≤ ‖tanPart e x‖ → g x = c) : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Cn n) R).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C ‖c‖, fun x => ?_⟩
  by_cases h : R ≤ ‖tanPart e x‖
  · rw [hR x h]; exact le_max_right _ _
  · rw [← k2c_apply_tanPart hinv x]
    refine (hC _ ?_).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff]
    exact (not_le.mp h).le

/-- Constant for `|x'| ≥ R` means locally constant where `|x'| > R`. -/
theorem k2c_eventuallyEq_far [TopologicalSpace F] {e : Cn n} {g : Cn n → F} {R : ℝ} {c : F}
    (hR : ∀ x, R ≤ ‖tanPart e x‖ → g x = c) {x : Cn n} (hx : R < ‖tanPart e x‖) :
    g =ᶠ[𝓝 x] fun _ => c :=
  Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_tanPart e).norm).mem_nhds hx)
    fun y hy => hR y (le_of_lt hy)

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The iterated derivatives of an `e`-invariant function are `e`-invariant. -/
theorem k2c_iteratedFDeriv_add {e : Cn n} {g : Cn n → F}
    (hinv : ∀ (x : Cn n) (t : ℝ), g (x + t • e) = g x) (m : ℕ) (x : Cn n) (t : ℝ) :
    iteratedFDeriv ℝ m g (x + t • e) = iteratedFDeriv ℝ m g x := by
  have hfun : (fun z => g (z + t • e)) = g := funext fun z => hinv z t
  rw [← iteratedFDeriv_comp_add_right, hfun]

/-- The iterated derivatives of a function that is constant for `|x'| ≥ R` are constant for
`|x'| ≥ R + 1`. -/
theorem k2c_iteratedFDeriv_far {e : Cn n} {g : Cn n → F} {R : ℝ} {c : F}
    (hR : ∀ x, R ≤ ‖tanPart e x‖ → g x = c) (m : ℕ) (x : Cn n) (hx : R + 1 ≤ ‖tanPart e x‖) :
    iteratedFDeriv ℝ m g x = iteratedFDeriv ℝ m (fun _ : Cn n => c) 0 := by
  rw [((k2c_eventuallyEq_far hR (by linarith)).iteratedFDeriv ℝ m).eq_of_nhds]
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun _ : Cn n => c) m x 0
  rw [zero_add] at h
  exact h.symm

end Invariant

theorem k2c_contDiff_star {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => star (f x)) := by
  have h : (fun x => star (f x)) = fun x => Complex.conjCLE (f x) := by
    funext x; rw [Complex.conjCLE_apply, Complex.star_def]
  rw [h]
  exact Complex.conjCLE.contDiff.comp hf

theorem k2c_mul_star (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  rfl

/-! ### The class `𝒜_e` -/

/-- `IsTanCoeffInv e a`: `a = a₀ + a₁` with `a₀` a constant and `a₁` smooth, invariant along `e`
and vanishing for large `|x'|` (the class `𝒜_e` of K2.7; `IsTanCoeff` with zero Schwartz part). -/
def IsTanCoeffInv (e : Cn n) (a : Cn n → ℂ) : Prop :=
  ∃ (a₀ : ℂ) (a₁ : Cn n → ℂ), ContDiff ℝ ∞ a₁ ∧
    (∀ (x : Cn n) (t : ℝ), a₁ (x + t • e) = a₁ x) ∧
    (∃ R : ℝ, ∀ x, R ≤ ‖tanPart e x‖ → a₁ x = 0) ∧
    ∀ x, a x = a₀ + a₁ x

/-- `a ∈ 𝒜_e` iff `a` is smooth, `e`-invariant and constant for large `|x'|`. -/
theorem isTanCoeffInv_iff {e : Cn n} {a : Cn n → ℂ} :
    IsTanCoeffInv e a ↔ ContDiff ℝ ∞ a ∧ (∀ (x : Cn n) (t : ℝ), a (x + t • e) = a x) ∧
      ∃ (a₀ : ℂ) (R : ℝ), ∀ x, R ≤ ‖tanPart e x‖ → a x = a₀ := by
  constructor
  · rintro ⟨a₀, a₁, hsm, hinv, ⟨R, hR⟩, hdec⟩
    have ha : a = fun x => a₀ + a₁ x := funext hdec
    subst ha
    exact ⟨contDiff_const.add hsm, fun x t => by simp only [hinv], a₀, R,
      fun x hx => by simp [hR x hx]⟩
  · rintro ⟨hsm, hinv, a₀, R, hR⟩
    exact ⟨a₀, fun x => a x - a₀, hsm.sub contDiff_const, fun x t => by simp only [hinv],
      ⟨R, fun x hx => by simp [hR x hx]⟩, fun x => by ring⟩

namespace IsTanCoeffInv

variable {e : Cn n} {a b : Cn n → ℂ}

theorem contDiff (ha : IsTanCoeffInv e a) : ContDiff ℝ ∞ a := (isTanCoeffInv_iff.mp ha).1

theorem continuous (ha : IsTanCoeffInv e a) : Continuous a := ha.contDiff.continuous

theorem invariant (ha : IsTanCoeffInv e a) (x : Cn n) (t : ℝ) : a (x + t • e) = a x :=
  (isTanCoeffInv_iff.mp ha).2.1 x t

theorem far (ha : IsTanCoeffInv e a) : ∃ (a₀ : ℂ) (R : ℝ), ∀ x, R ≤ ‖tanPart e x‖ → a x = a₀ :=
  (isTanCoeffInv_iff.mp ha).2.2

theorem isTanCoeff (ha : IsTanCoeffInv e a) : IsTanCoeff e a := by
  obtain ⟨a₀, a₁, h1, h2, h3, h4⟩ := ha
  exact ⟨a₀, a₁, 0, h1, h2, h3, fun x => by simp [h4 x]⟩

theorem congr (ha : IsTanCoeffInv e a) (hab : ∀ x, a x = b x) : IsTanCoeffInv e b := by
  have : a = b := funext hab
  exact this ▸ ha

theorem const (e : Cn n) (c : ℂ) : IsTanCoeffInv e (fun _ => c) :=
  isTanCoeffInv_iff.mpr ⟨contDiff_const, fun _ _ => rfl, c, 0, fun _ _ => rfl⟩

theorem add (ha : IsTanCoeffInv e a) (hb : IsTanCoeffInv e b) :
    IsTanCoeffInv e (fun x => a x + b x) := by
  obtain ⟨h1, h2, a₀, R, hR⟩ := isTanCoeffInv_iff.mp ha
  obtain ⟨h1', h2', b₀, R', hR'⟩ := isTanCoeffInv_iff.mp hb
  exact isTanCoeffInv_iff.mpr ⟨h1.add h1', fun x t => by simp only [h2, h2'], a₀ + b₀,
    max R R', fun x hx => by
      simp only [hR x ((le_max_left _ _).trans hx), hR' x ((le_max_right _ _).trans hx)]⟩

theorem mul (ha : IsTanCoeffInv e a) (hb : IsTanCoeffInv e b) :
    IsTanCoeffInv e (fun x => a x * b x) := by
  obtain ⟨h1, h2, a₀, R, hR⟩ := isTanCoeffInv_iff.mp ha
  obtain ⟨h1', h2', b₀, R', hR'⟩ := isTanCoeffInv_iff.mp hb
  exact isTanCoeffInv_iff.mpr ⟨h1.mul h1', fun x t => by simp only [h2, h2'], a₀ * b₀,
    max R R', fun x hx => by
      simp only [hR x ((le_max_left _ _).trans hx), hR' x ((le_max_right _ _).trans hx)]⟩

theorem const_mul (c : ℂ) (ha : IsTanCoeffInv e a) : IsTanCoeffInv e (fun x => c * a x) :=
  (const e c).mul ha

theorem neg (ha : IsTanCoeffInv e a) : IsTanCoeffInv e (fun x => -a x) :=
  (ha.const_mul (-1)).congr fun x => by ring

theorem sub (ha : IsTanCoeffInv e a) (hb : IsTanCoeffInv e b) :
    IsTanCoeffInv e (fun x => a x - b x) :=
  (ha.add hb.neg).congr fun x => by ring

theorem star (ha : IsTanCoeffInv e a) : IsTanCoeffInv e (fun x => star (a x)) := by
  obtain ⟨h1, h2, a₀, R, hR⟩ := isTanCoeffInv_iff.mp ha
  exact isTanCoeffInv_iff.mpr ⟨k2c_contDiff_star h1, fun x t => by simp only [h2],
    Star.star a₀, R, fun x hx => by simp only [hR x hx]⟩

theorem sum {ι : Type*} (s : Finset ι) {a : ι → Cn n → ℂ}
    (h : ∀ i ∈ s, IsTanCoeffInv e (a i)) : IsTanCoeffInv e (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const e 0).congr fun x => by simp
  | insert i s hi ih =>
    have h1 : IsTanCoeffInv e (a i) := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr fun x => by rw [Finset.sum_insert hi]

/-- Inverse of a nonvanishing element. (No lower bound and no condition on `e` is needed: the
far-out value of `a⁻¹` is `a₀⁻¹`.) -/
theorem inv (ha : IsTanCoeffInv e a) (h0 : ∀ x, a x ≠ 0) : IsTanCoeffInv e (fun x => (a x)⁻¹) := by
  obtain ⟨h1, h2, a₀, R, hR⟩ := isTanCoeffInv_iff.mp ha
  exact isTanCoeffInv_iff.mpr ⟨h1.inv h0, fun x t => by simp only [h2], a₀⁻¹, R,
    fun x hx => by simp only [hR x hx]⟩

/-- Inverse of an element bounded below by `κ > 0`. -/
theorem inv_of_le {κ : ℝ} (hκ : 0 < κ) (ha : IsTanCoeffInv e a) (hle : ∀ x, κ ≤ ‖a x‖) :
    IsTanCoeffInv e (fun x => (a x)⁻¹) :=
  ha.inv fun x h => by have := hle x; rw [h, norm_zero] at this; linarith

theorem div (ha : IsTanCoeffInv e a) (hb : IsTanCoeffInv e b) (h0 : ∀ x, b x ≠ 0) :
    IsTanCoeffInv e (fun x => a x / b x) :=
  (ha.mul (hb.inv h0)).congr fun _ => (div_eq_mul_inv _ _).symm

/-- `|a|²` (as a complex function). -/
theorem normSq (ha : IsTanCoeffInv e a) : IsTanCoeffInv e (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ)) :=
  (ha.mul ha.star).congr fun x => k2c_mul_star (a x)

/-- `∑_i |a_i|²` (as a complex function). -/
theorem sum_normSq {ι : Type*} (s : Finset ι) {a : ι → Cn n → ℂ}
    (h : ∀ i ∈ s, IsTanCoeffInv e (a i)) :
    IsTanCoeffInv e (fun x => ((∑ i ∈ s, ‖a i x‖ ^ 2 : ℝ) : ℂ)) :=
  (sum s fun i hi => (h i hi).normSq).congr fun x => by push_cast; rfl

/-- `∂_v a ∈ 𝒜_e` (with constant part `0`). -/
theorem fderiv_apply (ha : IsTanCoeffInv e a) (v : Cn n) :
    IsTanCoeffInv e (fun x => fderiv ℝ a x v) := by
  obtain ⟨h1, h2, a₀, R, hR⟩ := isTanCoeffInv_iff.mp ha
  refine isTanCoeffInv_iff.mpr ⟨(ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp
    (h1.fderiv_right (m := ∞) (by simp)), fun x t => by
      simp only [k11_fderiv_add_of_invariant h2], 0, R + 1, fun x hx => ?_⟩
  rw [(k2c_eventuallyEq_far hR (by linarith)).fderiv_eq]
  simp

/-- `∂_e a = 0`. -/
theorem fderiv_apply_self (ha : IsTanCoeffInv e a) (x : Cn n) : fderiv ℝ a x e = 0 :=
  k11_fderiv_apply_eq_zero_of_invariant ha.invariant (ha.contDiff.differentiable (by simp) x)

/-- Every iterated derivative is bounded. -/
theorem bounded_iteratedFDeriv (ha : IsTanCoeffInv e a) (m : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m a x‖ ≤ C := by
  obtain ⟨h1, h2, a₀, R, hR⟩ := isTanCoeffInv_iff.mp ha
  exact k2c_bounded (h1.continuous_iteratedFDeriv (mod_cast le_top))
    (k2c_iteratedFDeriv_add h2 m) (k2c_iteratedFDeriv_far hR m)

theorem hasTemperateGrowth (ha : IsTanCoeffInv e a) : Function.HasTemperateGrowth a :=
  ⟨ha.contDiff, fun m => by
    obtain ⟨C, hC⟩ := ha.bounded_iteratedFDeriv m
    exact ⟨0, C, fun x => by simpa using hC x⟩⟩

end IsTanCoeffInv

/-! ### The class `IsTanCoeff` (`= 𝒜_e + 𝒮`) -/

/-- `IsTanCoeff e a` iff `a = A + s` with `A ∈ 𝒜_e` and `s` Schwartz. -/
theorem isTanCoeff_iff {e : Cn n} {a : Cn n → ℂ} :
    IsTanCoeff e a ↔ ∃ (A : Cn n → ℂ) (s : 𝓢(Cn n, ℂ)), IsTanCoeffInv e A ∧
      ∀ x, a x = A x + s x := by
  constructor
  · rintro ⟨a₀, a₁, a₂, h1, h2, h3, h4⟩
    exact ⟨fun x => a₀ + a₁ x, a₂, ⟨a₀, a₁, h1, h2, h3, fun x => rfl⟩, h4⟩
  · rintro ⟨A, s, ⟨a₀, a₁, h1, h2, h3, h4⟩, h⟩
    exact ⟨a₀, a₁, s, h1, h2, h3, fun x => by rw [h x, h4 x]⟩

/-- Multiplication of a Schwartz function by a function of temperate growth. -/
theorem k2c_schwartz_mul {g : Cn n → ℂ} (hg : Function.HasTemperateGrowth g) (s : 𝓢(Cn n, ℂ)) :
    ∃ t : 𝓢(Cn n, ℂ), ∀ x, t x = g x * s x :=
  ⟨SchwartzMap.smulLeftCLM ℂ g s, fun x => by
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]⟩

namespace IsTanCoeff

variable {e : Cn n} {a b : Cn n → ℂ}

theorem congr (ha : IsTanCoeff e a) (hab : ∀ x, a x = b x) : IsTanCoeff e b := by
  have : a = b := funext hab
  exact this ▸ ha

theorem of_schwartz (e : Cn n) (f : 𝓢(Cn n, ℂ)) : IsTanCoeff e f :=
  isTanCoeff_iff.mpr ⟨fun _ => 0, f, IsTanCoeffInv.const e 0, fun x => by simp⟩

/-- `C_c^∞ ⊂ IsTanCoeff`. -/
theorem of_hasCompactSupport (e : Cn n) {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : IsTanCoeff e f :=
  of_schwartz e (hc.toSchwartzMap hf)

theorem const (e : Cn n) (c : ℂ) : IsTanCoeff e (fun _ => c) := (IsTanCoeffInv.const e c).isTanCoeff

theorem add (ha : IsTanCoeff e a) (hb : IsTanCoeff e b) : IsTanCoeff e (fun x => a x + b x) := by
  obtain ⟨A, s, hA, has⟩ := isTanCoeff_iff.mp ha
  obtain ⟨B, t, hB, hbt⟩ := isTanCoeff_iff.mp hb
  exact isTanCoeff_iff.mpr ⟨fun x => A x + B x, s + t, hA.add hB, fun x => by
    rw [has, hbt, add_apply]; ring⟩

theorem const_mul (c : ℂ) (ha : IsTanCoeff e a) : IsTanCoeff e (fun x => c * a x) := by
  obtain ⟨A, s, hA, has⟩ := isTanCoeff_iff.mp ha
  exact isTanCoeff_iff.mpr ⟨fun x => c * A x, c • s, hA.const_mul c, fun x => by
    rw [has, smul_apply, smul_eq_mul]; ring⟩

theorem neg (ha : IsTanCoeff e a) : IsTanCoeff e (fun x => -a x) :=
  (ha.const_mul (-1)).congr fun x => by ring

theorem sub (ha : IsTanCoeff e a) (hb : IsTanCoeff e b) : IsTanCoeff e (fun x => a x - b x) :=
  (ha.add hb.neg).congr fun x => by ring

theorem star (ha : IsTanCoeff e a) : IsTanCoeff e (fun x => star (a x)) := by
  obtain ⟨A, s, hA, has⟩ := isTanCoeff_iff.mp ha
  refine isTanCoeff_iff.mpr ⟨fun x => Star.star (A x),
    SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) s, hA.star, fun x => ?_⟩
  rw [has, SchwartzMap.postcompCLM_apply, star_add]
  rfl

/-- `IsTanCoeff` is an algebra: `(A + s)(B + t) = AB + (A t + B s + s t)`, and `A t`, `B s`,
`s t` are Schwartz since `A`, `B`, `s` have temperate growth. -/
theorem mul (ha : IsTanCoeff e a) (hb : IsTanCoeff e b) : IsTanCoeff e (fun x => a x * b x) := by
  obtain ⟨A, s, hA, has⟩ := isTanCoeff_iff.mp ha
  obtain ⟨B, t, hB, hbt⟩ := isTanCoeff_iff.mp hb
  obtain ⟨u₁, hu₁⟩ := k2c_schwartz_mul hA.hasTemperateGrowth t
  obtain ⟨u₂, hu₂⟩ := k2c_schwartz_mul hB.hasTemperateGrowth s
  obtain ⟨u₃, hu₃⟩ := k2c_schwartz_mul s.hasTemperateGrowth t
  refine isTanCoeff_iff.mpr ⟨fun x => A x * B x, u₁ + u₂ + u₃, hA.mul hB, fun x => ?_⟩
  rw [has, hbt, add_apply, add_apply, hu₁, hu₂, hu₃]
  ring

theorem sum {ι : Type*} (s : Finset ι) {a : ι → Cn n → ℂ}
    (h : ∀ i ∈ s, IsTanCoeff e (a i)) : IsTanCoeff e (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const e 0).congr fun x => by simp
  | insert i s hi ih =>
    have h1 : IsTanCoeff e (a i) := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr fun x => by rw [Finset.sum_insert hi]

theorem contDiff (ha : IsTanCoeff e a) : ContDiff ℝ ∞ a := by
  obtain ⟨A, s, hA, has⟩ := isTanCoeff_iff.mp ha
  have : a = fun x => A x + s x := funext has
  rw [this]
  exact hA.contDiff.add (s.smooth ⊤)

theorem continuous (ha : IsTanCoeff e a) : Continuous a := ha.contDiff.continuous

/-- `∂_v a ∈ IsTanCoeff` (with constant part `0`). -/
theorem fderiv_apply (ha : IsTanCoeff e a) (v : Cn n) :
    IsTanCoeff e (fun x => fderiv ℝ a x v) := by
  obtain ⟨A, s, hA, has⟩ := isTanCoeff_iff.mp ha
  have hfun : a = fun x => A x + s x := funext has
  refine isTanCoeff_iff.mpr ⟨fun x => fderiv ℝ A x v,
    SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ v) (SchwartzMap.fderivCLM ℝ (Cn n) ℂ s),
    hA.fderiv_apply v, fun x => ?_⟩
  rw [SchwartzMap.postcompCLM_apply, SchwartzMap.fderivCLM_apply, hfun,
    fderiv_fun_add (hA.contDiff.differentiable (by simp) x) (s.differentiableAt)]
  rfl

/-- Every iterated derivative is bounded. -/
theorem bounded_iteratedFDeriv (ha : IsTanCoeff e a) (m : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m a x‖ ≤ C := by
  obtain ⟨A, s, hA, has⟩ := isTanCoeff_iff.mp ha
  have hfun : a = fun x => A x + s x := funext has
  obtain ⟨C, hC⟩ := hA.bounded_iteratedFDeriv m
  refine ⟨C + SchwartzMap.seminorm ℝ 0 m s, fun x => ?_⟩
  rw [hfun]
  show ‖iteratedFDeriv ℝ m (A + ⇑s) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hA.contDiff.contDiffAt.of_le (mod_cast le_top))
    ((s.smooth ⊤).contDiffAt.of_le (mod_cast le_top))]
  have hs := SchwartzMap.le_seminorm ℝ 0 m s x
  rw [pow_zero, one_mul] at hs
  exact (norm_add_le _ _).trans (add_le_add (hC x) hs)

theorem hasTemperateGrowth (ha : IsTanCoeff e a) : Function.HasTemperateGrowth a :=
  ⟨ha.contDiff, fun m => by
    obtain ⟨C, hC⟩ := ha.bounded_iteratedFDeriv m
    exact ⟨0, C, fun x => by simpa using hC x⟩⟩

/-- `a` is bounded. -/
theorem bounded (ha : IsTanCoeff e a) : ∃ M : ℝ, ∀ x, ‖a x‖ ≤ M := by
  obtain ⟨C, hC⟩ := ha.bounded_iteratedFDeriv 0
  exact ⟨C, fun x => by simpa only [norm_iteratedFDeriv_zero] using hC x⟩

/-- `Da` is bounded. -/
theorem bounded_fderiv (ha : IsTanCoeff e a) : ∃ L : ℝ, ∀ x, ‖fderiv ℝ a x‖ ≤ L := by
  obtain ⟨C, hC⟩ := ha.bounded_iteratedFDeriv 1
  refine ⟨C, fun x => ?_⟩
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := a) (x := x) (n := 0)
  rw [norm_iteratedFDeriv_zero] at h
  rw [h]
  exact hC x

end IsTanCoeff

/-- `Schwartz · IsTanCoeff ⊂ Schwartz`. -/
theorem IsTanCoeff.exists_schwartz_mul {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeff e a)
    (s : 𝓢(Cn n, ℂ)) : ∃ t : 𝓢(Cn n, ℂ), ∀ x, t x = a x * s x :=
  k2c_schwartz_mul ha.hasTemperateGrowth s

/-! ### Pointwise vector and 2-form algebra (K2.11 (i)–(iii)) -/

/-- K2.11(i): `a⌟(b∧y) = (a·b) y − (a·y) b`, with `(b∧y)_{jk} = b_j y_k − b_k y_j` and
`(a⌟Θ)_k = ∑_j a_j Θ_{jk}` (bilinear, no conjugation). -/
theorem k2c_contract_wedge (a b y : Fin n → ℂ) (k : Fin n) :
    ∑ j, a j * (b j * y k - b k * y j) = (∑ j, a j * b j) * y k - (∑ j, a j * y j) * b k := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

/-- K2.11(ii): `a·(a⌟Θ) = 0` for antisymmetric `Θ`. -/
theorem k2c_dot_contract_self (a : Fin n → ℂ) (Θ : Fin n → Fin n → ℂ)
    (hΘ : ∀ j k, Θ k j = -Θ j k) : ∑ k, a k * ∑ j, a j * Θ j k = 0 := by
  have h : ∑ k, a k * ∑ j, a j * Θ j k = -∑ k, a k * ∑ j, a j * Θ j k := by
    simp only [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hΘ j k]
    ring
  linear_combination (1 / 2 : ℂ) * h

/-- K2.11(iii): `(a∧y)·Θ = y·(a⌟Θ)` for antisymmetric `Θ`, the pairing of 2-forms being over
`j < k`. -/
theorem k2c_wedge_dot (a y : Fin n → ℂ) (Θ : Fin n → Fin n → ℂ) (hΘ : ∀ j k, Θ k j = -Θ j k) :
    ∑ j, ∑ k ∈ Finset.Ioi j, (a j * y k - a k * y j) * Θ j k = ∑ k, y k * ∑ j, a j * Θ j k := by
  have hdiag : ∀ j, Θ j j = 0 := fun j => by linear_combination (1 / 2 : ℂ) * hΘ j j
  have h1 : ∀ j, ∑ k ∈ Finset.Ioi j, (a j * y k - a k * y j) * Θ j k =
      ∑ k, (if j < k then a j * y k * Θ j k else 0) -
        ∑ k, (if j < k then a k * y j * Θ j k else 0) := by
    intro j
    rw [← Finset.sum_sub_distrib, ← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  simp only [h1, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j k => if j < k then a k * y j * Θ j k else 0),
    ← Finset.sum_sub_distrib]
  have h2 : ∑ k, y k * ∑ j, a j * Θ j k = ∑ j, ∑ k, a j * y k * Θ j k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · simp only [hjk, lt_asymm hjk, ↓reduceIte, sub_zero]
  · simp only [lt_irrefl, ↓reduceIte, hdiag]
    ring
  · simp only [hjk, lt_asymm hjk, ↓reduceIte, hΘ j k]
    ring

/-! ### The coefficients of shear data -/

namespace ShearData

variable (S : ShearData n)

/-- `|c|²(x) = ∑_k |c_k(x)|²`. -/
noncomputable def cNormSq (x : Cn n) : ℝ := ∑ k, ‖S.coeffC k x‖ ^ 2

/-- `β_k = c_k / |c|²`. -/
noncomputable def beta (k : Fin n) (x : Cn n) : ℂ := S.coeffC k x / (S.cNormSq x : ℂ)

/-- `b_k = c̄_k / |c|²` (`b = β̄`). -/
noncomputable def bcoef (k : Fin n) (x : Cn n) : ℂ := star (S.coeffC k x) / (S.cNormSq x : ℂ)

/-- `N_{jk} = c_j c̄_k / |c|²` (`N = c c^* / |c|²`, so `N z = β (c^*·z)`). -/
noncomputable def Ncoef (j k : Fin n) (x : Cn n) : ℂ :=
  S.coeffC j x * star (S.coeffC k x) / (S.cNormSq x : ℂ)

theorem quarter_le_cNormSq (x : Cn n) : (1 / 4 : ℝ) ≤ S.cNormSq x :=
  (CConvexGromov.Paper.lem_18_27_11 S).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x

theorem cNormSq_pos (x : Cn n) : 0 < S.cNormSq x :=
  lt_of_lt_of_le (by norm_num) (S.quarter_le_cNormSq x)

theorem cNormSq_ne_zero (x : Cn n) : (S.cNormSq x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (S.cNormSq_pos x).ne'

/-! #### Membership in `𝒜_e` -/

theorem isTanCoeffInv_coeffC (k : Fin n) : IsTanCoeffInv S.e (S.coeffC k) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsm, hinv, ⟨R, hR⟩, _, _⟩ :=
    CConvexGromov.Paper.lem_18_27_11 S
  exact isTanCoeffInv_iff.mpr ⟨hsm k, hinv k, dbarNormalCoeff S.e k, R, hR k⟩

theorem isTanCoeffInv_star_coeffC (k : Fin n) :
    IsTanCoeffInv S.e (fun x => star (S.coeffC k x)) :=
  (S.isTanCoeffInv_coeffC k).star

theorem isTanCoeffInv_cNormSq : IsTanCoeffInv S.e (fun x => (S.cNormSq x : ℂ)) :=
  IsTanCoeffInv.sum_normSq Finset.univ fun k _ => S.isTanCoeffInv_coeffC k

theorem isTanCoeffInv_inv_cNormSq : IsTanCoeffInv S.e (fun x => (S.cNormSq x : ℂ)⁻¹) :=
  S.isTanCoeffInv_cNormSq.inv S.cNormSq_ne_zero

theorem isTanCoeffInv_beta (k : Fin n) : IsTanCoeffInv S.e (S.beta k) :=
  (S.isTanCoeffInv_coeffC k).div S.isTanCoeffInv_cNormSq S.cNormSq_ne_zero

theorem isTanCoeffInv_bcoef (k : Fin n) : IsTanCoeffInv S.e (S.bcoef k) :=
  (S.isTanCoeffInv_star_coeffC k).div S.isTanCoeffInv_cNormSq S.cNormSq_ne_zero

theorem isTanCoeffInv_Ncoef (j k : Fin n) : IsTanCoeffInv S.e (S.Ncoef j k) :=
  ((S.isTanCoeffInv_coeffC j).mul (S.isTanCoeffInv_star_coeffC k)).div S.isTanCoeffInv_cNormSq
    S.cNormSq_ne_zero

theorem isTanCoeffInv_star_Ncoef (j k : Fin n) :
    IsTanCoeffInv S.e (fun x => star (S.Ncoef j k x)) :=
  (S.isTanCoeffInv_Ncoef j k).star

/-! #### Pointwise algebra (K2.11(iv), K2.12, audit §3.4) -/

variable (x : Cn n)

/-- `c·c̄ = |c|²`. -/
theorem sum_coeffC_mul_star :
    ∑ k, S.coeffC k x * star (S.coeffC k x) = (S.cNormSq x : ℂ) := by
  rw [cNormSq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => k2c_mul_star _

/-- `c^*·c = |c|²`. -/
theorem sum_star_coeffC_mul :
    ∑ k, star (S.coeffC k x) * S.coeffC k x = (S.cNormSq x : ℂ) := by
  rw [← S.sum_coeffC_mul_star x]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem star_cNormSq : star (S.cNormSq x : ℂ) = (S.cNormSq x : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

theorem beta_mul_cNormSq (k : Fin n) : S.beta k x * (S.cNormSq x : ℂ) = S.coeffC k x := by
  rw [beta, div_mul_cancel₀ _ (S.cNormSq_ne_zero x)]

theorem bcoef_mul_cNormSq (k : Fin n) :
    S.bcoef k x * (S.cNormSq x : ℂ) = star (S.coeffC k x) := by
  rw [bcoef, div_mul_cancel₀ _ (S.cNormSq_ne_zero x)]

/-- `b = β̄`. -/
theorem bcoef_eq_star_beta (k : Fin n) : S.bcoef k x = star (S.beta k x) := by
  rw [bcoef, beta, star_div₀, S.star_cNormSq]

/-- `N_{jk} = β_j c̄_k`. -/
theorem Ncoef_eq_beta_mul (j k : Fin n) :
    S.Ncoef j k x = S.beta j x * star (S.coeffC k x) := by
  rw [Ncoef, beta]; ring

/-- `N_{jk} = c_j b_k`. -/
theorem Ncoef_eq_mul_bcoef (j k : Fin n) : S.Ncoef j k x = S.coeffC j x * S.bcoef k x := by
  rw [Ncoef, bcoef]; ring

/-- `N^* = N` (pointwise Hermitian); equivalently `N^t = N̄`. -/
theorem star_Ncoef (j k : Fin n) : star (S.Ncoef j k x) = S.Ncoef k j x := by
  rw [Ncoef, Ncoef, star_div₀, star_mul, star_star, S.star_cNormSq, mul_comm]

/-- `c^*·β = 1`. -/
theorem sum_star_coeffC_mul_beta : ∑ k, star (S.coeffC k x) * S.beta k x = 1 := by
  have h : ∑ k, star (S.coeffC k x) * S.beta k x =
      (∑ k, star (S.coeffC k x) * S.coeffC k x) / (S.cNormSq x : ℂ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [beta]; ring
  rw [h, S.sum_star_coeffC_mul, div_self (S.cNormSq_ne_zero x)]

/-- `c·b = 1`. -/
theorem sum_coeffC_mul_bcoef : ∑ k, S.coeffC k x * S.bcoef k x = 1 := by
  have h : ∑ k, S.coeffC k x * S.bcoef k x =
      (∑ k, S.coeffC k x * star (S.coeffC k x)) / (S.cNormSq x : ℂ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [bcoef]; ring
  rw [h, S.sum_coeffC_mul_star, div_self (S.cNormSq_ne_zero x)]

/-- `β·y = (c·y)/|c|²`. -/
theorem sum_beta_mul (y : Fin n → ℂ) :
    ∑ k, S.beta k x * y k = (∑ k, S.coeffC k x * y k) / (S.cNormSq x : ℂ) := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by rw [beta]; ring

/-- `b·y = (c^*·y)/|c|²`. -/
theorem sum_bcoef_mul (y : Fin n → ℂ) :
    ∑ k, S.bcoef k x * y k = (∑ k, star (S.coeffC k x) * y k) / (S.cNormSq x : ℂ) := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by rw [bcoef]; ring

/-- `(N z)_j = β_j (c^*·z)`. -/
theorem sum_Ncoef_mul (j : Fin n) (z : Fin n → ℂ) :
    ∑ k, S.Ncoef j k x * z k = S.beta j x * ∑ k, star (S.coeffC k x) * z k := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Ncoef, beta]; ring

/-- `(N̄ y)_j = c̄_j (c·y)/|c|² = b_j (c·y)`. -/
theorem sum_star_Ncoef_mul (j : Fin n) (y : Fin n → ℂ) :
    ∑ k, star (S.Ncoef j k x) * y k = S.bcoef j x * ∑ k, S.coeffC k x * y k := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [S.star_Ncoef, Ncoef, bcoef]; ring

/-- `N c = c`, i.e. `(I − N) c = 0`. -/
theorem sum_Ncoef_mul_coeffC (j : Fin n) :
    ∑ k, S.Ncoef j k x * S.coeffC k x = S.coeffC j x := by
  rw [S.sum_Ncoef_mul x j (fun k => S.coeffC k x), S.sum_star_coeffC_mul, S.beta_mul_cNormSq]

/-- `N̄ c̄ = c̄`, i.e. `(I − N̄) c̄ = 0`. -/
theorem sum_star_Ncoef_mul_star_coeffC (j : Fin n) :
    ∑ k, star (S.Ncoef j k x) * star (S.coeffC k x) = star (S.coeffC j x) := by
  rw [S.sum_star_Ncoef_mul x j (fun k => star (S.coeffC k x)), S.sum_coeffC_mul_star,
    S.bcoef_mul_cNormSq]

/-- `c^* N = c^*`. -/
theorem sum_star_coeffC_mul_Ncoef (k : Fin n) :
    ∑ j, star (S.coeffC j x) * S.Ncoef j k x = star (S.coeffC k x) := by
  have h : ∑ j, star (S.coeffC j x) * S.Ncoef j k x =
      (∑ j, star (S.coeffC j x) * S.coeffC j x) * S.bcoef k x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [S.Ncoef_eq_mul_bcoef]; ring
  rw [h, S.sum_star_coeffC_mul, mul_comm, S.bcoef_mul_cNormSq]

/-- `c N̄ = c`. -/
theorem sum_coeffC_mul_star_Ncoef (k : Fin n) :
    ∑ j, S.coeffC j x * star (S.Ncoef j k x) = S.coeffC k x := by
  have h : ∑ j, S.coeffC j x * star (S.Ncoef j k x) =
      (∑ j, S.coeffC j x * star (S.coeffC j x)) * S.beta k x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [S.star_Ncoef, S.Ncoef_eq_beta_mul]; ring
  rw [h, S.sum_coeffC_mul_star, mul_comm, S.beta_mul_cNormSq]

/-- `N² = N`, i.e. `(I − N) N = 0`. -/
theorem sum_Ncoef_mul_Ncoef (j k : Fin n) :
    ∑ l, S.Ncoef j l x * S.Ncoef l k x = S.Ncoef j k x := by
  rw [S.sum_Ncoef_mul x j (fun l => S.Ncoef l k x), S.sum_star_coeffC_mul_Ncoef,
    S.Ncoef_eq_beta_mul]

/-- `c^*·((I − N) z) = 0`. -/
theorem sum_star_coeffC_mul_sub_Ncoef (z : Fin n → ℂ) :
    ∑ j, star (S.coeffC j x) * (z j - ∑ k, S.Ncoef j k x * z k) = 0 := by
  have h : ∑ j, star (S.coeffC j x) * ∑ k, S.Ncoef j k x * z k =
      ∑ k, star (S.coeffC k x) * z k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← S.sum_star_coeffC_mul_Ncoef x k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, h, sub_self]

/-- `c·((I − N̄) y) = 0`. -/
theorem sum_coeffC_mul_sub_star_Ncoef (y : Fin n → ℂ) :
    ∑ j, S.coeffC j x * (y j - ∑ k, star (S.Ncoef j k x) * y k) = 0 := by
  have h : ∑ j, S.coeffC j x * ∑ k, star (S.Ncoef j k x) * y k = ∑ k, S.coeffC k x * y k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← S.sum_coeffC_mul_star_Ncoef x k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, h, sub_self]

/-- Audit §3.4: `c⌟(c̄∧γ) = |c|² γ − (c·γ) c̄`. -/
theorem sum_coeffC_mul_wedge_star (γ : Fin n → ℂ) (k : Fin n) :
    ∑ j, S.coeffC j x * (star (S.coeffC j x) * γ k - star (S.coeffC k x) * γ j) =
      (S.cNormSq x : ℂ) * γ k - (∑ j, S.coeffC j x * γ j) * star (S.coeffC k x) := by
  rw [k2c_contract_wedge (fun j => S.coeffC j x) (fun j => star (S.coeffC j x)) γ k,
    S.sum_coeffC_mul_star]

/-- Audit §3.4: `c·(c⌟Θ) = 0` for antisymmetric `Θ`. -/
theorem sum_coeffC_mul_contract (Θ : Fin n → Fin n → ℂ) (hΘ : ∀ j k, Θ k j = -Θ j k) :
    ∑ k, S.coeffC k x * ∑ j, S.coeffC j x * Θ j k = 0 :=
  k2c_dot_contract_self (fun j => S.coeffC j x) Θ hΘ

end ShearData

end CConvexGromov.Standard.KohnNirenberg
