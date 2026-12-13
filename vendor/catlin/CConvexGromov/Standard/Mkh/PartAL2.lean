-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.PartAForms
import Mathlib.MeasureTheory.Function.L2Space

/-!
# `L²` limits with common compact support and limits of the twisted integrals
(Part A of the plan `mkh`)

* `L2Lim S p p₀`: `p m → p₀` in `L²(ℂⁿ)`, all functions in `L²` and vanishing outside `S`;
* `RLim F F₀`: `F m`, `F₀` integrable and `∫ F m → ∫ F₀`;
* `twisted_limit`: the four integrals of the twisted inequality are continuous along `L²` limits.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

variable {n q : ℕ}

/-- `p m → p₀` in `L²`, with all functions in `L²` and vanishing outside `S`. -/
def L2Lim (S : Set (Cn n)) (p : ℕ → Cn n → ℂ) (p₀ : Cn n → ℂ) : Prop :=
  (∀ m, MemLp (p m) 2 volume) ∧ MemLp p₀ 2 volume ∧ (∀ m x, x ∉ S → p m x = 0) ∧
    (∀ x, x ∉ S → p₀ x = 0) ∧
    Tendsto (fun m => eLpNorm (fun x => p m x - p₀ x) 2 volume) atTop (𝓝 0)

lemma memLp_star {f : Cn n → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun x => star (f x)) 2 volume :=
  MemLp.of_le_mul (c := 1) hf (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp)

namespace L2Lim

variable {S : Set (Cn n)} {p p' : ℕ → Cn n → ℂ} {p₀ p₀' : Cn n → ℂ}

lemma zero (S : Set (Cn n)) : L2Lim S (fun _ _ => 0) (fun _ => 0) :=
  ⟨fun _ => MemLp.zero, MemLp.zero, fun _ _ _ => rfl, fun _ _ => rfl, by simp⟩

lemma add (hp : L2Lim S p p₀) (hq : L2Lim S p' p₀') :
    L2Lim S (fun m x => p m x + p' m x) (fun x => p₀ x + p₀' x) := by
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hp
  obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := hq
  refine ⟨fun m => (hp1 m).add (hq1 m), hp2.add hq2,
    fun m x hx => by simp [hp3 m x hx, hq3 m x hx], fun x hx => by simp [hp4 x hx, hq4 x hx], ?_⟩
  have hb : ∀ m, eLpNorm (fun x => p m x + p' m x - (p₀ x + p₀' x)) 2 volume ≤
      eLpNorm (fun x => p m x - p₀ x) 2 volume + eLpNorm (fun x => p' m x - p₀' x) 2 volume := by
    intro m
    have e : (fun x => p m x + p' m x - (p₀ x + p₀' x)) =
        (fun x => p m x - p₀ x) + (fun x => p' m x - p₀' x) := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [e]
    exact eLpNorm_add_le ((hp1 m).sub hp2).aestronglyMeasurable
      ((hq1 m).sub hq2).aestronglyMeasurable (by norm_num)
  have h0 : Tendsto (fun m => eLpNorm (fun x => p m x - p₀ x) 2 volume +
      eLpNorm (fun x => p' m x - p₀' x) 2 volume) atTop (𝓝 0) := by
    simpa using hp5.add hq5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hb

lemma sum {ι : Type*} (s : Finset ι) {p : ι → ℕ → Cn n → ℂ} {p₀ : ι → Cn n → ℂ}
    (h : ∀ i ∈ s, L2Lim S (p i) (p₀ i)) :
    L2Lim S (fun m x => ∑ i ∈ s, p i m x) (fun x => ∑ i ∈ s, p₀ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L2Lim.zero S
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma mul_cont (hp : L2Lim S p p₀) (hS : IsCompact S) {c : Cn n → ℂ} (hc : Continuous c) :
    L2Lim S (fun m x => c x * p m x) (fun x => c x * p₀ x) := by
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hp
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  have hb : ∀ f : Cn n → ℂ, (∀ x, x ∉ S → f x = 0) → ∀ x, ‖c x * f x‖ ≤ M * ‖f x‖ := by
    intro f hf x
    by_cases hx : x ∈ S
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
    · simp [hf x hx]
  refine ⟨fun m => MemLp.of_le_mul (hp1 m) (hc.aestronglyMeasurable.mul (hp1 m).aestronglyMeasurable)
      (Eventually.of_forall (hb _ (hp3 m))),
    MemLp.of_le_mul hp2 (hc.aestronglyMeasurable.mul hp2.aestronglyMeasurable) (Eventually.of_forall (hb _ hp4)),
    fun m x hx => by simp [hp3 m x hx], fun x hx => by simp [hp4 x hx], ?_⟩
  have hb2 : ∀ m, eLpNorm (fun x => c x * p m x - c x * p₀ x) 2 volume ≤
      ENNReal.ofReal M * eLpNorm (fun x => p m x - p₀ x) 2 volume := by
    intro m
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => ?_) 2
    have h := hb (fun x => p m x - p₀ x) (fun x hx => by simp [hp3 m x hx, hp4 x hx]) x
    simpa [mul_sub] using h
  have h0 : Tendsto (fun m => ENNReal.ofReal M * eLpNorm (fun x => p m x - p₀ x) 2 volume)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hp5 (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hb2

lemma coord {ι : Type*} {T : (ι → ℂ) → ℂ} (hT : IsCoord T) (hS : IsCompact S)
    {p : ℕ → ι → Cn n → ℂ} {p₀ : ι → Cn n → ℂ} (h : ∀ i, L2Lim S (fun m => p m i) (p₀ i)) :
    L2Lim S (fun m x => T (fun i => p m i x)) (fun x => T (fun i => p₀ i x)) := by
  rcases hT with h0 | ⟨c, i, hc⟩
  · simp only [h0]
    exact L2Lim.zero S
  · simp only [hc]
    exact (h i).mul_cont hS (continuous_const (y := c))

lemma integrable_mul_star {f g : Cn n → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => f x * star (g x)) volume :=
  MemLp.integrable_mul hf (memLp_star hg)

lemma tendsto_integral (hp : L2Lim S p p₀) (hq : L2Lim S p' p₀') :
    Tendsto (fun m => ∫ x, p m x * star (p' m x)) atTop (𝓝 (∫ x, p₀ x * star (p₀' x))) := by
  obtain ⟨hp1, hp2, -, -, hp5⟩ := hp
  obtain ⟨hq1, hq2, -, -, hq5⟩ := hq
  have hP : Tendsto (fun m => (hp1 m).toLp (p m)) atTop (𝓝 (hp2.toLp p₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' p hp1 p₀ hp2).mpr hp5
  have hQ : Tendsto (fun m => (hq1 m).toLp (p' m)) atTop (𝓝 (hq2.toLp p₀')) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' p' hq1 p₀' hq2).mpr hq5
  have key : ∀ (f g : Cn n → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume),
      (∫ x, f x * star (g x)) = ⟪hg.toLp g, hf.toLp f⟫_ℂ := by
    intro f g hf hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp [RCLike.inner_apply]
  simp only [key _ _ (hp1 _) (hq1 _), key _ _ hp2 hq2]
  exact hQ.inner hP

end L2Lim

/-- `F m` and `F₀` are integrable and `∫ F m → ∫ F₀`. -/
def RLim (F : ℕ → Cn n → ℝ) (F₀ : Cn n → ℝ) : Prop :=
  (∀ m, Integrable (F m) volume) ∧ Integrable F₀ volume ∧
    Tendsto (fun m => ∫ x, F m x) atTop (𝓝 (∫ x, F₀ x))

namespace RLim

variable {F F' : ℕ → Cn n → ℝ} {F₀ F₀' : Cn n → ℝ}

lemma zero : RLim (n := n) (fun _ _ => 0) (fun _ => 0) :=
  ⟨fun _ => integrable_zero _ _ _, integrable_zero _ _ _, by simp⟩

lemma add (h : RLim F F₀) (h' : RLim F' F₀') :
    RLim (fun m x => F m x + F' m x) (fun x => F₀ x + F₀' x) := by
  refine ⟨fun m => (h.1 m).add (h'.1 m), h.2.1.add h'.2.1, ?_⟩
  have e : ∀ m, (∫ x, F m x + F' m x) = (∫ x, F m x) + ∫ x, F' m x :=
    fun m => integral_add (h.1 m) (h'.1 m)
  simp only [e, integral_add h.2.1 h'.2.1]
  exact h.2.2.add h'.2.2

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → Cn n → ℝ} {F₀ : ι → Cn n → ℝ}
    (h : ∀ i ∈ s, RLim (F i) (F₀ i)) :
    RLim (fun m x => ∑ i ∈ s, F i m x) (fun x => ∑ i ∈ s, F₀ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RLim.zero (n := n)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma congr (h : RLim F F₀) (e : ∀ m x, F' m x = F m x) (e₀ : ∀ x, F₀' x = F₀ x) :
    RLim F' F₀' := by
  have e1 : F' = F := funext fun m => funext fun x => e m x
  have e2 : F₀' = F₀ := funext e₀
  rw [e1, e2]
  exact h

lemma of_L2 {S : Set (Cn n)} {p p' : ℕ → Cn n → ℂ} {p₀ p₀' : Cn n → ℂ}
    (hp : L2Lim S p p₀) (hq : L2Lim S p' p₀') :
    RLim (fun m x => (p m x * star (p' m x)).re) (fun x => (p₀ x * star (p₀' x)).re) := by
  have re_int : ∀ G : Cn n → ℂ, Integrable G volume → ∫ x, (G x).re = (∫ x, G x).re :=
    fun G hG => by simpa using Complex.reCLM.integral_comp_comm hG
  have i1 : ∀ m, Integrable (fun x => p m x * star (p' m x)) volume :=
    fun m => L2Lim.integrable_mul_star (hp.1 m) (hq.1 m)
  have i0 : Integrable (fun x => p₀ x * star (p₀' x)) volume :=
    L2Lim.integrable_mul_star hp.2.1 hq.2.1
  refine ⟨fun m => Complex.reCLM.integrable_comp (i1 m), Complex.reCLM.integrable_comp i0, ?_⟩
  simp only [re_int _ (i1 _), re_int _ i0]
  exact (Complex.continuous_re.tendsto _).comp (hp.tendsto_integral hq)

end RLim

lemma re_ofReal_mul_mul_star (t : ℝ) (z : ℂ) : ((t : ℂ) * z * star z).re = t * ‖z‖ ^ 2 := by
  rw [mul_assoc, Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma re_combo (a e : ℝ) (p1 p2 w w' : ℂ) :
    (a * (p1 * w * star w').re - (p2 * w * star w').re) * e =
      ((((a * e : ℝ) : ℂ) * p1 - ((e : ℝ) : ℂ) * p2) * w * star w').re := by
  have h : (((a * e : ℝ) : ℂ) * p1 - ((e : ℝ) : ℂ) * p2) * w * star w' =
      ((a * e : ℝ) : ℂ) * (p1 * w * star w') - ((e : ℝ) : ℂ) * (p2 * w * star w') := by ring
  rw [h, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

/-- The four integrals of the twisted inequality converge along `L²` limits `V m → V₀`,
`F m → F₀`, `Θ m → Θ₀` with common compact support (`F` plays the role of `∂̄V` and `Θ` of `ϑV`). -/
theorem twisted_limit {S : Set (Cn n)} (hS : IsCompact S) (φ a : Cn n → ℝ)
    (hφ : ContDiff ℝ 2 φ) (ha : ContDiff ℝ 2 a)
    (V : ℕ → CForm n (q + 1)) (V₀ : CForm n (q + 1))
    (F : ℕ → CForm n (q + 1 + 1)) (F₀ : CForm n (q + 1 + 1))
    (Θ : ℕ → CForm n q) (Θ₀ : CForm n q)
    (hV : ∀ I, L2Lim S (fun m => V m I) (V₀ I)) (hF : ∀ J, L2Lim S (fun m => F m J) (F₀ J))
    (hΘ : ∀ K, L2Lim S (fun m => Θ m K) (Θ₀ K)) :
    Tendsto (fun m => ∫ x, (a x * leviC φ (V m) x - leviC a (V m) x) * Real.exp (-φ x)) atTop
        (𝓝 (∫ x, (a x * leviC φ V₀ x - leviC a V₀ x) * Real.exp (-φ x))) ∧
      Tendsto (fun m => ∫ x, (∑ K : MultiIdx n q, contrC a (V m) K x *
          star (Θ m K x + contrC φ (V m) K x)).re * Real.exp (-φ x)) atTop
        (𝓝 (∫ x, (∑ K : MultiIdx n q, contrC a V₀ K x *
          star (Θ₀ K x + contrC φ V₀ K x)).re * Real.exp (-φ x))) ∧
      Tendsto (fun m => ∫ x, a x * (∑ J : MultiIdx n (q + 1 + 1), ‖F m J x‖ ^ 2) *
          Real.exp (-φ x)) atTop
        (𝓝 (∫ x, a x * (∑ J : MultiIdx n (q + 1 + 1), ‖F₀ J x‖ ^ 2) * Real.exp (-φ x))) ∧
      Tendsto (fun m => ∫ x, a x * (∑ K : MultiIdx n q, ‖Θ m K x + contrC φ (V m) K x‖ ^ 2) *
          Real.exp (-φ x)) atTop
        (𝓝 (∫ x, a x * (∑ K : MultiIdx n q, ‖Θ₀ K x + contrC φ V₀ K x‖ ^ 2) *
          Real.exp (-φ x))) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have ce : Continuous (fun x => ((Real.exp (-φ x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have cae : Continuous (fun x => ((a x * Real.exp (-φ x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (ha.continuous.mul (Real.continuous_exp.comp hφ.continuous.neg))
  have hW : ∀ (j : Fin n) (K : MultiIdx n q), L2Lim S (fun m => cext (V m) j K) (cext V₀ j K) :=
    fun j K => L2Lim.coord (isCoord_formCoeffExt j K) hS hV
  have hA : ∀ (b : Cn n → ℝ), ContDiff ℝ 1 b → ∀ K : MultiIdx n q,
      L2Lim S (fun m => contrC b (V m) K) (contrC b V₀ K) := fun b hb K =>
    L2Lim.sum Finset.univ fun j _ =>
      (hW j K).mul_cont hS (continuous_dPartial (contDiff_ofReal hb) j)
  have hT : ∀ K : MultiIdx n q, L2Lim S (fun m x => Θ m K x + contrC φ (V m) K x)
      (fun x => Θ₀ K x + contrC φ V₀ K x) := fun K => (hΘ K).add (hA φ hφ1 K)
  -- pointwise forms of the four integrands
  have pt1 : ∀ (W : CForm n (q + 1)) (x : Cn n),
      (a x * leviC φ W x - leviC a W x) * Real.exp (-φ x) =
        ∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
          ((((a x * Real.exp (-φ x) : ℝ) : ℂ) * ddbarTest φ j k x -
            ((Real.exp (-φ x) : ℝ) : ℂ) * ddbarTest a j k x) * cext W j K x *
              star (cext W k K x)).re := by
    intro W x
    unfold leviC
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => re_combo _ _ _ _ _ _
  have pt2 : ∀ (A T : CForm n q) (x : Cn n),
      (∑ K : MultiIdx n q, A K x * star (T K x)).re * Real.exp (-φ x) =
        ∑ K : MultiIdx n q, (((Real.exp (-φ x) : ℝ) : ℂ) * A K x * star (T K x)).re := by
    intro A T x
    rw [Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul, mul_comm]
  have pt3 : ∀ {r : ℕ} (G : CForm n r) (x : Cn n),
      a x * (∑ J : MultiIdx n r, ‖G J x‖ ^ 2) * Real.exp (-φ x) =
        ∑ J : MultiIdx n r,
          (((a x * Real.exp (-φ x) : ℝ) : ℂ) * G J x * star (G J x)).re := by
    intro r G x
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [re_ofReal_mul_mul_star]
    ring
  have R1 : RLim (fun m x => (a x * leviC φ (V m) x - leviC a (V m) x) * Real.exp (-φ x))
      (fun x => (a x * leviC φ V₀ x - leviC a V₀ x) * Real.exp (-φ x)) :=
    RLim.congr (RLim.sum Finset.univ fun K _ => RLim.sum Finset.univ fun j _ =>
      RLim.sum Finset.univ fun k _ => RLim.of_L2
        ((hW j K).mul_cont hS (c := fun x => ((a x * Real.exp (-φ x) : ℝ) : ℂ) *
          ddbarTest φ j k x - ((Real.exp (-φ x) : ℝ) : ℂ) * ddbarTest a j k x)
          ((cae.mul (continuous_ddbarTest hφ j k)).sub (ce.mul (continuous_ddbarTest ha j k))))
        (hW k K))
      (fun m x => pt1 (V m) x) (fun x => pt1 V₀ x)
  have R2 : RLim (fun m x => (∑ K : MultiIdx n q, contrC a (V m) K x *
        star (Θ m K x + contrC φ (V m) K x)).re * Real.exp (-φ x))
      (fun x => (∑ K : MultiIdx n q, contrC a V₀ K x *
        star (Θ₀ K x + contrC φ V₀ K x)).re * Real.exp (-φ x)) :=
    RLim.congr (RLim.sum Finset.univ fun K _ =>
      RLim.of_L2 ((hA a ha1 K).mul_cont hS ce) (hT K))
      (fun m x => pt2 (fun K => contrC a (V m) K) (fun K x => Θ m K x + contrC φ (V m) K x) x)
      (fun x => pt2 (fun K => contrC a V₀ K) (fun K x => Θ₀ K x + contrC φ V₀ K x) x)
  have R3 : RLim (fun m x => a x * (∑ J : MultiIdx n (q + 1 + 1), ‖F m J x‖ ^ 2) *
        Real.exp (-φ x))
      (fun x => a x * (∑ J : MultiIdx n (q + 1 + 1), ‖F₀ J x‖ ^ 2) * Real.exp (-φ x)) :=
    RLim.congr (RLim.sum Finset.univ fun J _ => RLim.of_L2 ((hF J).mul_cont hS cae) (hF J))
      (fun m x => pt3 (F m) x) (fun x => pt3 F₀ x)
  have R4 : RLim (fun m x => a x * (∑ K : MultiIdx n q, ‖Θ m K x + contrC φ (V m) K x‖ ^ 2) *
        Real.exp (-φ x))
      (fun x => a x * (∑ K : MultiIdx n q, ‖Θ₀ K x + contrC φ V₀ K x‖ ^ 2) * Real.exp (-φ x)) :=
    RLim.congr (RLim.sum Finset.univ fun K _ => RLim.of_L2 ((hT K).mul_cont hS cae) (hT K))
      (fun m x => pt3 (fun K x => Θ m K x + contrC φ (V m) K x) x)
      (fun x => pt3 (fun K x => Θ₀ K x + contrC φ V₀ K x) x)
  exact ⟨R1.2.2, R2.2.2, R3.2.2, R4.2.2⟩

end CConvexGromov.Standard.Mkh
