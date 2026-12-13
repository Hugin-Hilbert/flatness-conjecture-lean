import Flatness.History
import Mathlib.RingTheory.Polynomial.Basic
import Flatness.Walls

/-! The two-weight assertion of Section 2 and its consequences for
arbitrary finite tuples of polynomial generators. -/
noncomputable section
open MvPolynomial Filter MeasureTheory Real
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {K : Set (V n)} {x : Point n} {ψ v : Weight n}

def block (S : Finset (Poly n)) (hne : S.Nonempty) : Weight n := S.sup' hne L

lemma block_le {S : Finset (Poly n)} (hne : S.Nonempty) {f : Poly n} (hf : f ∈ S)
    (y : Point n) : L f y ≤ block S hne y :=
  (Finset.le_sup' L hf : L f ≤ S.sup' hne L) y

lemma block_bounded (S : Finset (Poly n)) (hne : S.Nonempty) (x : Point n) :
    ∃ C : ℝ, ∀ᶠ y in near x, block S hne y ≤ C := by
  choose B hB using log_bounded x
  refine ⟨S.sup' hne B,?_⟩
  have hall : ∀ᶠ y in near x, ∀ f ∈ S, L f y ≤ B f :=
    S.eventually_all.mpr fun f _ => hB f
  filter_upwards [hall] with y hy
  rw [block,Finset.sup'_apply]
  exact (Finset.sup'_le_iff _ _).mpr fun f hf => (hy f hf).trans (Finset.le_sup' B hf)

/-- Nonnegative sums of logarithms of polynomial norms. The sup norm of a
tuple agrees with the maximum of the individual logarithms off the null
sets. Zero polynomials contribute the constant logarithm zero in Lean. -/
inductive LogForm : Weight n → Prop where
  | zero : LogForm 0
  | log (f : Poly n) : LogForm (L f)
  | radius (x : Point n) : LogForm (radial x)
  | linear {d k : ℕ} (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) :
      LogForm (fun y => log ‖(e (y-x)).1‖)
  | tuple (S : Finset (Poly n)) (h : S.Nonempty) : LogForm (block S h)
  | add {u v} (hu : LogForm u) (hv : LogForm v) : LogForm (fun z => u z + v z)
  | scale {u} (hu : LogForm u) {s : ℝ} (hs : 0 ≤ s) : LogForm (fun z => s*u z)

theorem LogForm.measurable (h : LogForm ψ) : Measurable ψ := by
  have hl (f : Poly n) : Measurable (L f) :=
    Real.measurable_log.comp (continuous_eval f).norm.measurable
  induction h with
  | zero => exact measurable_const
  | log f => exact hl f
  | radius x => exact Real.measurable_log.comp (continuous_id.sub continuous_const).norm.measurable
  | linear e x =>
    exact Real.measurable_log.comp
      ((e.continuous.comp (continuous_id.sub continuous_const)).fst.norm.measurable)
  | tuple S h => exact Finset.measurable_sup' h (fun f _ => hl f)
  | add _ _ hu hv => exact hu.add hv
  | scale _ _ hu => exact measurable_const.mul hu

theorem History.form {s : ℝ} (h : History K ψ s) : LogForm ψ := by
  induction h with
  | start => exact .zero
  | extend _ _ _ _ hc ih => exact ih.add ((LogForm.log _).scale hc.le)

/-- The splitting lemma applied to nonnegative logarithmic expressions. -/
def TwoWeightSplit (n : ℕ) : Prop :=
  ∀ (x : Point n) {ψ u v : Weight n}, LogForm ψ → LogForm u → LogForm v →
    ClosedTest x (fun y => ψ y + max (u y) (v y)) →
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
        ClosedTest x (fun y => ψ y + a*u y + (1-a)*v y)

lemma TwoWeightSplit.scaled (split : TwoWeightSplit n) {u : Weight n}
    (hψ : LogForm ψ) (hu : LogForm u) (hv : LogForm v)
    {s : ℝ} (hs : 0 ≤ s)
    (ht : ClosedTest x (fun y => ψ y + s * max (u y) (v y))) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ s ∧ ClosedTest x (fun y => ψ y + a*u y + (s-a)*v y) := by
  have hh : ClosedTest x (fun y => ψ y + max (s*u y) (s*v y)) := by
    simpa only [mul_max_of_nonneg _ _ hs] using ht
  obtain ⟨a,ha,ha',hm⟩ := split x hψ (hu.scale hs) (hv.scale hs) hh
  refine ⟨a*s,mul_nonneg ha hs,mul_le_of_le_one_left hs ha',?_⟩
  convert hm using 1
  ext y
  ring

theorem TwoWeightSplit.rules (split : TwoWeightSplit n) (K : Set (V n)) : Splitting K := by
  intro ψ s h x _ _
  constructor
  · intro f g _ _ t ht ht'
    exact split.scaled h.form (.log f) (.log g) ht.le ht'
  · intro k _ l a b ha hb ht
    have hr := h.form.add ((LogForm.radius x).scale hb)
    obtain ⟨u,hu,hu',hm⟩ := split.scaled hr
      ((LogForm.radius x).scale (Nat.cast_nonneg l)) (.log k) ha ht
    refine ⟨a-u,sub_nonneg.mpr hu',sub_le_self _ hu,?_⟩
    convert hm using 1
    ext y
    ring

/-- If a maximum of finitely many nonzero factors admits positive weight,
at least one component admits positive weight. -/
theorem TwoWeightSplit.choose (split : TwoWeightSplit n) (hψ : LogForm ψ)
    (S : Finset (Poly n)) (hne : S.Nonempty) (hgood : ∀ f ∈ S, f ≠ 0)
    {s : ℝ} (hs : 0 < s) (h : ClosedTest x (fun y => ψ y + s * block S hne y)) :
    ∃ f ∈ S, Positive x ψ f := by
  classical
  induction S using Finset.induction_on generalizing s with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | @insert f S hf ih =>
    have hf' := hgood f (Finset.mem_insert_self _ _)
    by_cases hS : S.Nonempty
    · have he : block (insert f S) hne = fun y => max (L f y) (block S hS y) := by
        rw [block,Finset.sup'_insert hS]
        rfl
      rw [he] at h
      obtain ⟨a,ha,ha',ht⟩ := split.scaled hψ (.log f) (.tuple S hS) hs.le h
      rcases ha.eq_or_lt with hz|hp
      · subst a
        obtain ⟨g,hg,hp⟩ := ih hS (fun g hg => hgood g (Finset.mem_insert_of_mem hg)) hs
          (by simpa using ht)
        exact ⟨g,Finset.mem_insert_of_mem hg,hp⟩
      · obtain ⟨B,hB⟩ := block_bounded S hS x
        refine ⟨f,Finset.mem_insert_self _ _,hf',a,hp,ht.compare (C := (s-a)*B) ?_⟩
        filter_upwards [hB] with y hy
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha'))
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst S
      exact ⟨f,Finset.mem_insert_self _ _,hf',s,hs,by unfold addLog; simpa [block] using h⟩

lemma finite_generators {P : Ideal (Poly n)} (hP : P ≠ ⊥) :
    ∃ S : Finset (Poly n), S.Nonempty ∧ (∀ f ∈ S, f ≠ 0) ∧ Ideal.span (S : Set (Poly n)) = P := by
  classical
  obtain ⟨S,hS⟩ := P.fg_of_isNoetherianRing
  have he : Ideal.span ((S.erase 0 : Finset _) : Set (Poly n)) = P := by
    rw [Finset.coe_erase,Ideal.span_sdiff_singleton_zero]
    exact hS
  refine ⟨S.erase 0,?_,fun _ hf => (Finset.mem_erase.mp hf).1,he⟩
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  exact hP (by rw [← he,h]; simp)

end Flatness.Local
