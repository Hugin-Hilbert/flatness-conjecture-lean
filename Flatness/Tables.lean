import Flatness.LogForms

/-! A finite table of tests on balls implies the common neighborhood,
the exact closed inequalities and the strict interpolation needed in Section 3.
The table itself and the compensation integral are inputs from Appendix A. -/
open Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace Flatness.Local
variable {n : ℕ} {x : Point n} {ψ v : Weight n}

def density (u : Weight n) (y : Point n) := exp (-2 * u y)
def pair (ψ v : Weight n) (a b : ℝ) : Weight n := fun z => a*ψ z + b*v z
def passes (x : Point n) (u : Weight n) := IntegrableAtFilter (density u) (𝓝 x) volume

/-- Only tables for two fixed logarithmic expressions are needed. Their
exponents may have either sign. -/
def BallTables (n : ℕ) : Prop :=
  ∀ (x : Point n) {ψ v : Weight n}, LogForm ψ → LogForm v →
    ∃ T : Finset Rows, ∀ r : ℝ, 0 < r → ∃ S ∈ T, ∀ a b : ℝ,
      IntegrableOn (density (pair ψ v a b)) (Metric.ball x r) volume ↔ inside S a b

def Damping (n : ℕ) : Prop :=
  ∀ (x : Point n) {ψ : Weight n}, LogForm ψ → ∀ b : Poly n, b ≠ 0 →
    (∀ᶠ y in 𝓝 x, MvPolynomial.eval y b ≠ 0 → passes y ψ) →
    ∃ N : ℕ, 0 < N ∧ passes x (fun y => ψ y - N * L b y)

/-- Some table entry occurs on arbitrarily small balls. -/
lemma recurring_row (T : Finset Rows) (R : Rows → ℝ → Prop)
    (h : ∀ r : ℝ, 0 < r → ∃ S ∈ T, R S r) :
    ∃ S ∈ T, ∀ δ : ℝ, 0 < δ → ∃ r, 0 < r ∧ r < δ ∧ R S r := by
  by_contra! hb
  have hbad : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ S ∈ T, ¬ R S r := by
    rw [eventually_all_finset]
    intro S hS
    obtain ⟨δ,hδ,hsmall⟩ := hb S hS
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hδ : ∀ᶠ r in 𝓝 0, r < δ).filter_mono
      nhdsWithin_le_nhds] with r hr hr'
    exact hsmall r hr hr'
  obtain ⟨r,hr,hp⟩ := (hbad.and self_mem_nhdsWithin).exists
  obtain ⟨S,hS,hR⟩ := h r hp
  exact hr S hS hR

structure LocalRows (x : Point n) (ψ v : Weight n) (S : Rows) : Prop where
  open_iff : ∀ a b, passes x (pair ψ v a b) ↔ inside S a b
  closed_iff : ∀ a b, ClosedTest x (pair ψ v a b) ↔ accepts S a b
  common : ∀ᶠ y in 𝓝 x, ∀ a b, accepts S a b → ClosedTest y (pair ψ v a b)

lemma contracted_pair (ψ v : Weight n) (a b t : ℝ) :
    density (pair ψ v (t*a) (t*b)) =
      (fun z => exp (-2*t*pair ψ v a b z)) := by
  ext z
  unfold density pair
  congr 1
  ring

theorem BallTables.local_rows (tab : BallTables n) (x : Point n)
    (hψ : LogForm ψ) (hv : LogForm v) : ∃ S, LocalRows x ψ v S := by
  obtain ⟨T,hT⟩ := tab x hψ hv
  obtain ⟨S,_,hs⟩ := recurring_row T
    (fun S r => ∀ a b, IntegrableOn (density (pair ψ v a b))
      (Metric.ball x r) volume ↔ inside S a b) hT
  obtain ⟨r,hr,_,hrS⟩ := hs 1 one_pos
  have hopen (a b : ℝ) : passes x (pair ψ v a b) ↔ inside S a b := by
    constructor
    · rintro ⟨U,hU,hint⟩
      obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨t,_,ht,htS⟩ := hs δ hδ
      exact (htS a b).mp (hint.mono_set ((Metric.ball_subset_ball ht.le).trans hsub))
    · exact fun h => ⟨_,Metric.ball_mem_nhds x hr,(hrS a b).mpr h⟩
  have hm (a b : ℝ) : Measurable (pair ψ v a b) :=
    (measurable_const.mul hψ.measurable).add (measurable_const.mul hv.measurable)
  have hc (y : Point n) (hy : y ∈ Metric.ball x r) (a b : ℝ) (h : accepts S a b) :
      ClosedTest y (pair ψ v a b) := by
    apply (closedTest_iff (hm _ _)).mpr
    intro t ht ht'
    rw [← contracted_pair]
    exact ⟨_,Metric.isOpen_ball.mem_nhds hy,(hrS _ _).mpr (contracts_inside h ht ht')⟩
  refine ⟨S,hopen,?_,?_⟩
  · intro a b
    refine ⟨fun h => accepts_of_contractions ?_,hc x (Metric.mem_ball_self hr) a b⟩
    intro t ht ht'
    apply (hopen _ _).mp
    rw [passes,contracted_pair]
    exact (closedTest_iff (hm _ _)).mp h _ ht ht'
  · exact (show ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x r from Metric.ball_mem_nhds x hr).mono hc

lemma LocalRows.strict_iff {S : Rows} (r : LocalRows x ψ v S) (a b : ℝ) :
    StrictTest x (pair ψ v a b) ↔ inside S a b := by
  have he (t : ℝ) : (fun z => t * pair ψ v a b z) = pair ψ v (t*a) (t*b) := by
    ext z; unfold pair; ring
  constructor
  · rintro ⟨t,ht,h⟩
    rw [he,r.closed_iff] at h
    have ht' := zero_lt_one.trans ht
    have hm := contracts_inside h (one_div_pos.mpr ht') ((div_lt_one ht').mpr ht)
    simpa only [one_div,inv_mul_cancel_left₀ ht'.ne'] using hm
  · intro h
    obtain ⟨t,ht,hh⟩ := dilate_inside h
    exact ⟨t,ht,by rw [he,r.closed_iff]; exact hh⟩

lemma BallTables.strict (tab : BallTables n) (hψ : LogForm ψ) (hv : LogForm v) (a b : ℝ) :
    StrictTest x (pair ψ v a b) ↔ passes x (pair ψ v a b) := by
  obtain ⟨_,r⟩ := tab.local_rows x hψ hv
  rw [r.strict_iff,r.open_iff]

end Flatness.Local
