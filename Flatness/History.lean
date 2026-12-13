import Flatness.LabelSpace
import Flatness.StateDimension
import Flatness.Separation

/-! The concrete states of the Euclidean argument. A history remembers the
support condition before clearing, the exact log weight and the total cost.
The two operators on states will be constructed from local estimates. -/
open MvPolynomial Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flatness.Local

variable {n : ℕ} {K : Set (V n)} {ψ : Weight n} {s : ℝ}

def OnTorus (x : Point n) := ∀ i, x i ≠ 0

inductive History (K : Set (V n)) : Weight n → ℝ → Prop where
  | start : History K 0 0
  | extend {ψ : Weight n} {s : ℝ} (prior : History K ψ s) {m : ℕ} {f : Poly n} {c : ℝ}
      (hm : 0 < m) (hf : f ≠ 0) (hs : Supported K m f) (hc : 0 < c) :
      History K (addLog ψ c f) (s + m*c)

theorem History.nonneg (h : History K ψ s) : 0 ≤ s := by
  induction h with
  | start => exact le_rfl
  | extend prior hm hf hs hc ih => exact add_nonneg ih (by positivity)

theorem History.bounded (h : History K ψ s) (x : Point n) :
    ∃ B : ℝ, ∀ᶠ y in near x, ψ y ≤ B := by
  induction h with
  | start => exact ⟨0,Eventually.of_forall fun _ => le_rfl⟩
  | @extend ψ s prior m f c hm hf hs hc ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨B,hB⟩ := log_bounded x f
    refine ⟨C+c*B,?_⟩
    filter_upwards [hC,hB] with y hy hz
    exact add_le_add hy (mul_le_mul_of_nonneg_left hz hc.le)

theorem History.measurable (h : History K ψ s) : Measurable ψ := by
  induction h with
  | start => exact measurable_const
  | @extend ψ s prior m f c hm hf hs hc ih =>
    exact ih.add (measurable_const.mul
      (Real.measurable_log.comp (continuous_eval f).norm.measurable))

theorem zero_admissible (x : Point n) : ClosedTest x 0 := by
  apply (closedTest_iff (show Measurable (0 : Weight n) from measurable_const)).mpr
  intro a _ _
  simp only [Pi.zero_apply, mul_zero, Real.exp_zero]
  exact continuous_const.integrableAt_nhds _

/-- The two maximum comparisons required in Section 2. -/
def Splitting (K : Set (V n)) : Prop :=
  ∀ {ψ s}, History K ψ s → ∀ x, OnTorus x → ClosedTest x ψ →
    MaxRule x ψ ∧ RadialRule x ψ

def stageOf (r : Splitting K) (h : History K ψ s) {x : Point n} (hx : OnTorus x)
    (hc : ClosedTest x ψ) : Stage n :=
  ⟨x,ψ,hc,h.bounded x,(r h x hx hc).1,(r h x hx hc).2⟩

def offset (y : Point n) (j : Fin n) : Poly n := X j - C (y j)

lemma offset_mem (y : Point n) (j : Fin n) : offset y j ∈ pointIdeal y :=
  Ideal.subset_span ⟨j,rfl⟩

/-- Retain E distinct coordinate differences for the linear terms modulo P. -/
def Coordinates (x : Point n) (P : Ideal (Poly n)) (E : ℕ) :=
  ∃ i : Fin E → Fin n, Function.Injective i ∧
    pointIdeal x ≤ P ⊔ generated (offset x ∘ i) ⊔ pointIdeal x ^ 2

lemma coordinates_all (x : Point n) (P : Ideal (Poly n)) : Coordinates x P n :=
  ⟨id,Function.injective_id,le_sup_of_le_left le_sup_right⟩

lemma Coordinates.enlarge {E : ℕ} {x : Point n} {P Q : Ideal (Poly n)}
    (h : Coordinates x P E) (hPQ : P ≤ Q) : Coordinates x Q E := by
  obtain ⟨u,hu,hsp⟩ := h
  exact ⟨u,hu,hsp.trans (sup_le_sup_right (sup_le_sup_right hPQ _) _)⟩

structure Position (K : Set (V n)) where
  stage : Stage n
  torus : OnTorus stage.x
  cost : ℝ
  history : History K stage.ψ cost
  E : ℕ
  dim_le : stage.d ≤ E
  ambient : E ≤ n
  coords : Coordinates stage.x stage.ideal E

def initial (r : Splitting K) : Position K :=
  let x : Point n := fun _ => 1
  let a := stageOf r .start (x := x) (fun _ => one_ne_zero) (zero_admissible x)
  ⟨a,fun _ => one_ne_zero,0,.start,n,a.dim_le,le_rfl,coordinates_all _ _⟩

/-- Moving only requires a point avoiding the specified polynomial, still
admissible, and preserving all zero-threshold tests. -/
def Avoidance (K : Set (V n)) : Prop :=
  ∀ (A : Stage n) {s}, History K A.ψ s → OnTorus A.x → A.ideal ≠ ⊥ →
    ∀ b : Poly n, b ∉ A.ideal → ∃ y, OnTorus y ∧ ClosedTest y A.ψ ∧
      eval y b ≠ 0 ∧ ∀ f ∈ A.ideal, ¬Positive y A.ψ f

/-- The regular point calculation for the independent coordinates. -/
def CoordinateMinor (n : ℕ) : Prop :=
  ∀ (P : Ideal (Poly n)) (d : ℕ), P.IsPrime → HasDimension P d → 0 < d → d < n →
    ∃ b : Poly n, b ∉ P ∧ ∀ y, eval y b ≠ 0 → Coordinates y P d

theorem Position.move (p : Position K) (r : Splitting K) (avoid : Avoidance K)
    (minor : CoordinateMinor n) (hd : 0 < p.stage.d) (hdE : p.stage.d < p.E) :
    ∃ y : Position K, y.cost = p.cost ∧ y.stage.ψ = p.stage.ψ ∧
      p.stage.ideal ≤ y.stage.ideal ∧ y.E = p.stage.d := by
  have hlt := hdE.trans_le p.ambient
  obtain ⟨b,hb,regular⟩ := minor _ _ p.stage.isPrime p.stage.dimension_spec hd hlt
  have hne := mt p.stage.bottom_iff.mp hlt.ne
  obtain ⟨y,hy,hc,hby,hpres⟩ := avoid p.stage p.history p.torus hne b hb
  let B := stageOf r p.history hy hc
  have hinc : p.stage.ideal ≤ B.ideal := fun f hf => hpres f hf
  have hdy := p.stage.dimension_spec.anti B.dimension_spec hinc
  exact ⟨⟨B,hy,p.cost,p.history,p.stage.d,hdy,p.stage.dim_le,(regular y hby).enlarge hinc⟩,
    rfl,rfl,hinc,rfl⟩

theorem Position.extend (p : Position K) (r : Splitting K)
    {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (hn : 0 < n)
    {F : Poly n} (hs : Supported K m F) (hf : F ∉ p.stage.ideal)
    (hj : F ∈ jetIdeal p.stage.ideal p.stage.x l) {τ : ℝ} (hτ : p.stage.hasThreshold τ) :
    ∃ (y : Position K) (c : ℝ), 0 < c ∧ y.stage.d < p.stage.d ∧ y.E = p.E ∧
      y.cost = p.cost + m*c ∧ y.stage.x = p.stage.x ∧ y.stage.ψ = addLog p.stage.ψ c F := by
  have hj' : F ∈ pointIdeal p.stage.x ^ l ⊔ p.stage.ideal := by
    rwa [sup_comm]
  obtain ⟨c,hc,ht,hmax⟩ := p.stage.maximal_time hn hτ hl hf hj'
  have hne : F ≠ 0 := fun e => hf (e.symm ▸ p.stage.ideal.zero_mem)
  have hist := p.history.extend hm hne hs hc
  let B := stageOf r hist p.torus ht
  have hinc := p.stage.enlargement B hf hc hmax rfl rfl
  have hdrop := p.stage.dimension_spec.drop B.dimension_spec p.stage.isPrime hinc
  exact ⟨⟨B,p.torus,_,hist,p.E,hdrop.le.trans p.dim_le,p.ambient,p.coords.enlarge hinc.le⟩,
    c,hc,hdrop,rfl,rfl,rfl,rfl⟩

end Flatness.Local
