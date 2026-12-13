import Flatness.Examples
import Flatness.Radial
import Flatness.Specialize
import Flatness.Split
import Flatness.Extension
import Flatness.OneLayer
import Flatness.PowerIntegrals

/-!
Theorem 1 in lattice basis coordinates. The lower bounds in Examples are
unconditional. The upper bounds here have explicit local and analytic inputs.
The classical volume inequalities are only needed for the width bound.
-/
noncomputable section
namespace Flatness
open Local
variable {n d : ℕ} {K : Set (V n)}

def firstCoordinates (hd : d ≤ n) : QuotientMap n d where
  q := {
    toFun := fun x i => x (Fin.castLE hd i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  integral := fun z => ⟨fun i => z (Fin.castLE hd i),rfl⟩
  onto := by
    intro z
    refine ⟨Function.extend (Fin.castLE hd) z 0,?_⟩
    exact congrArg grid (funext fun i =>
      (Fin.castLE_injective hd).extend_apply z (0 : Z n) i)

theorem profile_positive (hk : IsCompact K) (hi : 0 ∈ interior K)
    (hd : 0 < d) (hdn : d ≤ n) : 0 < profile K d :=
  (Real.rpow_pos_of_pos (inv_pos.mpr (projection_positive hk hi (firstCoordinates hdn))) _).trans_le
    (quotient_le_profile hk hi _ hd)

/-- The only case of Euclidean division needed in the descent is 0 < d < E.
It suffices to check (9) modulo the next power, at order 2d+2. -/
def DivisionEstimate (n : ℕ) : Prop :=
  ∀ (A : Stage n), LogForm A.ψ → OnTorus A.x →
    ∀ E, A.d < E → E ≤ n → Coordinates A.x A.ideal E → 0 < A.d →
    EuclideanDivision A.ideal A.x E A.d (2*A.d+2)

/-- The three remaining estimates on logarithmic weights in positive dimension.
They are independent of the convex body and lattice. -/
structure LocalData (n : ℕ) : Prop where
  positive : 0 < n
  disc : SliceEstimate n
  division : DivisionEstimate n
  extension : ExtensionEstimate n

namespace LocalData

theorem split (h : LocalData n) : TwoWeightSplit n := split_of_disc h.disc (ball_tables n)

variable (M : LocalData n)

private theorem threshold (p : Position K) (h : LocalData n) :
    ∃ τ, 0 ≤ τ ∧ τ ≤ (p.E:ℝ) ∧ p.stage.hasThreshold τ :=
  p.stage.radial_endpoint (p.cap h.split h.positive)

def read (h : LocalData n) (p : Position K) : State n :=
  ⟨p.stage.d,p.E,(threshold p h).choose,p.dim_le,p.ambient,
    (threshold p h).choose_spec.1,(threshold p h).choose_spec.2.1,by
      intro hd
      rcases (threshold p h).choose_spec.1.eq_or_lt with he|ht
      · exact he.symm
      · exact (p.stage.zero_cap h.split p.history.form h.positive hd ht
          (threshold p h).choose_spec.2.2.1).elim⟩

lemma read_spec (h : LocalData n) (p : Position K) :
    p.stage.hasThreshold (h.read p).tau :=
  (threshold p h).choose_spec.2.2

def project (p : Position K) :
    Projection p.stage.ideal p.stage.d := by
  have hX (i : Fin n) : MvPolynomial.X i ∉ p.stage.ideal := by
    intro hx
    have h' := zeroThreshold_vanishes p.stage.split p.stage.admissible hx
    rw [MvPolynomial.eval_X] at h'
    exact p.torus i h'
  have hv := Local.specialize p.stage.isPrime p.stage.dimension_spec hX
  exact Classical.choice (hv.choose.projection hv.choose_spec)

theorem division_at (h : LocalData n) (p : Position K)
    (hd : 0 < p.stage.d) (l : ℕ) :
    EuclideanDivision p.stage.ideal p.stage.x p.E p.stage.d l := by
  rcases p.dim_le.eq_or_lt with he|hlt
  · rw [he]
    exact p.coords.at_dimension
  · exact (h.division p.stage p.history.form p.torus p.E hlt p.ambient p.coords hd).of_layer l

def descent (h : LocalData n) (hk : IsCompact K) (hv : Convex ℝ K) (hi : 0 ∈ interior K) :
    Descent (n := n) (profile K) (Position K) where
  read := h.read
  cost := Position.cost
  dim := fun p => labelCount hk (project p).q
  start := initial (h.split.rules K)
  initial := rfl
  positive := fun _ => profile_positive hk hi
  move := by
    intro p hd hdE
    obtain ⟨y,hcost,_,hinc,hE⟩ := p.move (h.split.rules K)
      (avoid_of_integrals h.split (ball_tables n) (damping n) K) (coordinate_minor n) hd hdE
    exact ⟨y,hcost,p.stage.dimension_spec.anti y.stage.dimension_spec hinc,hE⟩
  available := by
    intro p hd
    change 0 < p.stage.d at hd
    exact abundance_of_images hk hv hi (labelCount_images hk (project p).q) hd
  cut := by
    intro p m l hd hm hl hlt
    change 0 < p.stage.d at hd
    have hn := hd.trans_le p.stage.dim_le
    obtain ⟨F,hs,hf,hj⟩ := (project p).vanishing hk p.dim_le hl
      (h.division_at p hd l) hlt
    obtain ⟨y,c,hc,hdy,he,hcost,hx,hψ⟩ :=
      p.extend (h.split.rules K) hm hl hn hs hf hj (h.read_spec p)
    have ht := p.stage.cost y.stage hn hf (show F ∈ pointIdeal p.stage.x ^ l ⊔
        p.stage.ideal by rwa [sup_comm]) hc hx hψ (h.read_spec p) (h.read_spec y)
        (h.read y).nonneg
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    refine ⟨y,hdy,he,?_,?_⟩
    · rw [hcost]
      exact le_add_of_nonneg_right (by positivity)
    · rw [hcost,add_sub_cancel_left,mul_assoc,mul_div_cancel_left₀ _ hm'.ne',add_comm]
      exact ht

theorem endpoint (hk : IsCompact K) (hv : Convex ℝ K) (hi : 0 ∈ interior K) :
    Endpoint (M.descent hk hv hi) := by
  intro p hd
  change p.stage.d = 0 at hd
  have hfail := p.stage.failure (by
    intro t ht hpass
    exact p.stage.zero_cap M.split p.history.form M.positive hd ht hpass)
  refine ⟨p.history.nonneg, frequencies_of_mode hk hv (interior_subset hi) ?_⟩
  exact finite_mode (ExtensionEstimate.torus M.extension hk (interior_subset hi)) hk (interior_subset hi)
    p.history p.torus p.stage.admissible hfail

include M in
theorem rank (hk : IsCompact K) (hv : Convex ℝ K) (hi : 0 ∈ interior K) :
    largest K ≤ radius K ∧ radius K ≤ 3 * Real.exp 1 ^ 2 * rankSum n (coeff (profile K)) :=
  rank_bounds hk hv hi (M.descent hk hv hi) (M.endpoint hk hv hi)

include M in
theorem subspace (hk : IsCompact K) (hv : Convex ℝ K) (hi : 0 ∈ interior K) :
    radius K ≤ 3 * Real.exp 1 ^ 3 * (1 + Real.log n) * largest K := by
  have h := subspace_bound_of_rank (M.rank hk hv hi).2
  have hp : 0 ≤ largest K := by
    apply Real.sSup_nonneg
    rintro _ ⟨i,_,rfl⟩
    exact profile_nonneg K i
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (harmonic_le_one_add_log n) (by positivity)) hp)

include M in
theorem classic (hk : IsCompact K) (hv : Convex ℝ K) (hi : 0 ∈ interior K)
    (hh : MissesTranslate K) {w : ℝ} (hw : 0 < w) (hK : WidthAtLeast K w)
    (laws : VolumeLaws K w) : w ≤ 24 * Real.exp 1 ^ 2 / Real.pi * n :=
  (both_bounds hk hv hi (M.descent hk hv hi) (M.endpoint hk hv hi)).2 w hw hK laws hh

end LocalData
end Flatness
