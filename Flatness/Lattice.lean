import Flatness.Descent
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! All lattice statements are in basis coordinates. No symmetry is imposed. -/
noncomputable section
open Real MeasureTheory
namespace Flatness

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Z (n : ℕ) := Fin n → ℤ
variable {n d : ℕ}

def grid (z : Z n) : V n := fun i => z i

/-- Every translate of rK contains an integer point. -/
def Covers (K : Set (V n)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ b : V n, ∃ x ∈ K, ∃ z : Z n, b + r • x = grid z

def radius (K : Set (V n)) : ℝ := sInf {r | Covers K r}

def Hollow (K : Set (V n)) : Prop := ∀ z : Z n, grid z ∉ interior K

def evaluates (a : Z n) (x : V n) := ∑ i, (a i : ℝ) * x i

/-- Every nonzero integral functional has oscillation at least w. -/
def WidthAtLeast (K : Set (V n)) (w : ℝ) : Prop :=
  ∀ a : Z n, a ≠ 0 → ∃ x ∈ K, ∃ y ∈ K, w ≤ evaluates a x - evaluates a y

/-- The real extension of an integral surjection in image lattice coordinates. -/
structure QuotientMap (n d : ℕ) where
  q : V n →ₗ[ℝ] V d
  integral : ∀ z : Z n, ∃ z' : Z d, q (grid z) = grid z'
  onto : ∀ z' : Z d, ∃ z : Z n, q (grid z) = grid z'

def projectedVolume (K : Set (V n)) (q : QuotientMap n d) : ℝ :=
  (volume (q.q '' K)).toReal

def profile (K : Set (V n)) (d : ℕ) : ℝ :=
  sSup (Set.range fun q : QuotientMap n d => root d (projectedVolume K q)⁻¹)

def largest (K : Set (V n)) :=
  sSup (profile K '' Set.Icc 1 n)

lemma radius_le_of_cover {K : Set (V n)} {r : ℝ} (hc : Covers K r) : radius K ≤ r :=
  csInf_le (show BddBelow {t | Covers K t} from ⟨0, fun _ h => h.1⟩) hc

lemma one_le_of_hollow {K : Set (V n)} (hk : Convex ℝ K)
    (hi : (interior K).Nonempty) (hh : Hollow K) {r : ℝ} (hc : Covers K r) : 1 ≤ r := by
  by_contra! hr
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy,z,hz⟩ := hc.2 ((1-r) • x)
  apply hh z
  rw [← hz]
  exact hk.combo_interior_self_mem_interior hx hy (by linarith) hc.1 (by ring)

lemma Covers.project {K : Set (V n)} {r : ℝ} (hc : Covers K r) (q : QuotientMap n d) :
    Covers (q.q '' K) r := by
  refine ⟨hc.1, ?_⟩
  intro b
  have hsurj : Function.Surjective q.q := by
    have hb : ∀ i : Fin d, ∃ x, q.q x = Pi.single i (1:ℝ) := by
      intro i
      obtain ⟨z,hz⟩ := q.onto (Pi.single i 1)
      refine ⟨grid z, hz.trans ?_⟩
      ext j
      by_cases h : j = i <;> simp [grid, h]
    choose x hx using hb
    intro a
    refine ⟨∑ i, a i • x i, ?_⟩
    simp only [map_sum, map_smul, hx]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨a,ha⟩ := hsurj b
  obtain ⟨x,hx,z,hz⟩ := hc.2 a
  obtain ⟨w,hw⟩ := q.integral z
  refine ⟨q.q x, ⟨x,hx,rfl⟩, w, ?_⟩
  rw [← hw, ← hz, map_add, map_smul, ha]

lemma le_largest {K : Set (V n)} (hd : 0 < d) (hdn : d ≤ n) :
    profile K d ≤ largest K :=
  le_csSup ((Set.finite_Icc 1 n).image _).bddAbove ⟨d, ⟨hd,hdn⟩, rfl⟩

end Flatness
