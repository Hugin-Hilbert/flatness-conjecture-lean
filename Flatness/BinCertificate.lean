import Flatness.BinIntegrals
import Flatness.VolumeBoxes
import Flatness.GridCells
import Flatness.GridRays

/-! A common finite set of rays for all radii. The first block indexes
the logarithmic bins. The second block indexes the side lengths in the
iterated fiber estimate. -/
noncomputable section
open MeasureTheory Real Set MvPolynomial
open scoped Classical
namespace Flatness.Local.BinData

abbrev Idx (k n : ℕ) := Fin k ⊕ Fin (n+n)
abbrev Label (k n : ℕ) := Idx k n → ℕ

variable {n k : ℕ} {x : Point n} {ψ v : Weight n}

def bin (z : Label k n) : Fin k → ℕ := fun i => z (.inl i)
def depth (z : Label k n) : ℝ := ∑ i : Fin (n+n), (z (.inr i) : ℝ)
def charge (D : BinData x ψ v k) (u w : ℝ) (z : Label k n) :=
  D.wt u w (bin z) - depth z

structure Certificate (D : BinData x ψ v k) (r : ℝ) (T : Finset (Label k n)) where
  S : Set (Label k n)
  lower : ∀ z ∈ S, ENNReal.ofReal (exp (-depth z)) ≤ volume (binAt D.S r (bin z))
  upper : ∃ C : ℝ, 0 < C ∧ ∀ m, volume (binAt D.S r m) ≤
    ENNReal.ofReal C * ∑' j : Fin (n+n) → ℕ,
      S.indicator (fun z => ENNReal.ofReal (exp (-depth z))) (Sum.elim m j)
  rays : ∀ d ∈ T, d ≠ 0 ∧ ∃ z, ∀ t : ℕ, z + t • d ∈ S
  spans : ∃ F : Finset (Label k n), ∀ z ∈ S, ∃ y ∈ F,
    ∃ c : Label k n → ℕ, z = y + ∑ d ∈ T, c d • d

theorem certificates (D : BinData x ψ v k) :
    ∃ A : Finset (Label k n), ∀ r : ℝ, ∃ T ⊆ A, Nonempty (Certificate D r T) := by
  obtain ⟨R,C,hR,hC,hvol⟩ := volume_boxes (n+n) D.S D.sa D.bounded
  let e := Equiv.sumAssoc Unit (Fin k) (Fin (n+n))
  let U := {y : Unit ⊕ Idx k n → ℝ | y ∘ e ∈ R}
  have hu : TS.IsSemialgebraic U := by
    simpa only [U,Function.comp_def,Idx,eval_X] using hR.preimage_poly (fun i => X (e i))
  obtain ⟨B,hB⟩ := grid_cells U hu
  obtain ⟨A,hA⟩ := grid_rays B
  refine ⟨A,fun r => ?_⟩
  let S : Set (Label k n) := {z | Sum.elim (fun _ => r) (gridVal z) ∈ U}
  obtain ⟨N,hN⟩ := hB (fun _ => r)
  obtain ⟨T,hT,hrays,hspan⟩ := hA N S hN
  refine ⟨T,hT,⟨S,?_,⟨C,hC,?_⟩,hrays,hspan⟩⟩
  · intro z hz
    have he : (Sum.elim (fun _ => r) (gridVal z)) ∘ e =
        Sum.elim (Sum.elim (fun _ => r) (gridVal (bin z))) (gridVal (fun i => z (.inr i))) := by
      funext i
      rcases i with (i|i)|i <;> rfl
    change ((Sum.elim (fun _ => r) (gridVal z)) ∘ e) ∈ R at hz
    rw [he] at hz
    exact (hvol (Sum.elim (fun _ => r) (gridVal (bin z)))).1 (fun i => z (.inr i)) hz
  · intro m
    refine (hvol (Sum.elim (fun _ => r) (gridVal m))).2.trans_eq ?_
    congr 1
    apply tsum_congr
    intro j
    have he : (Sum.elim (fun _ => r) (gridVal (Sum.elim m j))) ∘ e =
        Sum.elim (Sum.elim (fun _ => r) (gridVal m)) (gridVal j) := by
      funext i
      rcases i with (i|i)|i <;> rfl
    have hmem : Sum.elim m j ∈ S ↔ Sum.elim (Sum.elim (fun _ => r) (gridVal m)) (gridVal j) ∈ R :=
      iff_of_eq (congrArg (· ∈ R) he)
    split
    next hh =>
      rw [Set.indicator_of_mem (hmem.mpr hh)]
      rfl
    next hh => rw [Set.indicator_of_notMem (mt hmem.mp hh)]

end Flatness.Local.BinData
