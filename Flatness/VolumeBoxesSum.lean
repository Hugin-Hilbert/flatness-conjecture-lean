import Flatness.VolumeBoxesGeometry
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Splitting the first entry of a grid index in finite dimension. -/
noncomputable section
open Set Real
open scoped ENNReal Classical
namespace Flatness.Local.VolumeBoxes
variable {ι : Type} {n : ℕ}

def spacing (k : ℕ) := exp (-(k:ℝ))
def sides (m : Fin n → ℕ) : Fin n → ℝ := fun i => spacing (m i)
def size (m : Fin n → ℕ) : ℝ≥0∞ := ENNReal.ofReal (exp (-(∑ i, (m i : ℝ))))

def boxes (R : Set (ι ⊕ Fin n → ℝ)) (p : ι → ℝ) :=
  ∑' m : Fin n → ℕ, if Sum.elim p (sides m) ∈ R then size m else 0

lemma head_size (k : ℕ) (m : Fin n → ℕ) :
    size (Fin.cons k m) = ENNReal.ofReal (spacing k) * size m := by
  simp only [size, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, spacing,
    neg_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]

lemma sides_cons (k : ℕ) (m : Fin n → ℕ) :
    sides (Fin.cons k m) = Fin.cons (spacing k) (sides m) := by
  ext j
  cases j using Fin.cases <;> simp [sides]

lemma join_mem {R : Set (Option ι ⊕ Fin n → ℝ)} {p : ι → ℝ} {k : ℕ} {m : Fin n → ℕ} :
    Sum.elim p (sides (Fin.cons k m)) ∈ joinSet R ↔
      Sum.elim (prepend (spacing k) p) (sides m) ∈ R := by
  simp only [joinSet, mem_setOf_eq, sides_cons, Sum.elim_inl, Sum.elim_inr,
    Fin.cons_zero, Fin.cons_succ]

lemma joined_sum (R : Set (Option ι ⊕ Fin n → ℝ)) (p : ι → ℝ) :
    boxes (joinSet R) p =
      ∑' k : ℕ, ENNReal.ofReal (spacing k) * boxes R (prepend (spacing k) p) := by
  unfold boxes
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun k => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  change (if Sum.elim p (sides (Fin.cons k m)) ∈ joinSet R then size (Fin.cons k m) else 0) = _
  simp only [join_mem,head_size,mul_ite,mul_zero]

end Flatness.Local.VolumeBoxes
