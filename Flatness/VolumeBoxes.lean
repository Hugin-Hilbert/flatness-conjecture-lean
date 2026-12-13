import Flatness.VolumeBoxesIntegral
import Flatness.VolumeBoxesSum

/-! A semialgebraic test for lower bounds on volume. The grid coordinates
are interval lengths taken in succession. Every accepted product is a lower
bound. Their sum controls the volume with a uniform constant. -/
noncomputable section
open Set MeasureTheory Real TS
open scoped Classical ENNReal
namespace Flatness.Local
namespace VolumeBoxes

variable {ι : Type} {n : ℕ} {C : ℝ}

def Bounds (S R : Set (ι ⊕ Fin n → ℝ)) (C : ℝ) :=
  ∀ p : ι → ℝ, (∀ m, Sum.elim p (sides m) ∈ R → size m ≤ volume (domain S p)) ∧
    volume (domain S p) ≤ ENNReal.ofReal C * boxes R p

lemma zero_bounds (S : Set (ι ⊕ Fin 0 → ℝ)) : Bounds S S 1 := by
  have hv : volume (univ : Set (Fin 0 → ℝ)) = 1 := by
    have he : (univ : Set (Fin 0 → ℝ)) = Icc 0 0 := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [he,Real.volume_Icc_pi]
    simp
  intro p
  have hwhole {x : Fin 0 → ℝ} (hx : x ∈ domain S p) : volume (domain S p) = 1 := by
    have he : domain S p = univ :=
      eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    rw [he,hv]
  constructor
  · intro m hm
    rw [hwhole (x := sides m) hm]
    simp [size]
  · rw [ENNReal.ofReal_one,one_mul]
    by_cases h : Sum.elim p (sides (0 : Fin 0 → ℕ)) ∈ S
    · rw [hwhole (x := sides 0) h]
      unfold boxes
      apply le_trans _ (ENNReal.le_tsum (0 : Fin 0 → ℕ))
      rw [if_pos h]
      simp [size]
    · have he : domain S p = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        exact h (show sides (0 : Fin 0 → ℕ) ∈ domain S p from
          (Subsingleton.elim y (sides (0 : Fin 0 → ℕ))) ▸ hy)
      rw [he,measure_empty]
      exact bot_le

variable [Fintype ι]

lemma step_bounds {S : Set (ι ⊕ Fin (n+1) → ℝ)} {R : Set (Option ι ⊕ Fin n → ℝ)}
    (hs : IsSemialgebraic S)
    (hb : ∀ p : ι → ℝ, ∀ x : Fin (n+1) → ℝ, Sum.elim p x ∈ S → ∀ i, |x i| ≤ 1)
    (hc : 0 < C) (h : Bounds (nextSet S) R C) :
    ∃ D : ℝ, 0 < D ∧ Bounds S (joinSet R) D := by
  obtain ⟨A,hA,hup⟩ := interval_upper hs hb
  refine ⟨A*C,mul_pos hA hc,fun p => ⟨?_,?_⟩⟩
  · intro m
    obtain ⟨⟨k,m⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).surjective m
    change Sum.elim p (sides (Fin.cons k m)) ∈ joinSet R → size (Fin.cons k m) ≤ _
    rw [join_mem,head_size]
    intro hm
    exact le_trans (mul_le_mul_right (h (prepend (spacing k) p) |>.1 m hm) _)
      (interval_lower hs p (spacing k))
  · refine (hup p).trans ?_
    rw [joined_sum,ENNReal.ofReal_mul hA.le,mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (h (prepend (spacing k) p)).2 _

theorem generate (n : ℕ) (S : Set (ι ⊕ Fin n → ℝ)) (hs : IsSemialgebraic S)
    (hb : ∀ (p : ι → ℝ) (x : Fin n → ℝ), Sum.elim p x ∈ S → ∀ i, |x i| ≤ 1) :
    ∃ (R : Set (ι ⊕ Fin n → ℝ)) (C : ℝ), IsSemialgebraic R ∧ 0 < C ∧ Bounds S R C := by
  induction n generalizing ι with
  | zero => exact ⟨S,1,hs,one_pos,zero_bounds S⟩
  | succ n ih =>
    obtain ⟨R,C,hr,hc,h⟩ := ih (nextSet S) (semialgebraic_nextSet hs) (next_bounded hb)
    obtain ⟨D,hd,h'⟩ := step_bounds hs hb hc h
    exact ⟨joinSet R,D,semialgebraic_joinSet hr,hd,h'⟩

end VolumeBoxes

theorem volume_boxes {ι : Type} [Fintype ι] (n : ℕ) (S : Set ((ι ⊕ Fin n) → ℝ))
    (hs : TS.IsSemialgebraic S)
    (hb : ∀ (p : ι → ℝ) (x : Fin n → ℝ), Sum.elim p x ∈ S → ∀ i, |x i| ≤ 1) :
    ∃ (R : Set ((ι ⊕ Fin n) → ℝ)) (C : ℝ), TS.IsSemialgebraic R ∧ 0 < C ∧
      ∀ p : ι → ℝ, (∀ m : Fin n → ℕ,
        Sum.elim p (fun i => Real.exp (-(m i : ℝ))) ∈ R →
        ENNReal.ofReal (Real.exp (-(∑ i, (m i : ℝ)))) ≤ volume {x | Sum.elim p x ∈ S}) ∧
      volume {x | Sum.elim p x ∈ S} ≤ ENNReal.ofReal C * ∑' m : Fin n → ℕ,
        if Sum.elim p (fun i => Real.exp (-(m i : ℝ))) ∈ R then
          ENNReal.ofReal (Real.exp (-(∑ i, (m i : ℝ)))) else 0 :=
  VolumeBoxes.generate n S hs hb

end Flatness.Local
