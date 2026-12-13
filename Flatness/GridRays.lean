import Mathlib.Order.WellFoundedSet
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int

/-!
For grid sets determined by bounded integer thresholds of fixed linear forms,
Dickson's lemma gives a finite list of possible ray directions. We apply it
first to the positive and negative parts at threshold zero, then at the two
endpoints of the given threshold range.
-/

noncomputable section
open Finset
namespace Flatness.Local
variable {ι : Type*} [Fintype ι]

namespace GridRays

def form (a : ι → ℤ) (k : ι → ℕ) := ∑ i, a i * (k i : ℤ)

lemma form_add (a : ι → ℤ) (k l : ι → ℕ) :
    form a (k + l) = form a k + form a l := by
  simp only [form, Pi.add_apply, Nat.cast_add, mul_add, sum_add_distrib]

lemma form_smul (a : ι → ℤ) (m : ℕ) (d : ι → ℕ) :
    form a (m • d) = (m : ℤ) * form a d := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def lift (B : Finset (ι → ℤ)) (N : ℕ) (k : ι → ℕ) :
    (ι → ℕ) × (B → ℕ) × (B → ℕ) :=
  (k, fun a => (form a.val k + N).toNat, fun a => ((N : ℤ) - form a.val k).toNat)

/-- A finite set of lower witnesses for a fixed set and threshold. -/
lemma finite_bases (B : Finset (ι → ℤ)) (N : ℕ) (S : Set (ι → ℕ)) :
    ∃ F : Finset (ι → ℕ), (∀ d ∈ F, d ∈ S) ∧
      ∀ k ∈ S, ∃ u ∈ F, lift B N u ≤ lift B N k := by
  classical
  let A := lift B N '' S
  let M := {v | Minimal (· ∈ A) v}
  have hA := Set.isPWO_of_wellQuasiOrderedLE A
  have hM : M.Finite := (setOf_minimal_antichain (· ∈ A)).finite_of_partiallyWellOrderedOn
    (hA.mono (setOf_minimal_subset _))
  let F := (hM.image Prod.fst).toFinset
  refine ⟨F, ?_, ?_⟩
  · intro d hd
    obtain ⟨v,hv,rfl⟩ := (hM.image Prod.fst).mem_toFinset.mp hd
    obtain ⟨u,hu,rfl⟩ := hv.1
    exact hu
  · intro k hk
    obtain ⟨v,hv,hmin⟩ := hA.exists_le_minimal (show lift B N k ∈ A from ⟨k,hk,rfl⟩)
    obtain ⟨u,hu,rfl⟩ := hmin.1
    exact ⟨u,(hM.image Prod.fst).mem_toFinset.mpr ⟨_,hmin,rfl⟩,hv⟩

/-- Removing a conformal summand leaves a conformal remainder. -/
lemma remainder {B : Finset (ι → ℤ)} {d w : ι → ℕ}
    (hd : lift B 0 d ≤ lift B 0 (d+w)) : lift B 0 w ≤ lift B 0 (d+w) := by
  refine ⟨fun i => Nat.le_add_left _ _, ?_, ?_⟩
  all_goals
    intro a
    have hp := hd.2.1 a
    have hn := hd.2.2 a
    simp only [lift, form_add] at hp hn ⊢
    omega

/-- Every nonnegative integer vector decomposes into directions from a fixed
finite list. Each summand has the same weak signs as the total for every form. -/
lemma generators (B : Finset (ι → ℤ)) :
    ∃ D : Finset (ι → ℕ), (∀ d ∈ D, d ≠ 0) ∧ ∀ k : ι → ℕ,
      ∃ c : (ι → ℕ) → ℕ, k = ∑ d ∈ D, c d • d ∧
        ∀ d ∈ D, c d ≠ 0 → lift B 0 d ≤ lift B 0 k := by
  classical
  obtain ⟨D,hD,hcover⟩ := finite_bases B 0 {d | d ≠ 0}
  refine ⟨D,hD,?_⟩
  intro k
  induction k using (wellFounded_lt (α := ι → ℕ)).induction with
  | h k ih =>
    by_cases hk : k = 0
    · exact ⟨fun _ => 0,by simp [hk],fun _ _ h => False.elim (h rfl)⟩
    obtain ⟨d,hd,hdk⟩ := hcover k hk
    choose w hw using fun i => Nat.exists_eq_add_of_le (show d i ≤ k i from hdk.1 i)
    have he : k = d + w := funext hw
    have hwk : w < k := lt_of_le_of_ne
      (show w ≤ k from fun i => (hw i).symm ▸ Nat.le_add_left (w i) (d i)) (by
      intro heq
      apply hD d hd
      ext i
      have := congrFun heq i
      have hi := hw i
      change d i = 0
      omega)
    obtain ⟨c,hc,hc'⟩ := ih w hwk
    refine ⟨fun x => (if d = x then 1 else 0) + c x,?_,?_⟩
    · simp only [add_smul, sum_add_distrib, ite_smul, one_smul, zero_smul, sum_ite_eq,
        if_pos hd, ← hc]
      exact he
    · intro e he' hn
      by_cases h : d = e
      · exact h ▸ hdk
      have hne : c e ≠ 0 := by simpa [h] using hn
      apply (hc' e he' hne).trans
      rw [he] at hdk ⊢
      exact remainder hdk

/-- If u lies below k in the shifted order, every conformal summand of
k-u moves further into the same threshold cell when added to k. -/
lemma same_cell {B : Finset (ι → ℤ)} {N : ℕ} {u w d : ι → ℕ}
    (hu : lift B N u ≤ lift B N (u+w)) (hd : lift B 0 d ≤ lift B 0 w)
    (m : ℕ) (a : ι → ℤ) (ha : a ∈ B) (b : ℤ) (hb : |b| ≤ (N : ℤ)) :
    form a (u+w) ≤ b ↔ form a (u+w+m • d) ≤ b := by
  have hup := hu.2.1 ⟨a,ha⟩
  have hun := hu.2.2 ⟨a,ha⟩
  have hdp := hd.2.1 ⟨a,ha⟩
  have hdn := hd.2.2 ⟨a,ha⟩
  simp only [lift, form_add, form_smul] at hup hun hdp hdn ⊢
  obtain ⟨hl,hr⟩ := abs_le.mp hb
  constructor
  · intro h
    have he : form a d ≤ 0 := by omega
    exact (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) he)).trans h
  · intro h
    by_contra! h'
    have he : 0 ≤ form a d := by omega
    exact h'.not_ge ((le_add_of_nonneg_right
      (mul_nonneg (Int.natCast_nonneg m) he)).trans h)

end GridRays

open GridRays in
/-- A finite set D of possible ray directions works uniformly in the threshold.
For each grid set S, the contributing directions are realized along infinite
rays in S. Finite translates of the monoid they generate cover S. -/
theorem grid_rays (B : Finset (ι → ℤ)) :
    ∃ D : Finset (ι → ℕ), ∀ (N : ℕ) (S : Set (ι → ℕ)),
      (∀ k l : ι → ℕ, (∀ a ∈ B, ∀ b : ℤ, |b| ≤ (N : ℤ) →
        ((∑ i, a i * (k i : ℤ)) ≤ b ↔ (∑ i, a i * (l i : ℤ)) ≤ b)) →
        (k ∈ S ↔ l ∈ S)) →
      ∃ T ⊆ D, (∀ d ∈ T, d ≠ 0 ∧ ∃ k, ∀ m : ℕ, k + m • d ∈ S) ∧
        ∃ F : Finset (ι → ℕ), ∀ k ∈ S, ∃ u ∈ F,
          ∃ c : (ι → ℕ) → ℕ, k = u + ∑ d ∈ T, c d • d := by
  classical
  obtain ⟨D,hD,hgen⟩ := generators B
  refine ⟨D,?_⟩
  intro N S hS
  let T := D.filter fun d => ∃ k, ∀ m : ℕ, k + m • d ∈ S
  have hTD : T ⊆ D := filter_subset _ _
  obtain ⟨F,_,hF⟩ := finite_bases B N S
  refine ⟨T,hTD,fun d hd => ⟨hD d (hTD hd),(mem_filter.mp hd).2⟩,F,?_⟩
  intro k hk
  obtain ⟨u,hu,huk⟩ := hF k hk
  choose w hw using fun i => Nat.exists_eq_add_of_le (show u i ≤ k i from huk.1 i)
  have he : k = u + w := funext hw
  rw [he] at huk hk ⊢
  obtain ⟨c,hc,hc'⟩ := hgen w
  refine ⟨u,hu,c,congrArg (u + ·) (hc.trans (sum_subset hTD ?_).symm)⟩
  intro d hd hnt
  by_cases hz : c d = 0
  · rw [hz,zero_smul]
  apply False.elim
  apply hnt
  refine mem_filter.mpr ⟨hd,u+w,fun m => ?_⟩
  exact (hS _ _ (same_cell huk (hc' d hd hz) m)).mp hk

end Flatness.Local
