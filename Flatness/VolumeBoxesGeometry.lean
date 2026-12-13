import TSBridge
import Flatness.FiberLength
import Mathlib.Tactic.Linarith

/-! Eliminate one real coordinate, keeping an interval length as a new parameter. -/
noncomputable section
open Set MvPolynomial TS

namespace Flatness.Local.VolumeBoxes
variable {ι κ : Type} {n : ℕ}

def prepend {α : Type} (r : α) (p : ι → α) : Option ι → α := fun o => o.elim r p

lemma header {P : (ι → ℝ) → ℝ → Prop}
    (h : IsSemialgebraic {w : Option ι → ℝ | P (fun i => w (some i)) (w none)}) :
    IsSemialgebraic {v | ∃ t, P v t} := by
  convert h.image_proj using 1
  ext v
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨prepend t v,ht,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w none,hw⟩

lemma pull {S : Set (ι → ℝ)} (hs : IsSemialgebraic S) (u : ι → κ) :
    IsSemialgebraic {x : κ → ℝ | (fun i => x (u i)) ∈ S} := by
  simpa only [eval_X] using hs.preimage_poly (fun i => X (u i))

lemma lt_eval (p q : MvPolynomial ι ℝ) :
    IsSemialgebraic {z | eval z p < eval z q} := by
  convert isSemialgebraic_pos (q-p) using 1
  ext z
  rw [mem_setOf_eq,mem_setOf_eq,map_sub,sub_pos]

lemma lt_sum (i j k : ι) :
    IsSemialgebraic {z : ι → ℝ | z i < z j + z k} := by
  convert lt_eval (X i) (X j + X k) using 1
  ext z
  rw [mem_setOf_eq,mem_setOf_eq,map_add,eval_X,eval_X,eval_X]

def intervalSet (S : Set (Option ι → ℝ)) : Set (Option ι → ℝ) :=
  {w | 0 < w none ∧ ∃ a, Ioo a (a + w none) ⊆ fiberSet S (fun i => w (some i))}

lemma semialgebraic_intervalSet {S : Set (Option ι → ℝ)} (hs : IsSemialgebraic S) :
    IsSemialgebraic (intervalSet S) := by
  have hpos : IsSemialgebraic {w : Option ι → ℝ | 0 < w none} := by
    simpa only [eval_X] using isSemialgebraic_pos (X (none : Option ι))
  apply hpos.inter
  apply header (P := fun w a => Ioo a (a + w none) ⊆ fiberSet S (fun i => w (some i)))
  let P := fun (p : Option (Option ι) → ℝ) (t : ℝ) =>
    (p none < t ∧ t < p none + p (some none)) ∧
      prepend t (fun i => p (some (some i))) ∉ S
  have bad : IsSemialgebraic {p | ∃ t, P p t} := by
    apply header (P := P)
    let J := Option (Option (Option ι))
    have ha : IsSemialgebraic {z : J → ℝ | z (some none) < z none} := by
      simpa only [eval_X] using lt_eval (X (some none)) (X (none : J))
    have hb : IsSemialgebraic {z : J → ℝ | z none < z (some none) + z (some (some none))} := by
      exact lt_sum none (some none) (some (some none))
    have ht := pull hs (fun o : Option ι => o.elim (none : J) fun i => some (some (some i)))
    have hEq (z : J → ℝ) :
        prepend (z none) (fun i => z (some (some (some i)))) =
          (fun o : Option ι => z (o.elim none fun i => some (some (some i)))) := by
      funext o
      cases o <;> rfl
    simp only [P,hEq]
    exact (ha.inter hb).inter ht.compl
  convert bad.compl using 1
  ext p
  simp only [Set.mem_setOf_eq,Set.mem_compl_iff]
  constructor
  · rintro h ⟨t,ht,hbad⟩
    exact hbad (h ht)
  · intro h t ht
    by_contra hbad
    exact h ⟨t,ht,hbad⟩

def splitCoord (ι : Type) (n : ℕ) : ι ⊕ Fin (n+1) → Option (ι ⊕ Fin n) :=
  Sum.elim (fun i => some (.inl i)) (Fin.cons none fun j => some (.inr j))

def insertCoord (ι : Type) (n : ℕ) : Option (ι ⊕ Fin n) → Option ι ⊕ Fin n :=
  fun o => o.elim (.inl none) (Sum.elim (fun i => .inl (some i)) Sum.inr)

def splitSet (S : Set (ι ⊕ Fin (n+1) → ℝ)) : Set (Option (ι ⊕ Fin n) → ℝ) :=
  {x | (fun i => x (splitCoord ι n i)) ∈ S}

def nextSet (S : Set (ι ⊕ Fin (n+1) → ℝ)) : Set (Option ι ⊕ Fin n → ℝ) :=
  {x | (fun i => x (insertCoord ι n i)) ∈ intervalSet (splitSet S)}

def joinSet (R : Set (Option ι ⊕ Fin n → ℝ)) : Set (ι ⊕ Fin (n+1) → ℝ) :=
  {x | Sum.elim (prepend (x (.inr 0)) (fun i => x (.inl i)))
       (fun j => x (.inr j.succ)) ∈ R}

lemma semialgebraic_splitSet {S : Set (ι ⊕ Fin (n+1) → ℝ)} (hs : IsSemialgebraic S) :
    IsSemialgebraic (splitSet S) := pull hs (splitCoord ι n)

lemma semialgebraic_nextSet {S : Set (ι ⊕ Fin (n+1) → ℝ)} (hs : IsSemialgebraic S) :
    IsSemialgebraic (nextSet S) :=
  pull (semialgebraic_intervalSet (semialgebraic_splitSet hs)) (insertCoord ι n)

lemma semialgebraic_joinSet {R : Set (Option ι ⊕ Fin n → ℝ)} (hr : IsSemialgebraic R) :
    IsSemialgebraic (joinSet R) := by
  let u : Option ι ⊕ Fin n → ι ⊕ Fin (n+1) :=
    Sum.elim (fun o => o.elim (.inr 0) Sum.inl) (fun i => .inr i.succ)
  have he (x : ι ⊕ Fin (n+1) → ℝ) : Sum.elim (prepend (x (.inr 0)) (fun i => x (.inl i)))
       (fun j => x (.inr j.succ)) = (fun i => x (u i)) := by
    funext j
    rcases j with ((_|i)|i) <;> rfl
  unfold joinSet
  simp_rw [he]
  exact pull hr u

lemma split_mem {S : Set (ι ⊕ Fin (n+1) → ℝ)}
    {p : ι → ℝ} {x : Fin n → ℝ} {t : ℝ} :
    t ∈ fiberSet (splitSet S) (Sum.elim p x) ↔ Sum.elim p (Fin.cons t x) ∈ S := by
  have he : (fun i => (splitCoord ι n i).elim t (Sum.elim p x)) = Sum.elim p (Fin.cons t x) := by
    funext j
    rcases j with (j|j)
    · rfl
    · cases j using Fin.cases <;> simp [splitCoord]
  exact iff_of_eq (congrArg (· ∈ S) he)

lemma next_mem {S : Set (ι ⊕ Fin (n+1) → ℝ)}
    {p : ι → ℝ} {x : Fin n → ℝ} {r : ℝ} :
    Sum.elim (prepend r p) x ∈ nextSet S ↔
      0 < r ∧ ∃ a, Ioo a (a+r) ⊆ fiberSet (splitSet S) (Sum.elim p x) := by
  have he : (fun i => Sum.elim (prepend r p) x (insertCoord ι n (some i))) = Sum.elim p x := by
    funext i
    cases i <;> rfl
  change (0 < r ∧ ∃ a, Ioo a (a+r) ⊆ fiberSet (splitSet S)
    (fun i => Sum.elim (prepend r p) x (insertCoord ι n (some i)))) ↔ _
  rw [he]

lemma next_bounded {S : Set (ι ⊕ Fin (n+1) → ℝ)}
    (hb : ∀ p : ι → ℝ, ∀ x : Fin (n+1) → ℝ, Sum.elim p x ∈ S → ∀ i, |x i| ≤ 1) :
    ∀ p : Option ι → ℝ, ∀ x : Fin n → ℝ, Sum.elim p x ∈ nextSet S → ∀ i, |x i| ≤ 1 := by
  intro p x hx i
  have he : prepend (p none) (fun j => p (some j)) = p := funext fun j => by cases j <;> rfl
  rw [← he] at hx
  obtain ⟨hr,a,ha⟩ := next_mem.mp hx
  obtain ⟨t,ht⟩ := exists_between (lt_add_of_pos_right a hr)
  have htx := split_mem.mp (ha ht)
  simpa only [Fin.cons_succ] using hb _ _ htx i.succ

end Flatness.Local.VolumeBoxes
