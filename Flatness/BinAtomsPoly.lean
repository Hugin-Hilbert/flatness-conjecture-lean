import Flatness.BinAtomsDef

/-! Complex polynomial expressions on real coordinates have polynomial squared
norm. Their sublevel sets and the corresponding sup-norm tests are therefore
semialgebraic, also when the dimension of a coordinate block is zero. -/
noncomputable section
open MvPolynomial Set
namespace Flatness.Local.BinAtoms
variable {ι : Type} {n d k : ℕ}

def CPoly (f : (ι → ℝ) → ℂ) : Prop :=
  ∃ p q : MvPolynomial ι ℝ, ∀ x, (f x).re = eval x p ∧ (f x).im = eval x q

namespace CPoly

variable {f g : (ι → ℝ) → ℂ}

lemma const (c : ℂ) : CPoly (ι := ι) (fun _ => c) :=
  ⟨C c.re,C c.im,by simp⟩

lemma coord (i : ι) : CPoly (fun x : ι → ℝ => (x i : ℂ)) :=
  ⟨X i,0,by simp⟩

lemma add (hf : CPoly f) (hg : CPoly g) : CPoly (fun x => f x + g x) := by
  obtain ⟨a,b,hab⟩ := hf
  obtain ⟨c,d,hcd⟩ := hg
  refine ⟨a+c,b+d,fun x => ?_⟩
  simp [(hab x).1,(hab x).2,(hcd x).1,(hcd x).2]

lemma sub (hf : CPoly f) (hg : CPoly g) : CPoly (fun x => f x - g x) := by
  obtain ⟨a,b,hab⟩ := hf
  obtain ⟨c,d,hcd⟩ := hg
  refine ⟨a-c,b-d,fun x => ?_⟩
  simp [(hab x).1,(hab x).2,(hcd x).1,(hcd x).2]

lemma mul (hf : CPoly f) (hg : CPoly g) : CPoly (fun x => f x * g x) := by
  obtain ⟨a,b,hab⟩ := hf
  obtain ⟨c,d,hcd⟩ := hg
  refine ⟨a*c-b*d,a*d+b*c,fun x => ?_⟩
  simp [Complex.mul_re,Complex.mul_im,(hab x).1,(hab x).2,(hcd x).1,(hcd x).2]

lemma sum {κ : Type*} (s : Finset κ) {u : κ → (ι → ℝ) → ℂ} (h : ∀ i, CPoly (u i)) :
    CPoly (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (ι := ι) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

lemma chart (x : Point n) (i : Fin n) :
    CPoly (fun z : BinSpace n k => chartPoint x (z (.inl (.inl ()))) (fun j => z (.inr j)) i) := by
  exact (const (x i)).add ((coord (Sum.inl (Sum.inl ()))).mul
    ((coord (Sum.inr (Fin.castAdd n i))).add
      ((coord (Sum.inr (Fin.natAdd n i))).mul (const Complex.I))))

lemma eval_poly {u : (ι → ℝ) → Point n} (hu : ∀ i, CPoly (fun z => u z i)) (f : Poly n) :
    CPoly (fun z => eval (u z) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact const _
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f i hf => simp only [map_mul,eval_X]; exact hf.mul (hu i)

lemma linear {u : (ι → ℝ) → Point n} (hu : ∀ i, CPoly (fun z => u z i))
    (e : Point n ≃L[ℂ] (Point d × Point k)) (i : Fin d) :
    CPoly (fun z => (e (u z)).1 i) := by
  have heq : (fun z => (e (u z)).1 i) =
      fun z => ∑ j, u z j * (e (Pi.single j 1)).1 i := by
    funext z
    have hz : u z = ∑ j, u z j • (Pi.single j 1 : Point n) := by
      ext l
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hz,map_sum]
    simp [map_smul, Prod.fst_sum, Finset.sum_apply]
  rw [heq]
  exact sum _ (u := fun j z => u z j * (e (Pi.single j 1)).1 i)
    fun j => (hu j).mul (const _)

lemma sq (hf : CPoly f) : ∃ p : MvPolynomial ι ℝ, ∀ x, ‖f x‖ ^ 2 = eval x p := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a*a+b*b,fun x => ?_⟩
  simp [Complex.sq_norm,Complex.normSq_apply,(h x).1,(h x).2]

lemma norm_le (hf : CPoly f) (q : MvPolynomial ι ℝ) :
    TS.IsSemialgebraic {z | ‖f z‖ ≤ eval z q} := by
  obtain ⟨p,h⟩ := hf.sq
  convert (TS.isSemialgebraic_nonneg q).inter (TS.isSemialgebraic_nonneg (q^2-p)) using 1
  ext z
  simp only [mem_setOf_eq,mem_inter_iff,map_sub,map_pow,sub_nonneg,← h]
  exact ⟨fun he => ⟨(norm_nonneg _).trans he,pow_le_pow_left₀ (norm_nonneg _) he _⟩,
    fun he => (sq_le_sq₀ (norm_nonneg _) he.1).mp he.2⟩

lemma norm_lt (hf : CPoly f) (q : MvPolynomial ι ℝ) :
    TS.IsSemialgebraic {z | ‖f z‖ < eval z q} := by
  obtain ⟨p,h⟩ := hf.sq
  convert (TS.isSemialgebraic_pos q).inter (TS.isSemialgebraic_pos (q^2-p)) using 1
  ext z
  simp only [mem_setOf_eq,mem_inter_iff,map_sub,map_pow,sub_pos,← h]
  constructor
  · intro he
    have hq := (norm_nonneg _).trans_lt he
    exact ⟨hq,(sq_lt_sq₀ (norm_nonneg _) hq.le).mpr he⟩
  · exact fun he => (sq_lt_sq₀ (norm_nonneg _) he.1.le).mp he.2

lemma pi_le {u : (ι → ℝ) → Point n} (hu : ∀ i, CPoly (fun z => u z i))
    (q : MvPolynomial ι ℝ) : TS.IsSemialgebraic {z | ‖u z‖ ≤ eval z q} := by
  convert (TS.isSemialgebraic_nonneg q).inter (TS.IsSemialgebraic.iInter
    (fun i => (hu i).norm_le q)) using 1
  ext z
  simp only [mem_setOf_eq,mem_inter_iff,mem_iInter]
  exact ⟨fun he => ⟨(norm_nonneg _).trans he,fun i => (norm_le_pi_norm _ i).trans he⟩,
    fun he => (pi_norm_le_iff_of_nonneg he.1).mpr he.2⟩

lemma pi_lt {u : (ι → ℝ) → Point n} (hu : ∀ i, CPoly (fun z => u z i))
    (q : MvPolynomial ι ℝ) : TS.IsSemialgebraic {z | ‖u z‖ < eval z q} := by
  convert (TS.isSemialgebraic_pos q).inter (TS.IsSemialgebraic.iInter
    (fun i => (hu i).norm_lt q)) using 1
  ext z
  simp only [mem_setOf_eq,mem_inter_iff,mem_iInter]
  exact ⟨fun he => ⟨(norm_nonneg _).trans_lt he,fun i => (norm_le_pi_norm _ i).trans_lt he⟩,
    fun he => (pi_norm_lt_iff he.1).mpr he.2⟩

end CPoly
end Flatness.Local.BinAtoms
