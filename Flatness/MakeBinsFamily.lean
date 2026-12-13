import Flatness.MakeBinsCore

/-! A simultaneous binning for two finite linear combinations of atoms. -/
noncomputable section
open Real Set MvPolynomial
namespace Flatness.Local
variable {n k : ℕ} {ψ v : Weight n}

private def binChart (x : Point n) (z : BinSpace n k) :=
  chartPoint x (z (.inl (.inl ()))) (fun j => z (.inr j))

private def binRegion (x : Point n) (u : Fin k → Weight n) : Set (BinSpace n k) :=
  {z | binChart x z ∈ Metric.ball x (z (.inl (.inl ()))) ∧
    ∀ i, bucket (z (.inl (.inr i))) (u i (binChart x z))}

private lemma sa_clipped (h : SAAtom ψ) (x : Point n)
    (q : MvPolynomial ((Unit ⊕ Fin k) ⊕ Fin (n+n)) ℝ) :
    TS.IsSemialgebraic {z : BinSpace n k | exp (min 0 (ψ (binChart x z))) ≤ eval z q} := by
  have hs := (TS.isSemialgebraic_nonneg (q-1)).union (h x q)
  convert hs using 1
  ext z
  have he (t : ℝ) : exp (min 0 t) = min 1 (exp t) := by
    rcases le_total 0 t with ht|ht
    · rw [min_eq_left ht, min_eq_left (one_le_exp ht), exp_zero]
    · rw [min_eq_right ht, min_eq_right (exp_le_one_iff.mpr ht)]
  simp only [mem_setOf_eq,he,min_le_iff,mem_union,map_sub,map_one,sub_nonneg,binChart]

private lemma sa_bucket (h : SAAtom ψ) (x : Point n) (i : Fin k) :
    TS.IsSemialgebraic {z : BinSpace n k |
      bucket (z (.inl (.inr i))) (ψ (binChart x z))} := by
  let q : MvPolynomial ((Unit ⊕ Fin k) ⊕ Fin (n+n)) ℝ := X (.inl (.inr i))
  have hs := (sa_clipped h x (C (exp (-1)) * q)).compl.inter (sa_clipped h x q)
  convert hs using 1
  ext z
  simp only [mem_setOf_eq,bucket,mem_inter_iff,mem_compl_iff,map_mul,eval_C,q,eval_X,not_le]

private lemma binRegion_sa (x : Point n) {u : Fin k → Weight n}
    (h : ∀ i, SAAtom (u i))
    (hb : TS.IsSemialgebraic {z : BinSpace n k |
      chartPoint x (z (.inl (.inl ()))) (fun j => z (.inr j)) ∈ Metric.ball x (z (.inl (.inl ())))}) :
    TS.IsSemialgebraic (binRegion x u) := by
  convert hb.inter (TS.IsSemialgebraic.iInter fun i => sa_bucket (h i) x i) using 1
  ext z
  simp only [binRegion, binChart,mem_inter_iff,mem_iInter,mem_setOf_eq]

lemma bin_error {u : Fin k → Weight n} (hu : ∀ i, LogForm (u i))
    (x : Point n) (r : ℝ) (a : V k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : Fin k → ℕ) (y : Point n), y ∈ Metric.ball x r →
      (∀ i, bucket (gridVal m i) (u i y)) →
      |(∑ i, a i * u i y) + binDot a m| ≤ C := by
  choose B hB hb using fun i => (hu i).upper_on_ball x r
  refine ⟨∑ i, |a i| * (B i+1),Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (add_nonneg (hB i) one_pos.le),?_⟩
  intro m y hy h
  rw [binDot,← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_add,abs_mul]
  exact mul_le_mul_of_nonneg_left (bucket_error (hB i) (hb i y hy) (h i)) (abs_nonneg _)

theorem bins_of_atoms (x : Point n) (u : Fin k → Weight n) (a b : V k) (hb : ∀ i, 0 ≤ b i)
    (hform : ∀ i, LogForm (u i)) (hsa : ∀ i, SAAtom (u i))
    (hψ : ∀ y, ψ y = ∑ i, a i * u i y) (hv : ∀ y, v y = ∑ i, b i * u i y)
    (hball : TS.IsSemialgebraic {z : BinSpace n k |
      chartPoint x (z (.inl (.inl ()))) (fun j => z (.inr j)) ∈ Metric.ball x (z (.inl (.inl ())))}) :
    Nonempty (BinData x ψ v k) := by
  refine ⟨⟨binRegion x u, binRegion_sa x hsa hball,?_,a,b,hb,?_,?_⟩⟩
  · intro p y h
    exact chart_bounded (x := x) (r := p (.inl ())) (y := y) h.1
  · intro r _ y
    let z := chartPoint x r y
    by_cases hz : z ∈ Metric.ball x r
    · left
      refine ⟨⟨fun i => ⌊-min 0 (u i z)⌋₊,⟨hz,fun i => (bucket_iff _ _).mpr rfl⟩,?_⟩,hz⟩
      intro m hm
      exact funext fun i => ((bucket_iff (u i z) (m i)).mp (hm.2 i)).symm
    · exact Or.inr ⟨fun _ hm => hz hm.1,hz⟩
  · intro r _
    obtain ⟨C,hC,ha⟩ := bin_error hform x r a
    obtain ⟨D,_,hb'⟩ := bin_error hform x r b
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    intro m y hy
    rw [hψ,hv]
    exact ⟨(ha m _ hy.1 hy.2).trans (le_max_left _ _),
      (hb' m _ hy.1 hy.2).trans (le_max_right _ _)⟩

end Flatness.Local
