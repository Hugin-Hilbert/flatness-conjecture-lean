import Flatness.BinAtomsPoly

/-! Atomic logarithmic weights on the real chart. In particular the
zero locus receives exp(log 0) = 1, in accordance with Lean's logarithm. -/
noncomputable section
open MvPolynomial Set Real
namespace Flatness.Local
open BinAtoms
variable {n d k : ℕ}

private lemma exp_log_le_sa {ι : Type} (g : (ι → ℝ) → ℝ) (h : ∀ z, 0 ≤ g z)
    (hs : ∀ q : MvPolynomial ι ℝ, TS.IsSemialgebraic {z | g z ≤ eval z q})
    (q : MvPolynomial ι ℝ) : TS.IsSemialgebraic {z | exp (log (g z)) ≤ eval z q} := by
  have hzero : TS.IsSemialgebraic {z | g z = 0} := by
    convert hs 0 using 1
    ext z
    simp [le_antisymm_iff, h]
  have hone : TS.IsSemialgebraic {z | 1 ≤ eval z q} := by
    convert TS.isSemialgebraic_nonneg (q-1) using 1
    ext z
    simp only [mem_setOf_eq,map_sub,map_one,sub_nonneg]
  convert (hzero.inter hone).union (hzero.compl.inter (hs q)) using 1
  ext z
  by_cases hz : g z = 0
  · simp [hz]
  · simp [hz,exp_log ((h z).lt_of_ne (Ne.symm hz))]

theorem L_saAtom (f : Poly n) : SAAtom (L f) := by
  intro k x q
  let u := fun z : BinSpace n k => chartPoint x (z (.inl (.inl ()))) (fun i => z (.inr i))
  exact exp_log_le_sa (fun z => ‖eval (u z) f‖) (fun _ => norm_nonneg _)
    (CPoly.eval_poly (u := u) (CPoly.chart x) f).norm_le q

theorem radial_saAtom (a : Point n) : SAAtom (radial a) := by
  intro k x q
  let u := fun z : BinSpace n k => chartPoint x (z (.inl (.inl ()))) (fun i => z (.inr i)) - a
  have hu (i : Fin n) : CPoly (fun z => u z i) :=
    (CPoly.chart (k := k) x i).sub (CPoly.const (a i))
  exact exp_log_le_sa (fun z => ‖u z‖) (fun _ => norm_nonneg _) (CPoly.pi_le hu) q

theorem linear_saAtom (e : Point n ≃L[ℂ] (Point d × Point k)) (a : Point n) :
    SAAtom (fun y => log ‖(e (y-a)).1‖) := by
  intro l x q
  let u := fun z : BinSpace n l => chartPoint x (z (.inl (.inl ()))) (fun i => z (.inr i)) - a
  have hu (i : Fin n) : CPoly (fun z => u z i) :=
    (CPoly.chart (k := l) x i).sub (CPoly.const (a i))
  exact exp_log_le_sa (fun z => ‖(e (u z)).1‖) (fun _ => norm_nonneg _)
    (CPoly.pi_le (u := fun z => (e (u z)).1) (CPoly.linear hu e)) q

theorem block_saAtom (S : Finset (Poly n)) (h : S.Nonempty) : SAAtom (block S h) := by
  intro k x q
  convert TS.IsSemialgebraic.iInter (fun f : S => L_saAtom f.val x q) using 1
  ext z
  simp only [mem_setOf_eq,mem_iInter]
  let y := chartPoint x (z (.inl (.inl ()))) (fun i => z (.inr i))
  constructor
  · exact fun he f => (exp_le_exp.mpr (block_le h f.property y)).trans he
  · intro ht
    obtain ⟨f,hf,hmax⟩ := Finset.exists_mem_eq_sup' h (fun f => L f y)
    change exp (block S h y) ≤ _
    rw [block,Finset.sup'_apply,hmax]
    exact ht ⟨f,hf⟩

theorem chart_ball (x : Point n) (k : ℕ) :
    TS.IsSemialgebraic {z : BinSpace n k |
      chartPoint x (z (.inl (.inl ()))) (fun i => z (.inr i)) ∈ Metric.ball x (z (.inl (.inl ())))} := by
  let u := fun z : BinSpace n k => chartPoint x (z (.inl (.inl ()))) (fun i => z (.inr i)) - x
  have hu (i : Fin n) : CPoly (fun z => u z i) :=
    (CPoly.chart (k := k) x i).sub (CPoly.const (x i))
  simpa only [Metric.mem_ball,dist_eq_norm,eval_X,u] using
    (CPoly.pi_lt (u := u) hu (X (Sum.inl (Sum.inl ()))))

end Flatness.Local
