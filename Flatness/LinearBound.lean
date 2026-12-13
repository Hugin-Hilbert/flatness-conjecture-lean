import Flatness.RadialIntegral

/-! A first-order comparison suffices for the Euclidean cost bound.
At an E-coordinate position, r is controlled by the selected E coordinates
and by generators of the prime. The quadratic remainder can be absorbed. -/
open MvPolynomial Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Flatness.Local
variable {n E : ℕ} {x : Point n} {P : Ideal (Poly n)}

lemma complete_coordinates (u : Fin E → Fin n) (hu : Function.Injective u) :
    ∃ e : Point n ≃L[ℂ] (Point E × Point (n-E)),
      ∀ (z : Point n) i, (e z).1 i = z (u i) := by
  classical
  let A := Set.range u
  let a : Fin E ≃ A := Equiv.ofInjective u hu
  let b : Fin (n-E) ≃ (Aᶜ : Set (Fin n)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_compl_set,
      ← Fintype.card_congr a,Fintype.card_fin,Fintype.card_fin])).symm
  let r : Fin E ⊕ Fin (n-E) ≃ Fin n :=
    (Equiv.sumCongr a b).trans (Equiv.sumCompl (· ∈ A))
  let e := (LinearEquiv.funCongrLeft ℂ ℂ r).trans
    (LinearEquiv.sumPiEquivProdPi ℂ _ _ (fun _ => ℂ))
  exact ⟨e.toContinuousLinearEquiv,fun z i => rfl⟩

private def controlled (x : Point n) (g : Weight n) (h : ∀ z, 0 ≤ g z) :
    Ideal (Poly n) where
  carrier := {f | ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 x, ‖eval z f‖ ≤ C*g z}
  zero_mem' := ⟨1,one_pos,Eventually.of_forall fun z => by simpa using h z⟩
  add_mem' := by
    rintro f p ⟨a,ha,hf⟩ ⟨b,hb,hp⟩
    refine ⟨a+b,add_pos ha hb,?_⟩
    filter_upwards [hf,hp] with z hz hw
    rw [map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add hz hw)
  smul_mem' := by
    rintro p f ⟨a,ha,hf⟩
    obtain ⟨b,hb,hp⟩ := order_zero x p
    refine ⟨b*a,mul_pos hb ha,?_⟩
    filter_upwards [hf,hp] with z hz hw
    rw [smul_eq_mul,map_mul,norm_mul,mul_assoc]
    rw [pow_zero,mul_one] at hw
    exact mul_le_mul hw hz (norm_nonneg _) hb.le

lemma norm_le_exp_log (z : ℂ) : ‖z‖ ≤ exp (log ‖z‖) := by
  rcases (norm_nonneg z).eq_or_lt with h|h
  · rw [← h]; exact (exp_pos _).le
  · exact (exp_log h).symm.le

private lemma compare_first_order (hn : 0 < n) {g : Weight n} (hg : ∀ z, 0 < g z)
    (h : pointIdeal x ≤ controlled x (fun y => g y + ‖y-x‖^2)
        (fun y => add_nonneg (hg y).le (sq_nonneg _))) :
    ∃ C : ℝ, ∀ᶠ y in near x, radial x y ≤ log (g y) + C := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have he (j : Fin n) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ‖(y-x) j‖ ≤ C*(g y + ‖y-x‖^2) := by
    obtain ⟨C,hC,hj⟩ := h (offset_mem x j)
    exact ⟨C,hC,by simpa [offset] using hj⟩
  choose C hp hc using he
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image C Finset.univ_nonempty
  have hC := hp j
  have hsmall : ∀ᶠ y in 𝓝 x, ‖y-x‖ < 1/(2*C j) := by
    filter_upwards [Metric.ball_mem_nhds x (show (0:ℝ)<1/(2*C j) by positivity)] with y hy
    exact (dist_eq_norm y x) ▸ (Metric.mem_ball.mp hy)
  refine ⟨log (2*C j),?_⟩
  have hall := Filter.eventually_all.mpr hc
  filter_upwards [hall.filter_mono inf_le_left,hsmall.filter_mono inf_le_left,
    (volume.ae_ne x).filter_mono inf_le_right] with y hy hδ hne
  have hr : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hs : ‖y-x‖ ≤ C j * (g y + ‖y-x‖^2) := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le
      (add_nonneg (hg y).le (sq_nonneg _)))).mpr
    exact fun i => (hy i).trans (mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ i))
      (add_nonneg (hg y).le (sq_nonneg _)))
  have hsq := mul_le_mul_of_nonneg_right
    ((lt_div_iff₀ (by positivity : 0 < 2*C j)).mp hδ).le hr.le
  have hb : ‖y-x‖ ≤ g y * (2*C j) := by linarith
  unfold radial
  rw [← Real.log_mul (hg y).ne' (by positivity)]
  exact Real.log_le_log hr hb

theorem Coordinates.compare (h : Coordinates x P E) (hn : 0 < n)
    (S : Finset (Poly n)) (hne : S.Nonempty) (hS : Ideal.span (S : Set (Poly n)) = P) :
    ∃ (e : Point n ≃L[ℂ] (Point E × Point (n-E))) (C : ℝ),
      ∀ᶠ y in near x, radial x y ≤ max (linearLog e x y) (block S hne y) + C := by
  obtain ⟨i,hi,hs⟩ := h
  obtain ⟨e,he⟩ := complete_coordinates i hi
  let g := fun y => exp (max (linearLog e x y) (block S hne y))
  have hg (y) : 0 < g y := exp_pos _
  let J := controlled x (fun y => g y + ‖y-x‖^2)
    (fun y => add_nonneg (hg y).le (sq_nonneg _))
  have hP : P ≤ J := by
    rw [← hS,Ideal.span_le]
    intro f hf
    refine ⟨1,one_pos,Eventually.of_forall fun y => ?_⟩
    rw [one_mul]
    exact (norm_le_exp_log (eval y f)).trans
      ((exp_le_exp.mpr ((block_le hne hf y).trans (le_max_right _ _))).trans
        (le_add_of_nonneg_right (sq_nonneg _)))
  have hW : generated (offset x ∘ i) ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨1,one_pos,Eventually.of_forall fun y => ?_⟩
    rw [one_mul,Function.comp_apply,offset,map_sub,eval_X,eval_C]
    have hnrm : ‖y (i j)-x (i j)‖ ≤ ‖(e (y-x)).1‖ := by
      simpa only [he,Pi.sub_apply] using (norm_le_pi_norm (e (y-x)).1 j)
    have hex : ‖(e (y-x)).1‖ ≤ exp (linearLog e x y) := by
      rcases (norm_nonneg (e (y-x)).1).eq_or_lt with h0|h0
      · rw [← h0]; exact (exp_pos _).le
      · exact (exp_log h0).symm.le
    exact (hnrm.trans hex).trans ((exp_le_exp.mpr (le_max_left _ _)).trans
      (le_add_of_nonneg_right (sq_nonneg _)))
  have h2 : pointIdeal x ^ 2 ≤ J := by
    intro f hf
    obtain ⟨B,hB,hb⟩ := order_pow x 2 hf
    refine ⟨B,hB,?_⟩
    filter_upwards [hb] with y hy
    exact hy.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hg y).le) hB.le)
  obtain ⟨C,hC⟩ := compare_first_order hn hg (hs.trans (sup_le (sup_le hP hW) h2))
  exact ⟨e,C,by simpa only [g,log_exp] using hC⟩

end Flatness.Local
