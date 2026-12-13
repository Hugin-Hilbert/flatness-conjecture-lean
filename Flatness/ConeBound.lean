import Flatness.ConeGenerators

/-! The polynomial inclusion selected by elimination bounds the ambient
radius by the transverse terms and a finite list of generators of P. -/
noncomputable section
open MvPolynomial Filter
open scoped Topology
namespace Flatness.Local.Cone
variable {n d N : ℕ} {P : Ideal (Poly n)} {x : Point n}

/-- The polynomial germs dominated by a specified nonnegative function. -/
private def boundedBy (x : Point n) (g : Weight n) (hg : ∀ y, 0 ≤ g y) : Ideal (Poly n) where
  carrier := {f | ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖eval y f‖ ≤ C * g y}
  zero_mem' := ⟨1, one_pos, Eventually.of_forall fun y => by simp [hg]⟩
  add_mem' := by
    rintro p q ⟨a,ha,hp⟩ ⟨b,hb,hq⟩
    refine ⟨a+b,add_pos ha hb,?_⟩
    filter_upwards [hp,hq] with y hy hy'
    rw [map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add hy hy')
  smul_mem' := by
    rintro q p ⟨a,ha,hp⟩
    obtain ⟨b,hb,hq⟩ := order_zero x q
    refine ⟨b*a,mul_pos hb ha,?_⟩
    filter_upwards [hp,hq] with y hy hy'
    rw [pow_zero,mul_one] at hy'
    rw [smul_eq_mul,map_mul,norm_mul,mul_assoc]
    exact mul_le_mul hy' hy (norm_nonneg _) hb.le

def size {ι : Type} [Fintype ι] (w : ι → Poly n) (y : Point n) : ℝ :=
  ‖fun i => eval y (w i)‖

lemma size_nonneg {ι : Type} [Fintype ι] (w : ι → Poly n) (y : Point n) :
    0 ≤ size w y := norm_nonneg _

lemma le_size {ι : Type} [Fintype ι] (w : ι → Poly n) (i : ι) (y : Point n) :
    ‖eval y (w i)‖ ≤ size w y := norm_le_pi_norm (fun j => eval y (w j)) i

private lemma generators_bound {ι : Type} [Fintype ι] (w : ι → Poly n) :
    generated w ≤ boundedBy x (size w) (size_nonneg w) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨1,one_pos,Eventually.of_forall fun y => by rw [one_mul]; exact le_size w i y⟩

private lemma absorb_remainder (hn : 0 < n) (g : Weight n) (hg : ∀ y, 0 ≤ g y)
    (h : pointIdeal x ^ N ≤ boundedBy x (fun y => g y + ‖y-x‖^(N+1))
       (fun y => add_nonneg (hg y) (by positivity))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖y-x‖^N ≤ C * g y := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have he (i : Fin n) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ‖(y-x) i‖^N ≤ C*(g y + ‖y-x‖^(N+1)) := by
    obtain ⟨C,hC,hb⟩ := h (Ideal.pow_mem_pow (offset_mem x i) N)
    exact ⟨C,hC,by simpa only [offset,map_pow,map_sub,eval_X,eval_C,norm_pow,Pi.sub_apply] using hb⟩
  choose C hC hbound using he
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image C Finset.univ_nonempty
  have hp := hC j
  have hsmall := Metric.ball_mem_nhds x (show (0:ℝ) < 1/(2*C j) by positivity)
  refine ⟨2*C j,by positivity,?_⟩
  filter_upwards [Filter.eventually_all.mpr hbound,hsmall] with y hy hδ
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => ‖(y-x) i‖) Finset.univ_nonempty
  have hnorm : ‖y-x‖ ≤ ‖(y-x) i‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => hi k (Finset.mem_univ k)
  have hb : ‖y-x‖^N ≤ C j * (g y + ‖y-x‖^(N+1)) :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm N).trans
      ((hy i).trans (mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ i))
        (add_nonneg (hg y) (by positivity))))
  rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀ (by positivity : 0 < 2*C j)] at hδ
  have hrem := mul_le_mul_of_nonneg_left hδ.le (pow_nonneg (norm_nonneg (y-x)) N)
  rw [pow_succ] at hb
  linarith

/-- Equation (7) in the supremum norm. The argument works without
linear independence or any bound on N. -/
theorem estimate (hn : 0 < n) {w : Fin d → Poly n}
    (h : pointIdeal x ^ N ≤ P ⊔ generated w * pointIdeal x ^ (N-1) ⊔ pointIdeal x ^ (N+1))
    {ι : Type} [Fintype ι] (H : ι → Poly n) (hH : generated H = P) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ‖y-x‖^N ≤ C * (size H y + size w y * ‖y-x‖^(N-1)) := by
  let g (y) := size H y + size w y * ‖y-x‖^(N-1)
  have hg (y) : 0 ≤ g y :=
    add_nonneg (size_nonneg _ _) (mul_nonneg (size_nonneg _ _) (by positivity))
  apply absorb_remainder hn g hg
  refine h.trans (sup_le (sup_le ?_ ?_) ?_)
  · rw [← hH]
    intro f hf
    obtain ⟨C,hC,hf⟩ := generators_bound (x := x) H hf
    refine ⟨C,hC,?_⟩
    filter_upwards [hf] with y hy
    refine hy.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    unfold g
    exact (le_add_of_nonneg_right (mul_nonneg (size_nonneg _ _) (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [Ideal.mul_le]
    intro f hf p hp
    obtain ⟨C,hC,hf⟩ := generators_bound (x := x) w hf
    obtain ⟨D,hD,hp⟩ := order_pow x (N-1) hp
    refine ⟨C*D,mul_pos hC hD,?_⟩
    filter_upwards [hf,hp] with y hy hy'
    rw [map_mul,norm_mul]
    refine (mul_le_mul hy hy' (norm_nonneg _) (mul_nonneg hC.le (size_nonneg _ _))).trans ?_
    rw [mul_mul_mul_comm C]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (size_nonneg H y)).trans
      (le_add_of_nonneg_right (by positivity))) (mul_pos hC hD).le
  · intro f hf
    obtain ⟨C,hC,hf⟩ := order_pow x (N+1) hf
    refine ⟨C,hC,?_⟩
    filter_upwards [hf] with y hy
    exact hy.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hg y)) hC.le)

theorem lower_on_cone (hn : 0 < n) {w : Fin d → Poly n} (hN : 0 < N)
    (h : pointIdeal x ^ N ≤ P ⊔ generated w * pointIdeal x ^ (N-1) ⊔ pointIdeal x ^ (N+1))
    {ι : Type} [Fintype ι] (H : ι → Poly n) (hH : generated H = P) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, size w y ≤ 2*c*‖y-x‖ →
      c*‖y-x‖^N ≤ size H y := by
  obtain ⟨C,hC,hb⟩ := estimate hn h H hH
  let c := 1/(4*C)
  have hc : 0 < c := by unfold c; positivity
  have hCeq : C*c = 1/4 := by unfold c; field_simp
  refine ⟨c,hc,?_⟩
  filter_upwards [hb] with y hy
  intro hw
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg (y-x)) (N-1))) hC.le
  rw [mul_assoc (2*c),← pow_succ',Nat.sub_add_cancel hN] at hmul
  have he : C * (c * ‖y-x‖^N) = 1/4 * ‖y-x‖^N := by rw [← mul_assoc,hCeq]
  apply le_of_mul_le_mul_left _ hC
  linarith [pow_nonneg (norm_nonneg (y-x)) N]

end Flatness.Local.Cone
