import Flatness.LinearBound
import Flatness.Regular

/-! From the cone inequality (7) to the radial bound. At the two extreme
dimensions the proof is unconditional apart from splitting a finite maximum. -/
noncomputable section
open Filter Real MeasureTheory MvPolynomial
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {x : Point n} {K : Set (V n)}

/-- Logarithmic form of the comparison just after (7). A completion of
the d independent forms provides coordinates for the radial integral. -/
def ConeComparison (A : Stage n) (E : ℕ) : Prop :=
  ∃ (e : Point n ≃L[ℂ] (Point E × Point (n-E)))
    (H : Finset (Poly n)) (hH : H.Nonempty) (b C : ℝ), 0 < b ∧
    (∀ f ∈ H, f ≠ 0 ∧ f ∈ A.ideal) ∧
    ∀ᶠ y in near A.x, radial A.x y ≤
      max (linearLog e A.x y) (b * block H hH y) + C

lemma bounded_linear (e : Point n ≃L[ℂ] (Point d × Point k)) (x : Point n) :
    ∀ᶠ y in near x, linearLog e x y ≤ 0 := by
  have h : Continuous (fun y => ‖(e (y-x)).1‖) :=
    ((e.continuous.comp (continuous_id.sub continuous_const)).fst.norm)
  have he : ∀ᶠ y in 𝓝 x, ‖(e (y-x)).1‖ < 1 :=
    h.continuousAt.eventually (gt_mem_nhds (by simp))
  exact (he.filter_mono inf_le_left).mono fun _ hy => log_nonpos (norm_nonneg _) hy.le

lemma Stage.cap_of_cone (A : Stage n) (split : TwoWeightSplit n) (hψ : LogForm A.ψ)
    {E : ℕ} (hd : 0 < E) (hcone : ConeComparison A E) {t : ℝ} (ht : 0 < t)
    (h : radialTest A.x A.ψ t) : t ≤ E := by
  obtain ⟨e,H,hH,b,C,hb,hmem,hnear⟩ := hcone
  let u := linearLog e A.x
  let v := block H hH
  have htest : ClosedTest A.x (fun y => A.ψ y + t*max (u y) (b*v y)) := by
    refine ClosedTest.compare h (C := t*C) ?_
    filter_upwards [hnear] with y hy
    unfold u v
    linarith [mul_le_mul_of_nonneg_left hy ht.le]
  have hu : LogForm u := .linear _ _
  have hv : LogForm v := .tuple _ _
  obtain ⟨a,ha,ha',hh⟩ := split.scaled hψ hu (hv.scale hb.le) ht.le htest
  rcases ha'.eq_or_lt with he|he
  · subst a
    apply linear_log_cap hd e
    obtain ⟨M,hM⟩ := A.bounded
    refine hh.compare (C := M) ?_
    filter_upwards [hM] with y hy
    unfold u
    linarith
  · have hp : ClosedTest A.x (fun y => A.ψ y + ((t-a)*b)*v y) := by
      apply hh.compare (C := 0)
      filter_upwards [bounded_linear e A.x] with y hy
      unfold u
      linarith [mul_nonpos_of_nonneg_of_nonpos ha hy]
    obtain ⟨f,hf,hf'⟩ := split.choose hψ H hH (fun f hf => (hmem f hf).1)
      (mul_pos (sub_pos.mpr he) hb) hp
    exact False.elim ((hmem f hf).2 hf')

theorem Stage.zero_cap (A : Stage n) (split : TwoWeightSplit n) (hψ : LogForm A.ψ)
    (hn : 0 < n) (hd : A.d = 0) {t : ℝ} (ht : 0 < t)
    (h : radialTest A.x A.ψ t) : False := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let S := Finset.univ.image (offset A.x)
  have hs : S.Nonempty := Finset.univ_nonempty.image _
  have hne (f) (hf : f ∈ S) : f ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    intro hz
    have he := congrArg (eval (fun _ => A.x i + 1)) hz
    simp [offset] at he
  have hp : ClosedTest A.x (fun y => A.ψ y + t * block S hs y) := by
    apply ClosedTest.compare h (C := 0)
    apply Eventually.of_forall
    intro y
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => ‖(y-A.x) i‖)
      Finset.univ_nonempty
    have he : ‖y-A.x‖ = ‖(y-A.x) i‖ :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
        hi j (Finset.mem_univ _)) (norm_le_pi_norm _ _)
    have hle : radial A.x y ≤ block S hs y := by
      apply le_trans _ (block_le hs (Finset.mem_image_of_mem (offset A.x) (Finset.mem_univ i)) y)
      rw [radial,he,L,offset,map_sub,eval_X,eval_C,Pi.sub_apply]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle ht.le)).trans_eq (add_zero _).symm
  obtain ⟨f,hf,hf'⟩ := split.choose hψ S hs hne ht hp
  have hm : f ∈ A.ideal := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    rw [A.terminal_ideal hd,RingHom.mem_ker]
    simp [offset]
  exact hm hf'

theorem Stage.ambient_cap (A : Stage n) (hn : 0 < n) {t : ℝ}
    (h : radialTest A.x A.ψ t) : t ≤ n := by
  by_contra! hbad
  obtain ⟨B,hB⟩ := A.bounded
  have ht : ClosedTest A.x (fun y => t*radial A.x y) := by
    refine ClosedTest.compare h (C := B) ?_
    filter_upwards [hB] with y hy
    linarith
  have hm : Measurable (fun y => t * radial A.x y) :=
    ((LogForm.radius A.x).scale ((Nat.cast_nonneg _).trans hbad.le)).measurable
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨a,ha,ha'⟩ := exists_between ((div_lt_one (hn'.trans hbad)).mpr hbad)
  have h0 := (div_pos hn' (hn'.trans hbad)).trans ha
  have hi := shift_integrable ((closedTest_iff hm).mp ht a h0 ha')
  simp only [radial,add_sub_cancel_left,← mul_assoc] at hi
  linarith [radial_integral_limit hn hi,(div_lt_iff₀ (hn'.trans hbad)).mp ha]

/-- The descent only uses τ ≤ E at the recorded point. This follows
from the first-order relations, without the higher-order cone comparison. -/
theorem Position.cap (p : Position K) (split : TwoWeightSplit n) (hn : 0 < n)
    (t : ℝ) (ht : 0 < t) (h : radialTest p.stage.x p.stage.ψ t) : t ≤ p.E := by
  have hd : 0 < p.stage.d := Nat.pos_of_ne_zero fun hz =>
    p.stage.zero_cap split p.history.form hn hz ht h
  by_cases hp : p.stage.ideal = ⊥
  · have he := p.stage.bottom_iff.mp hp
    exact (p.stage.ambient_cap hn h).trans
      (by exact_mod_cast (he.symm.le.trans p.dim_le))
  obtain ⟨S,hS,hgood,hspan⟩ := finite_generators hp
  obtain ⟨e,C,he⟩ := p.coords.compare hn S hS hspan
  refine p.stage.cap_of_cone split p.history.form (hd.trans_le p.dim_le)
    ⟨e,S,hS,1,C,one_pos,?_,by simpa only [one_mul] using he⟩ ht h
  exact fun f hf => ⟨hgood f hf,by rw [← hspan]; exact Ideal.subset_span hf⟩

/-- When the recorded count is already d, the first-order generators
suffice modulo every finite Taylor power. -/
theorem Coordinates.at_dimension {P : Ideal (Poly n)} {d l : ℕ}
    (h : Coordinates x P d) : EuclideanDivision P x d d l := by
  obtain ⟨u,_,hu⟩ := h
  let w := offset x ∘ u
  let J := jetIdeal P x l ⊔ generated w
  have hs : P ⊔ generated w ≤ J := sup_le_sup_right le_sup_left _
  have hm : pointIdeal x ≤ J := eliminate_higher
    (hu.trans (sup_le_sup_right hs _)) (k := l) (le_sup_of_le_left le_sup_right)
  refine ⟨w,fun _ => 0,?_,?_,?_,?_⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact offset_mem _ _
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.zero_mem _
  · exact hu.trans (sup_le_sup_right le_sup_left _)
  · exact (Ideal.pow_le_self (by omega)).trans hm

end Flatness.Local
