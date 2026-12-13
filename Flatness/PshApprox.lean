import Flatness.PshJensen
import Flatness.LogForms

/-! Continuous decreasing approximations to singular logarithmic weights.
Almost everywhere they eventually coincide with the real-valued weight. -/
noncomputable section
open MeasureTheory Filter MvPolynomial Real
namespace Flatness.Local
variable {n : ℕ} {u v : Weight n}

def OnLines (u : Weight n) : Prop :=
  Continuous u ∧ ∀ a b : Point n, u a ≤ circleAverage (fun z => u (a + z • b)) 0 1

lemma OnLines.int (h : OnLines u) (a b : Point n) :
    CircleIntegrable (fun z => u (a + z • b)) 0 1 :=
  (h.1.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn.circleIntegrable'

lemma OnLines.const (c : ℝ) : OnLines (n := n) (fun _ => c) :=
  ⟨continuous_const, fun _ _ => (circleAverage_const _ _ _).symm.le⟩

lemma OnLines.add (h : OnLines u) (g : OnLines v) : OnLines (fun z => u z + v z) := by
  refine ⟨h.1.add g.1, fun a b => ?_⟩
  rw [circleAverage_fun_add (h.int a b) (g.int a b)]
  exact add_le_add (h.2 a b) (g.2 a b)

lemma OnLines.scale {c : ℝ} (hc : 0 ≤ c) (h : OnLines u) :
    OnLines (fun z => c * u z) := by
  refine ⟨continuous_const.mul h.1, fun a b => ?_⟩
  change c • u a ≤ circleAverage (fun z => c • u (a + z • b)) 0 1
  rw [circleAverage_fun_smul]
  exact mul_le_mul_of_nonneg_left (h.2 a b) hc

lemma OnLines.max (h : OnLines u) (g : OnLines v) : OnLines (fun z => Max.max (u z) (v z)) := by
  refine ⟨h.1.max g.1, fun a b => ?_⟩
  have hi : CircleIntegrable (fun z : ℂ => Max.max (u (a + z • b)) (v (a + z • b))) 0 1 :=
    ((h.1.max g.1).comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn.circleIntegrable'
  exact max_le ((h.2 a b).trans (circleAverage_mono (h.int a b) hi (fun _ _ => le_max_left _ _)))
    ((g.2 a b).trans (circleAverage_mono (g.int a b) hi (fun _ _ => le_max_right _ _)))

def PshRep (u : Weight n) : Prop :=
  ∃ p : ℕ → Weight n, (∀ m, OnLines (p m)) ∧ Antitone p ∧
    ∀ᵐ y ∂(volume : Measure (Point n)), ∀ᶠ m : ℕ in atTop, p m y = u y

lemma PshRep.congr (h : PshRep u) (he : u =ᵐ[volume] v) : PshRep v := by
  obtain ⟨p,hp,ht,ha⟩ := h
  refine ⟨p,hp,ht,?_⟩
  filter_upwards [ha,he] with y hy hy'
  rwa [← hy']

lemma PshRep.const (c : ℝ) : PshRep (n := n) (fun _ => c) :=
  ⟨fun _ _ => c, fun _ => OnLines.const _, antitone_const,
   Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl⟩

lemma PshRep.add (h : PshRep u) (g : PshRep v) : PshRep (fun y => u y + v y) := by
  obtain ⟨p,hp,ht,ha⟩ := h
  obtain ⟨q,hq,hs,hb⟩ := g
  refine ⟨fun m y => p m y + q m y, fun m => (hp m).add (hq m),
    fun _ _ hij y => add_le_add (ht hij y) (hs hij y), ?_⟩
  filter_upwards [ha,hb] with y hpy hqy
  filter_upwards [hpy,hqy] with m hpm hqm
  rw [hpm,hqm]

lemma PshRep.max (h : PshRep u) (g : PshRep v) : PshRep (fun y => Max.max (u y) (v y)) := by
  obtain ⟨p,hp,ht,ha⟩ := h
  obtain ⟨q,hq,hs,hb⟩ := g
  refine ⟨fun m y => Max.max (p m y) (q m y), fun m => (hp m).max (hq m),
    fun _ _ hij y => max_le_max (ht hij y) (hs hij y), ?_⟩
  filter_upwards [ha,hb] with y hpy hqy
  filter_upwards [hpy,hqy] with m hpm hqm
  rw [hpm,hqm]

lemma PshRep.scale (h : PshRep u) {c : ℝ} (hc : 0 ≤ c) :
    PshRep (fun y => c * u y) := by
  obtain ⟨p,hp,ht,ha⟩ := h
  refine ⟨fun m y => c * p m y, fun m => (hp m).scale hc,
    fun _ _ hij y => mul_le_mul_of_nonneg_left (ht hij y) hc, ?_⟩
  filter_upwards [ha] with y hy
  filter_upwards [hy] with m hm
  rw [hm]

lemma PshRep.tail (h : PshRep u) :
    PshRep (fun y : Point (n+1) => u (fun i => y i.succ)) := by
  let t : Point (n+1) → Point n := fun y i => y i.succ
  obtain ⟨p,hp,ht,ha⟩ := h
  refine ⟨fun m => p m ∘ t, fun m => ⟨(hp m).1.comp (continuous_pi fun i => continuous_apply _),
    fun a b => (hp m).2 (t a) (t b)⟩, fun _ _ hij y => ht hij (t y),?_⟩
  let E : Point (n+1) ≃ᵐ ℂ × Point n :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0
  have he : MeasurePreserving E volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0
  have hq : Measure.QuasiMeasurePreserving t volume volume := by
    have ht' : t = Prod.snd ∘ E := by
      funext y i
      change y i.succ = y ((0 : Fin (n+1)).succAbove i)
      simp
    rw [ht']
    exact Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving
  exact hq.ae ha

lemma eval_on_line (p : Poly n) (a b : Point n) :
    Differentiable ℂ (fun t : ℂ => eval (a + t • b) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ _ hp =>
    simp only [map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hp.mul ((differentiable_const _).add (differentiable_id.mul (differentiable_const _)))

lemma PshRep.log_polynomial (p : Poly n) : PshRep (L p) := by
  by_cases hp : p = 0
  · subst p
    rw [show L (0 : Poly n) = (fun _ => 0) from funext fun y => by simp [L]]
    exact PshRep.const 0
  refine ⟨fun m y => pshClip m (eval y p),
    fun m => ⟨(pshClip_cont _).comp (continuous_eval p),?_⟩,
    fun _ _ hij y => pshClip_anti _ hij,?_⟩
  · intro a b
    simpa only [zero_smul,add_zero] using pshClip_submean m _ (eval_on_line p a b)
  · filter_upwards [nullLoci n p hp] with y hy
    exact pshClip_eventual hy

end Flatness.Local
