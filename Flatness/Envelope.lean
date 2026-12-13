import Flatness.LogForms

/-! Section 7 before solving the analytic extension problem. Clear each
Laurent polynomial once. Its shift contributes a real linear form to the
upper bound for the weight of the entire history. -/
open Filter MeasureTheory Real Set MvPolynomial
open scoped Pointwise
noncomputable section
namespace Flatness.Local
variable {n m : ℕ} {K : Set (V n)} {ψ : Weight n} {s : ℝ}

def pairing (a y : V n) := ∑ i, a i * y i
def supportValue (K : Set (V n)) (y : V n) := sSup ((fun a => pairing a y) '' K)
def logModuli (z : Point n) : V n := fun i => log ‖z i‖

lemma pairing_add (a b y : V n) : pairing (a+b) y = pairing a y + pairing b y := by
  simp [pairing,add_mul,Finset.sum_add_distrib]

lemma pairing_smul (t : ℝ) (a y : V n) : pairing (t • a) y = t * pairing a y := by
  simp [pairing,mul_assoc,Finset.mul_sum]

lemma pair_cont (y : V n) : Continuous (fun a => pairing a y) :=
  continuous_finsetSum _ fun _ _ => (continuous_apply _).mul continuous_const

lemma pair_le_support (hk : IsCompact K) {a : V n} (ha : a ∈ K) (y : V n) :
    pairing a y ≤ supportValue K y :=
  le_csSup (hk.image (pair_cont y)).bddAbove ⟨a,ha,rfl⟩

lemma support_at (hk : IsCompact K) (hne : K.Nonempty) (y : V n) :
    ∃ a ∈ K, pairing a y = supportValue K y := by
  obtain ⟨a,ha,hm⟩ := hk.exists_isMaxOn hne (pair_cont y).continuousOn
  refine ⟨a,ha,le_antisymm (pair_le_support hk ha y) (csSup_le (hne.image _) ?_)⟩
  rintro _ ⟨u,hu,rfl⟩
  exact hm hu

def UpperLog (ψ : Weight n) (U : V n → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᵐ z ∂(volume : Measure (Point n)), OnTorus z → ψ z ≤ C + U (logModuli z)

lemma cleared_growth {a k : Z n} (ha : 0 ≤ k+a) {z : Point n} (hz : OnTorus z) :
    ‖eval z (cleared a k)‖ =
      exp (pairing (grid a) (logModuli z) + pairing (grid k) (logModuli z)) := by
  have hn : eval z (cleared a k) ≠ 0 := by
    rw [eval_cleared]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i)
  apply (log_injOn_pos (norm_pos_iff.mpr hn) (exp_pos _))
  rw [log_exp,eval_cleared,norm_prod,log_prod (fun i _ =>
    norm_ne_zero_iff.mpr (pow_ne_zero _ (hz i)))]
  unfold pairing
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : 0 ≤ k i + a i := ha i
  rw [norm_pow,log_pow,← Int.cast_natCast,Int.toNat_of_nonneg hi]
  simp only [Int.cast_add,grid,logModuli]
  ring

lemma Supported.envelope {f : Poly n} (h : Supported K m f) (hk : IsCompact K) (hf : f ≠ 0) :
    ∃ a : V n, UpperLog (L f) (fun y => pairing a y + m * supportValue K y) := by
  obtain ⟨a,ha⟩ := h
  let U := fun y => pairing (grid a) y + m * supportValue K y
  have he : ∃ C : ℝ, 0 < C ∧ ∀ z, OnTorus z → ‖eval z f‖ ≤ C * exp (U (logModuli z)) := by
    clear hf
    induction ha using Submodule.span_induction with
    | mem f h =>
      obtain ⟨k,hk',hn,rfl⟩ := h
      obtain ⟨u,hu,he⟩ := mem_smul_set.mp hk'
      refine ⟨1,one_pos,fun z hz => ?_⟩
      rw [one_mul,cleared_growth hn hz,exp_le_exp,← he,pairing_smul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pair_le_support hk hu _) (Nat.cast_nonneg _))
    | zero => exact ⟨1,one_pos,fun z _ => by simp [exp_pos _ |>.le]⟩
    | add f g _ _ ih jh =>
      obtain ⟨C,hC,hf'⟩ := ih
      obtain ⟨D,hD,hg⟩ := jh
      refine ⟨C+D,add_pos hC hD,fun z hz => ?_⟩
      rw [map_add,add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hf' z hz) (hg z hz))
    | smul c f _ ih =>
      obtain ⟨C,hC,hf'⟩ := ih
      refine ⟨(‖c‖+1)*C,by positivity,fun z hz => ?_⟩
      rw [smul_eq_C_mul,map_mul,eval_C,norm_mul,mul_assoc]
      exact mul_le_mul (by linarith) (hf' z hz) (norm_nonneg _) (by positivity)
  obtain ⟨C,hC,hbound⟩ := he
  refine ⟨grid a,log C,?_⟩
  filter_upwards [nullLoci n f hf] with z hne
  intro hz
  have hlog := log_le_log (norm_pos_iff.mpr hne) (hbound z hz)
  rw [log_mul hC.ne' (exp_pos _).ne',log_exp] at hlog
  exact hlog

theorem History.envelope (h : History K ψ s) (hk : IsCompact K) :
    ∃ a : V n, UpperLog ψ (fun y => pairing a y + s * supportValue K y) := by
  induction h with
  | start => exact ⟨0,0,Eventually.of_forall fun _ _ => by simp [pairing]⟩
  | @extend ψ s prior m f c hm hf hs hc ih =>
    obtain ⟨a,C,hC⟩ := ih
    obtain ⟨b,D,hD⟩ := hs.envelope hk hf
    refine ⟨a+c • b,C+c*D,?_⟩
    filter_upwards [hC,hD] with z hz hw
    intro ht
    rw [addLog,pairing_add,pairing_smul]
    linarith only [hz ht,mul_le_mul_of_nonneg_left (hw ht) hc.le]

end Flatness.Local
