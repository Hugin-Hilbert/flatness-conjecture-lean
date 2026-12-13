import Flatness.Endpoint
import Mathlib.Analysis.LocallyConvex.Separation

/-! An integrable exponential weight forces its frequency into the convex set.
We only need membership, so strict separation and one translated cube suffice. -/
open MeasureTheory Set Real
open scoped Pointwise
noncomputable section
namespace Flatness
variable {n : ℕ} {A K : Set (V n)}

/-- The difference between the exponent at v and the support function of A. -/
def gap (v : V n) (A : Set (V n)) (y : V n) :=
  sInf ((fun x : V n => ∑ i, (v i - x i)*y i) '' A)

def modeIntegral (v : V n) (A : Set (V n)) : ENNReal :=
  ∫⁻ y, ENNReal.ofReal (exp (2 * gap v A y)) ∂volume

theorem mode_mem (hc : IsCompact A) (hv : Convex ℝ A) (ha : A.Nonempty)
    {v : V n} (h : modeIntegral v A < ⊤) : v ∈ A := by
  by_contra hv'
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point hv hc.isClosed hv'
  let p (i : Fin n) := f (Pi.single i 1)
  have hpair (x : V n) : ∑ i, (v i-x i)*p i = f v - f x := by
    have he : v-x = ∑ i, (v i-x i) • (Pi.single i 1 : V n) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← map_sub,he, map_sum]
    simp only [map_smul,smul_eq_mul,p]
  let B := Icc (0:V n) 1
  let g (z : V n × V n) := ∑ i, (v i-z.1 i)*z.2 i
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    (continuous_const.sub ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)
  obtain ⟨C,hC⟩ := (hc.prod (show IsCompact B from isCompact_Icc)).exists_bound_of_continuousOn
    hg.continuousOn
  let M := (modeIntegral v A).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let t := (M+|C|+1)/(f v-u)
  have hgap := sub_pos.mpr hu
  have ht : 0 < t := by unfold t; positivity
  have hte : t*(f v-u) = M+|C|+1 := div_mul_cancel₀ _ hgap.ne'
  let W := (fun y => y + -(t • p)) ⁻¹' B
  have hW : MeasurableSet W := measurableSet_Icc.preimage (measurable_id.add_const _)
  have hvol : volume W = 1 := by
    rw [show W = _ from rfl,measure_preimage_add_right]
    simp [B,Real.volume_Icc_pi]
  have hbox (y : V n) (hy : y ∈ W) : M+1 ≤ gap v A y := by
    apply le_csInf (ha.image _)
    rintro _ ⟨x,hx,rfl⟩
    have hcg : ‖g (x,y + -(t • p))‖ ≤ C := hC _ ⟨hx,hy⟩
    have he : g (x,y + -(t • p)) =
        (∑ i, (v i-x i)*y i) - t*(f v - f x) := by
      rw [← hpair, Finset.mul_sum, ← Finset.sum_sub_distrib]
      unfold g
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [Real.norm_eq_abs,he,abs_le] at hcg
    linarith only [hcg.1, le_abs_self C, hte, mul_lt_mul_of_pos_left (hf x hx) ht]
  have hle : ENNReal.ofReal (M+1) ≤ modeIntegral v A := by
    let c := ENNReal.ofReal (M+1)
    calc
      _ = ∫⁻ y, W.indicator (fun _ => c) y ∂volume := by
        rw [lintegral_indicator hW,setLIntegral_const,hvol,mul_one]
      _ ≤ _ := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ W
        · rw [indicator_of_mem hy]
          exact ENNReal.ofReal_le_ofReal
            ((show M+1 ≤ 2*gap v A y + 1 by linarith [hbox y hy]).trans (add_one_le_exp _))
        · rw [indicator_of_notMem hy]
          exact bot_le
  have hcontra := ENNReal.toReal_mono h.ne hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hcontra
  exact (not_le.mpr (lt_add_one M)) hcontra

def enlarged (K : Set (V n)) (b : V n) (s t ε : ℝ) :=
  ({b} : Set (V n)) + (t*s) • K + (2*ε) • Icc (0:V n) 1

/-- Data after extracting one nonzero Fourier coefficient and applying Parseval.
The error simplex may be enlarged to the cube. -/
def FiniteMode (K : Set (V n)) (s : ℝ) : Prop :=
  ∀ b : V n, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ (z : Z n) (t : ℝ),
    t ∈ Icc 0 1 ∧ modeIntegral (grid z) (enlarged K b s t ε) < ⊤

theorem frequencies_of_mode (hk : IsCompact K) (hv : Convex ℝ K) (h0 : 0 ∈ K)
    {s : ℝ} (hm : FiniteMode K s) : Frequencies K s := by
  intro b ε hε hε'
  obtain ⟨z,t,ht,h⟩ := hm b ε hε hε'
  have hc : IsCompact (enlarged K b s t ε) :=
    (isCompact_singleton.add (hk.smul _)).add (isCompact_Icc.smul _)
  have hv' : Convex ℝ (enlarged K b s t ε) :=
    ((convex_singleton (𝕜 := ℝ) b).add (hv.smul _)).add ((convex_Icc _ _).smul _)
  have ha : (enlarged K b s t ε).Nonempty := by
    refine ⟨b,mem_add.mpr ⟨b,?_,0,?_,add_zero b⟩⟩
    · exact mem_add.mpr ⟨b,rfl,0,mem_smul_set.mpr ⟨0,h0,smul_zero _⟩,add_zero b⟩
    · exact mem_smul_set.mpr ⟨0,⟨le_rfl,zero_le_one⟩,smul_zero _⟩
  obtain ⟨a,ha',c,hc',he⟩ := mem_add.mp (mode_mem hc hv' ha h)
  obtain ⟨b',hb,u,hu,rfl⟩ := mem_add.mp ha'
  obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hc'
  subst b'
  exact ⟨z,x,y,t,hx,ht,fun i => by rw [abs_of_nonneg (hy.1 i)]; exact hy.2 i,he.symm⟩

end Flatness
