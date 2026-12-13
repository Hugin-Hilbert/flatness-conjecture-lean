import Flatness.CircleDecay

/-! The slice extension needed for the maximum rule concerns the total
weighted angular energy. Fourier analysis selects a coefficient in the
correct range even if the energy estimate fails at the center itself. -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {x : Point n} {ψ u v : Weight n}

def SliceEstimate (n : ℕ) : Prop :=
  ∀ (x : Point n) {ψ u v : Weight n}, LogForm ψ → LogForm u → LogForm v →
    ∀ (N : ℕ), 2 ≤ N → ∀ a : ℝ, 0 < a → a < 1 →
    passes x (fun z => a*(ψ z + max (u z) (v z))) →
    ∃ (H : Point n → TorusFamily 1) (G : Weight n),
      ContinuousAt (fun z => (H z).F 0) x ∧ (H x).F 0 ≠ 0 ∧
      IntegrableAtFilter G (𝓝 x) volume ∧
      ∀ᶠ z in near x, circleRadial (H z) N a (ψ z) (u z) (v z) ≤ ENNReal.ofReal (G z)

lemma near_witness {P : Point n → Prop} (h : ∀ᶠ y in near x, P y) : ∃ y, P y := by
  obtain ⟨A,hA,B,hB,he⟩ := mem_inf_iff.mp h
  obtain ⟨y,hy,hb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Measure.measure_pos_of_mem_nhds (volume : Measure (Point n)) hA).ne'
    (ae_restrict_of_ae (show ∀ᵐ z ∂(volume : Measure (Point n)), z ∈ B from hB))
  exact ⟨y,show y ∈ {z | P z} from he.symm ▸ (show y ∈ A ∩ B from ⟨hy,hb⟩)⟩

theorem SliceEstimate.coefficient (disc : SliceEstimate n)
    (hψ : LogForm ψ) (hu : LogForm u) (hv : LogForm v)
    {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (h : passes x (fun z => a*(ψ z + max (u z) (v z)))) :
    ∃ (k : Fin (N+1)) (F : Point n → ℂ) (G : Weight n),
      ContinuousAt F x ∧ F x ≠ 0 ∧ IntegrableAtFilter G (𝓝 x) volume ∧
      ∀ᶠ z in near x, (∫⁻ y : ℝ, ENNReal.ofReal (‖F z‖^2 *
        exp (logEnergy N k.val a (ψ z) (u z) (v z) y))) ≤ ENNReal.ofReal (G z) := by
  obtain ⟨H,G,hc,hn,hG,hnear⟩ := disc x hψ hu hv N hN a ha ha' h
  obtain ⟨w,hw⟩ := nonzero_coeff hn
  let F := fun z => coeffL w ((H z).F 0)
  have hF : ContinuousAt F x := (coeffL w).continuous.continuousAt.comp hc
  have hne : ∀ᶠ z in 𝓝 x, F z ≠ 0 := hF.eventually (isOpen_ne.mem_nhds hw)
  obtain ⟨z,hz,hz'⟩ := near_witness (hnear.and (hne.filter_mono inf_le_left))
  have hm := (circle_mode (H z) w N a (ψ z) (u z) (v z)).trans hz
  obtain ⟨hl,hr⟩ := frequency_interval (pow_pos (norm_pos_iff.mpr hz') 2)
    (hm.trans_lt ENNReal.ofReal_lt_top)
  let k : Fin (N+1) := ⟨(w 0).toNat,by omega⟩
  refine ⟨k,F,G,hF,hw,hG,?_⟩
  filter_upwards [hnear] with y hy
  have hh := (circle_mode (H y) w N a (ψ y) (u y) (v y)).trans hy
  have he : w 0 = (k.val : ℤ) := (Int.toNat_of_nonneg hl).symm
  rw [he] at hh
  simpa only [F,exponent,logEnergy,Int.cast_natCast] using hh

end Flatness.Local
