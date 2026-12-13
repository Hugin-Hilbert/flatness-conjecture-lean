import Flatness.Volume

/-! Section 7 after locating a Fourier frequency. The compactness step needs
neither a bound on the frequency nor a subsequence chosen uniformly in b. -/
open Set
open scoped Pointwise
noncomputable section
namespace Flatness
variable {n : ℕ} {K : Set (V n)}

theorem grid_closed (n : ℕ) : IsClosed (range (grid (n := n))) := by
  have h : range (grid (n := n)) =
      ⋂ i : Fin n, (fun x : V n => x i) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact mem_iInter.mpr fun i => ⟨z i, rfl⟩
    · intro hx
      have h' : ∀ i, ∃ z : ℤ, (z : ℝ) = x i := fun i => mem_iInter.mp hx i
      choose z hz using h'
      exact ⟨z,funext hz⟩
  rw [h]
  exact isClosed_iInter fun i => Real.isClosed_range_intCast.preimage (continuous_apply i)

/-- The conclusion needed from the exterior integral in Section 7.
The positive simplex error was relaxed to a unit box. -/
def Frequencies (K : Set (V n)) (s : ℝ) : Prop :=
  ∀ b : V n, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (z : Z n) (x y : V n) (t : ℝ), x ∈ K ∧ t ∈ Icc 0 1 ∧
      (∀ i, |y i| ≤ 1) ∧ grid z = b + (t*s) • x + (2*ε) • y

theorem covers_of_frequencies (hk : IsCompact K) (hv : Convex ℝ K)
    (h0 : 0 ∈ K) {s : ℝ} (hs : 0 ≤ s) (hf : Frequencies K s) : Covers K s := by
  refine ⟨hs, fun b => ?_⟩
  let A := range (grid (n := n)) + (-s) • K
  have hA : IsClosed A := (grid_closed n).add_right_of_isCompact (hk.smul (-s))
  have hb : b ∈ A := by
    rw [← hA.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    let ε := min 1 (δ/4)
    have he : 0 < ε := lt_min one_pos (by positivity)
    obtain ⟨z,x,y,t,hx,ht,hy,hz⟩ := hf b ε he (min_le_left _ _)
    refine ⟨grid z + (-s) • (t • x), mem_add.mpr
      ⟨_,⟨z,rfl⟩,_,mem_smul_set.mpr ⟨_, hv.smul_mem_of_zero_mem h0 hx ht,rfl⟩,rfl⟩,?_⟩
    rw [dist_pi_lt_iff hδ]
    intro i
    rw [hz, Real.dist_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show b i - (b i + t*s*x i + 2*ε*y i + -s*(t*x i)) = -(2*ε*y i) by ring,
      abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2*ε)]
    have hh : ε ≤ δ/4 := min_le_right _ _
    exact (mul_le_of_le_one_right (by positivity) (hy i)).trans_lt (by linarith)
  obtain ⟨_,⟨z,rfl⟩,w,hw,hw'⟩ := mem_add.mp hb
  obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp hw
  exact ⟨x,hx,z,by rw [← hw', neg_smul, add_assoc, neg_add_cancel, add_zero]⟩

/-- Terminal states are the only states that require a frequency witness. -/
def Endpoint {X : Type*} (D : Descent (n := n) (profile K) X) : Prop :=
  ∀ z, (D.read z).d = 0 → 0 ≤ D.cost z ∧ Frequencies K (D.cost z)

theorem rank_bounds (hk : IsCompact K) (hv : Convex ℝ K) (hi : 0 ∈ interior K)
    {X : Type*} (D : Descent (n := n) (profile K) X) (hf : Endpoint D) :
    largest K ≤ radius K ∧ radius K ≤ constant * rankSum n (coeff (profile K)) := by
  refine ⟨largest_le_radius hk ⟨0,hi⟩, D.radius_le fun z hz => ?_⟩
  obtain ⟨hs,hfreq⟩ := hf z hz
  exact radius_le_of_cover (covers_of_frequencies hk hv (interior_subset hi) hs hfreq)

end Flatness
