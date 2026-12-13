import Flatness.ConeWeightDefs

/-! Expose the zero-threshold ideal by a weight on the boundary of the
exponent domain. Damping the entire generating block by any positive
exponent gives a strictly admissible weight. -/
noncomputable section
open MvPolynomial Real Filter MeasureTheory
open scoped Topology
namespace Flatness.Local.Cone
variable {n : ℕ} {x : Point n} {ψ v θ : Weight n}

lemma density_cancel {f : Poly n} (hf : f ≠ 0) (θ : Weight n) :
    (fun z => ‖eval z f‖^2 * density θ z) =ᵐ[volume] density (pair θ (L f) 1 (-1)) := by
  filter_upwards [nullLoci n f hf] with z hz
  have hp : 0 < ‖eval z f‖ := norm_pos_iff.mpr hz
  have he : ‖eval z f‖^2 = exp (2*L f z) := by
    simpa only [L,Nat.cast_ofNat,exp_log hp] using
      (Real.exp_nat_mul (log ‖eval z f‖) 2).symm
  rw [he,density,density,← exp_add]
  unfold pair
  congr 1
  ring

lemma cancel_to_ideal (A : Stage n) (tab : BallTables n) {l a : ℝ} (ha : 0 < a)
    (hθ : LogForm (segmentWeight A.ψ v l a))
    (hboundary : ∀ b, ¬ StrictTest A.x (segmentWeight A.ψ v l b))
    (f : Poly n) (hf : IntegrableAtFilter
      (fun z => ‖eval z f‖^2 * density (segmentWeight A.ψ v l a) z) (𝓝 A.x) volume) :
    f ∈ A.ideal := by
  intro hp
  have hpos : Positive A.x A.ψ f := hp
  have hpass : passes A.x (pair (segmentWeight A.ψ v l a) (L f) 1 (-1)) :=
    hf.congr (density_cancel hpos.1 _)
  have h := (tab.strict hθ (.log f) _ _).mpr hpass
  have h' : StrictTest A.x (fun y => segmentWeight A.ψ v l a y - 1 * L f y) := by
    convert h using 1
    funext z
    unfold pair
    ring
  obtain ⟨u,_,_,hu⟩ := cancel_factor one_pos ha hpos h'
  exact hboundary u hu

lemma strict_block {l a : ℝ} (ha : 0 < a) (ha' : a < 1) (hl : l*a < 1)
    (hψ : ClosedTest x ψ) (hb : ∃ B, ∀ᶠ y in near x, v y ≤ B) :
    StrictTest x (fun y => segmentWeight ψ v l a y - v y) := by
  obtain ⟨B,hB⟩ := hb
  have hd := sub_pos.mpr ha'
  refine ⟨1/(1-a),(one_lt_div hd).mpr (by linarith),?_⟩
  apply hψ.compare (C := (1-l*a)*B/(1-a))
  filter_upwards [hB] with y hy
  unfold segmentWeight
  field_simp
  linarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hl.le)]

lemma small_block_powers (tab : BallTables n) (hθ : LogForm θ) (hv : LogForm v)
    (hc : ClosedTest x θ) (hs : StrictTest x (fun z => θ z - v z))
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    passes x (fun z => θ z - p*v z) := by
  have hmix := hs.mix hc hp (sub_nonneg.mpr hp') (by ring)
  have hstrict : StrictTest x (pair θ v 1 (-p)) := by
    convert hmix using 1
    ext z
    unfold pair
    ring
  convert (tab.strict hθ hv _ _).mp hstrict using 1
  funext z
  unfold pair
  ring

theorem boundary_weight (A : Stage n) (split : TwoWeightSplit n) (tab : BallTables n)
    (hψ : LogForm A.ψ) (H : Finset (Poly n)) (hne : H.Nonempty)
    (hgood : ∀ f ∈ H, f ≠ 0) (hspan : Ideal.span (H : Set (Poly n)) = A.ideal) :
    ∃ θ : Weight n, LogForm θ ∧ ClosedTest A.x θ ∧
      (∀ f : Poly n, IntegrableAtFilter (fun z => ‖eval z f‖^2 * density θ z)
        (𝓝 A.x) volume → f ∈ A.ideal) ∧
      ∀ p : ℝ, 0 < p → p ≤ 1 → passes A.x (fun z => θ z - p * block H hne z) := by
  let v := block H hne
  have hv : LogForm v := .tuple H hne
  have hz (t : ℝ) (ht : 0 < t) :
      ¬ ClosedTest A.x (fun y => A.ψ y + t*v y) := by
    intro h
    obtain ⟨f,hf,hp⟩ := split.choose hψ H hne hgood ht h
    have hmem : f ∈ A.ideal := hspan ▸ (Ideal.subset_span (show f ∈ (H : Set _) from hf))
    exact hmem hp
  obtain ⟨S,rows⟩ := tab.local_rows A.x hψ hv
  obtain ⟨l,a,hl,ha,h2,hla,hline,hboundary⟩ := boundary_segment rows A.admissible hz
  let θ := segmentWeight A.ψ v l a
  have hform : LogForm θ :=
    (hψ.scale (show 0 ≤ 1-a by linarith)).add (hv.scale (mul_pos hl ha).le)
  have hedge := (rows.closed_iff _ _).mpr hline
  have hc : ClosedTest A.x θ := by
    convert A.admissible.mid hedge using 1
    funext y
    unfold θ segmentWeight pair
    ring
  have hs : StrictTest A.x (fun y => θ y - v y) :=
    strict_block ha (by linarith) hla A.admissible (block_bounded H hne A.x)
  exact ⟨θ,hform,hc,cancel_to_ideal A tab ha hform hboundary,
    fun _ hp hp' => small_block_powers tab hform hv hc hs hp hp'⟩

end Flatness.Local.Cone
