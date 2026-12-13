import Flatness.Tables

/-! Section 3. A shared ball and a finite affine table let us move the
point without changing any polynomial or coefficient in the history. -/
noncomputable section
open Filter MvPolynomial
open scoped Topology
namespace Flatness.Local
variable {n : ℕ} {K : Set (V n)} {x : Point n} {ψ v : Weight n}

lemma pair_one (ψ v : Weight n) (t : ℝ) :
    pair ψ v 1 t = (fun y => ψ y + t*v y) := by
  ext y; simp [pair]

lemma OnTorus.nearby (hx : OnTorus x) : ∀ᶠ y in 𝓝 x, OnTorus y := by
  unfold OnTorus
  rw [Filter.eventually_all]
  exact fun i => (continuous_apply i).continuousAt.eventually (isOpen_ne.mem_nhds (hx i))

/-- Once the maximum of the generators has zero remaining threshold,
the finite table exposes a line through the initial exponent. -/
lemma boundary_segment {S : Rows} (r : LocalRows x ψ v S)
    (hψ : ClosedTest x ψ)
    (hz : ∀ t : ℝ, 0 < t → ¬ ClosedTest x (fun y => ψ y + t*v y)) :
    ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ 2*a < 1 ∧ c*a < 1 ∧
      accepts S (1-2*a) (c*(2*a)) ∧
      ∀ b, ¬StrictTest x (segmentWeight ψ v c b) := by
  have h0 : accepts S 1 0 := (r.closed_iff _ _).mp (by simpa [pair_one] using hψ)
  have hn (t : ℝ) (ht : 0 < t) : ¬ accepts S 1 t := by
    rw [← r.closed_iff]
    simpa [pair_one] using hz t ht
  obtain ⟨c,hc,hedge,hfail⟩ := exposed_edge S h0 hn
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min 1 (1/c) :=
    (show ∀ᶠ t in 𝓝 0, t < min 1 (1/c) from gt_mem_nhds (by positivity)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,ht,hts,htp⟩ := (hedge.and (hh.and self_mem_nhdsWithin)).exists
  have hp : 0 < t := htp
  have htc := (lt_div_iff₀ hc).mp (lt_min_iff.mp hts).2
  refine ⟨c,t/2,hc,by positivity,by linarith [(lt_min_iff.mp hts).1],by nlinarith,
    by rw [show 2*(t/2) = t by ring]; exact ht,fun b hb => ?_⟩
  exact hfail b ((r.strict_iff _ _).mp hb)

theorem avoid_of_integrals (split : TwoWeightSplit n) (tab : BallTables n)
    (damp : Damping n) (K : Set (V n)) : Avoidance K := by
  intro A s hist hx hne b hb
  obtain ⟨H,hH,hgood,hspan⟩ := finite_generators hne
  let v := block H hH
  have hv : LogForm v := .tuple H hH
  have hψ := hist.form
  have hz (t : ℝ) (ht : 0 < t) :
      ¬ ClosedTest A.x (fun y => A.ψ y + t*v y) := by
    intro h
    obtain ⟨f,hf,hp⟩ := split.choose hψ H hH hgood ht h
    have hmem : f ∈ A.ideal := hspan ▸ (Ideal.subset_span (show f ∈ (H : Set _) from hf))
    exact hmem hp
  obtain ⟨S,rows⟩ := tab.local_rows A.x hψ hv
  obtain ⟨c,a,hc,ha,h2,hca,hline,hboundary⟩ := boundary_segment rows A.admissible hz
  let θ := segmentWeight A.ψ v c a
  have hform : LogForm θ :=
    (hψ.scale (show 0 ≤ 1-a by linarith)).add (hv.scale (mul_pos hc ha).le)
  have hstart := (rows.closed_iff 1 0).mp (by simpa [pair_one] using A.admissible)
  have hex : ∃ y, OnTorus y ∧ ClosedTest y A.ψ ∧
      ClosedTest y (segmentWeight A.ψ v c (2*a)) ∧ eval y b ≠ 0 ∧ ¬passes y θ := by
    by_contra! h
    have hoff : ∀ᶠ y in 𝓝 A.x, eval y b ≠ 0 → passes y θ := by
      filter_upwards [hx.nearby,rows.common] with y hy hu
      exact h y hy (by simpa [pair_one] using hu _ _ hstart) (hu _ _ hline)
    have hpos : Positive A.x A.ψ b := Classical.byContradiction hb
    obtain ⟨N,hN,hpartial⟩ := damp A.x hform b hpos.1 hoff
    have hstrict : StrictTest A.x (fun y => θ y - N*L b y) := by
      have he : pair θ (L b) 1 (-(N:ℝ)) = (fun y => θ y - N*L b y) := by
        ext y; unfold pair; ring
      rw [← he,tab.strict hform (.log b),he]
      exact hpartial
    obtain ⟨u,_,_,hu⟩ := cancel_factor (v := v) (L₀ := c)
      (by exact_mod_cast hN : 0 < (N:ℝ)) ha hpos hstrict
    exact hboundary u hu
  obtain ⟨y,hy,hpass,hend,hb',hbad⟩ := hex
  let B := stageOf (split.rules K) hist hy hpass
  have hinc : A.ideal ≤ B.ideal := by
    rw [← hspan, Ideal.span_le]
    intro f hf
    have hh := strict_generator ha (by linarith) hca hpass
      (block_le hH (show f ∈ H from hf)) (block_bounded H hH y)
    intro hp
    obtain ⟨u,_,hu,hs⟩ := cancel_factor one_pos ha hp hh
    have he := strict_between ha hu hs hend
    exact hbad ((tab.strict hψ hv (1-a) (c*a)).mp he)
  exact ⟨y,hy,hpass,hb',fun _ h => hinc h⟩

end Flatness.Local
