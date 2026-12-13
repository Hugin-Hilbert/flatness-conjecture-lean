import Flatness.Vanishing

/-! Attainment of the positive scalar endpoint, enlargement of the prime,
and loss of radial threshold. No polyhedrality is needed for attainment here. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Flatness.Local
variable {n : ℕ}

structure Stage (n : ℕ) where
  x : Point n
  ψ : Weight n
  admissible : ClosedTest x ψ
  bounded : ∃ B : ℝ, ∀ᶠ y in near x, ψ y ≤ B
  split : MaxRule x ψ
  radialSplit : RadialRule x ψ

def Stage.ideal (A : Stage n) := primeIdeal (nullLoci n) A.split

theorem Stage.isPrime (A : Stage n) : A.ideal.IsPrime :=
  zeroThreshold_prime A.split A.admissible

def Stage.hasThreshold (A : Stage n) (τ : ℝ) : Prop :=
  radialTest A.x A.ψ τ ∧ ∀ t : ℝ, radialTest A.x A.ψ t → t ≤ τ

private def times (A : Stage n) (u : Weight n) :=
  {s : ℝ | 0 < s ∧ ClosedTest A.x (fun z => A.ψ z + s*u z)}

/-- To test a contraction a at the endpoint c, take an available b with
a*c < b ≤ c. Contract its weight by a*c/b. This matches the new logarithm
exactly and costs only a locally bounded factor. -/
private theorem attain (A : Stage n) (u : Weight n) (h : (times A u).Nonempty)
    (hb : BddAbove (times A u)) (hc : 0 < sSup (times A u)) :
    ClosedTest A.x (fun z => A.ψ z + sSup (times A u) * u z) := by
  let c := sSup (times A u)
  obtain ⟨B,hB⟩ := A.bounded
  intro a ha ha'
  obtain ⟨b,hb',hab⟩ := exists_lt_of_lt_csSup h (mul_lt_of_lt_one_left hc ha')
  have hbc : b ≤ c := le_csSup hb hb'
  have hp : 0 < b := hb'.1
  let t := a*c/b
  have ht : 0 < t := div_pos (mul_pos ha hc) hp
  have ht' : t < 1 := (div_lt_one hp).mpr hab
  have ha₀ : a ≤ t := (le_div_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hbc ha.le)
  have he : t*b = a*c := div_mul_cancel₀ _ hp.ne'
  obtain ⟨g,hg,hg'⟩ := hb'.2 t ht ht'
  refine ⟨exp (2*(t-a)*B) • g,hg.smul _,?_⟩
  filter_upwards [hB,hg'] with y hy hy'
  calc
    _ ≤ exp (2*(t-a)*B + -2*t*(A.ψ y + b*u y)) := by
      apply exp_le_exp.mpr
      change -2*a*(A.ψ y+c*u y) ≤ 2*(t-a)*B + -2*t*(A.ψ y+b*u y)
      linarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha₀),
        congrArg (fun r : ℝ => r * u y) he]
    _ ≤ _ := by rw [exp_add]; exact mul_le_mul_of_nonneg_left hy' (exp_pos _).le

/-- The same endpoint argument constructs the radial threshold even at
dimension zero. Only the upper bound on passing exponents is needed. -/
theorem Stage.radial_endpoint (A : Stage n) {d : ℕ}
    (hbound : ∀ t : ℝ, 0 < t → radialTest A.x A.ψ t → t ≤ d) :
    ∃ τ, 0 ≤ τ ∧ τ ≤ (d:ℝ) ∧ A.hasThreshold τ := by
  let S := times A (radial A.x)
  have hbd : BddAbove S := ⟨d,fun t h => hbound t h.1 h.2⟩
  by_cases h : S.Nonempty
  · obtain ⟨b,hb⟩ := h
    have hp : 0 < sSup S := hb.1.trans_le (le_csSup hbd hb)
    have ht := attain A (radial A.x) ⟨b,hb⟩ hbd hp
    refine ⟨sSup S,hp.le,hbound _ hp ht,ht,fun t htest => ?_⟩
    rcases le_or_gt t 0 with ht'|ht'
    · exact ht'.trans hp.le
    · exact le_csSup hbd ⟨ht',htest⟩
  · refine ⟨0,le_rfl,by positivity,?_,fun t ht => le_of_not_gt (fun h' => h ⟨t,h',ht⟩)⟩
    unfold radialTest
    simpa using A.admissible

theorem Stage.maximal_time (A : Stage n) (hn : 0 < n) {τ : ℝ} (hτ : A.hasThreshold τ)
    {l : ℕ} (hl : 0 < l) {f : Poly n} (hf : f ∉ A.ideal)
    (hj : f ∈ pointIdeal A.x ^ l ⊔ A.ideal) :
    ∃ c : ℝ, 0 < c ∧ ClosedTest A.x (addLog A.ψ c f) ∧
      ∀ s, 0 < s → ClosedTest A.x (addLog A.ψ s f) → s ≤ c := by
  have hpos : Positive A.x A.ψ f := Classical.byContradiction hf
  obtain ⟨s,hs,hs'⟩ := hpos.2
  have hne : (times A (L f)).Nonempty := ⟨s,hs,hs'⟩
  have hbd : BddAbove (times A (L f)) := by
    refine ⟨τ/l,?_⟩
    rintro t ⟨ht,ht'⟩
    have hc := order_cost hn A.split A.radialSplit hpos.1 hj ht.le
      (le_refl (0:ℝ)) (show radialTest A.x (addLog A.ψ t f) 0 by
        unfold radialTest addLog; simpa using ht')
    exact (le_div_iff₀ (by exact_mod_cast hl : 0 < (l:ℝ))).mpr
      (by simpa using hτ.2 _ hc)
  have hp := hs.trans_le (le_csSup hbd (show s ∈ times A (L f) from ⟨hs,hs'⟩))
  exact ⟨_,hp,attain A (L f) hne hbd hp,fun _ ht ht' => le_csSup hbd ⟨ht,ht'⟩⟩

theorem Stage.enlargement (A B : Stage n) {f : Poly n} (hf : f ∉ A.ideal)
    {c : ℝ} (hc : 0 < c) (hmax : ∀ s, 0 < s → ClosedTest A.x (addLog A.ψ s f) → s ≤ c)
    (hx : B.x = A.x) (he : B.ψ = addLog A.ψ c f) : A.ideal < B.ideal := by
  have hf' : f ∈ B.ideal := by
    rintro ⟨_,t,ht,ht'⟩
    rw [hx,he] at ht'
    have h : ClosedTest A.x (addLog A.ψ (c+t) f) := by
      apply ht'.compare (C := 0)
      exact Eventually.of_forall fun y => by unfold addLog; exact le_of_eq (by ring)
    exact (not_le.mpr (lt_add_of_pos_right c ht)) (hmax _ (add_pos hc ht) h)
  refine ⟨?_,fun h => hf (h hf')⟩
  intro g hg
  rintro ⟨hg0,t,ht,ht'⟩
  rw [hx,he] at ht'
  obtain ⟨M,hM⟩ := log_bounded A.x f
  refine hg ⟨hg0,t,ht,ht'.compare (C := c*M) ?_⟩
  filter_upwards [hM] with y hy
  unfold addLog
  linarith [mul_le_mul_of_nonneg_left hy hc.le]

theorem Stage.cost (A B : Stage n) (hn : 0 < n) {f : Poly n} (hf : f ∉ A.ideal)
    {l : ℕ} (hj : f ∈ pointIdeal A.x ^ l ⊔ A.ideal)
    {c τ τ' : ℝ} (hc : 0 < c) (hx : B.x = A.x) (he : B.ψ = addLog A.ψ c f)
    (ha : A.hasThreshold τ) (hb : B.hasThreshold τ') (ht : 0 ≤ τ') :
    c * l + τ' ≤ τ := by
  have h0 : f ≠ 0 := fun h => hf (h.symm ▸ A.ideal.zero_mem)
  have h := hb.1
  rw [hx,he] at h
  rw [add_comm]
  exact ha.2 _ (order_cost hn A.split A.radialSplit h0 hj hc.le ht h)

end Flatness.Local
