import Flatness.ParameterField
import Flatness.LogForms

/-! Elementary specialization, IV. Unit sequences have bounded logarithmic
rates. Pass to one subsequence, discard a finite initial segment and obtain
a path satisfying the whole ideal at every term. -/
noncomputable section
open Filter Real MvPolynomial
open scoped Topology
namespace Flatness.Local.Seq
variable {n d : ℕ} {P : Ideal (Poly n)}

def values (z : Fin n → B) (t : ℕ) : Point n := fun i => (z i).val t

def slope (z : Fin n → B) (t : ℕ) : V n := fun i => log ‖values z t i‖ / t

lemma unit_limits (x : B) (h : IsUnit (quotient x)) :
    ∃ a b : ℝ, ∀ᶠ t : ℕ in atTop,
      x.val t ≠ 0 ∧ log ‖x.val t‖ / t ∈ Set.Icc a b := by
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨y,rfl⟩ := toG.rangeRestrict_surjective w
  change quotient x * quotient y = 1 at hw
  rw [← map_mul,← map_one quotient,agree] at hw
  obtain ⟨a,_,ha⟩ := (show Moderate y.val from y.property)
  obtain ⟨b,_,hb⟩ := (show Moderate x.val from x.property)
  refine ⟨-a,b,?_⟩
  filter_upwards [hw,ha,hb,eventually_gt_atTop 0] with t ht hy hx hp
  change x.val t * y.val t = 1 at ht
  have hx' := left_ne_zero_of_mul (show x.val t * y.val t ≠ 0 by rw [ht]; norm_num)
  have hy' := right_ne_zero_of_mul (show x.val t * y.val t ≠ 0 by rw [ht]; norm_num)
  have he := congrArg (fun z : ℂ => log ‖z‖) ht
  simp only [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hx') (norm_ne_zero_iff.mpr hy'),
    norm_one,Real.log_one] at he
  have h₁ := Real.log_le_log (norm_pos_iff.mpr hy') hy
  have h₂ := Real.log_le_log (norm_pos_iff.mpr hx') hx
  rw [log_exp] at h₁ h₂
  have hp' : (0:ℝ) < t := by exact_mod_cast hp
  exact ⟨hx',(le_div_iff₀ hp').mpr (by linarith),(div_le_iff₀ hp').mpr h₂⟩

lemma common_relations (z : Fin n → B)
    (h : ∀ f ∈ P, ∀ᶠ t in atTop, eval (values z t) f = 0) :
    ∀ᶠ t in atTop, ∀ f ∈ P, eval (values z t) f = 0 := by
  by_cases hp : P = ⊥
  · subst P
    simp
  obtain ⟨S,_,_,hS⟩ := finite_generators hp
  have hh : ∀ᶠ t in atTop, ∀ f ∈ S, eval (values z t) f = 0 := by
    rw [Filter.eventually_all_finset]
    exact fun f hf => h f (by rw [← hS]; exact Ideal.subset_span hf)
  filter_upwards [hh] with t ht
  have hi : P ≤ RingHom.ker (eval (values z t)) := by
    rw [← hS, Ideal.span_le]
    exact ht
  exact fun f hf => hi hf

theorem extract (z : Fin n → B) (hu : ∀ i, IsUnit (quotient (z i)))
    (hrel : ∀ f ∈ P, ∀ᶠ t in atTop, eval (values z t) f = 0)
    (i : Fin d → Fin n) (a : Fin d → ℝ) (ha : LinearIndependent ℤ a)
    (hray : ∀ j, quotient (z (i j)) = quotient (point (a j))) :
    ∃ p : LogPath P, p.independentCoords d := by
  choose lo hi bound using fun j => unit_limits _ (hu j)
  have hall := Filter.eventually_all.mpr bound
  have hbox : ∀ᶠ t in atTop, slope z t ∈ Set.Icc lo hi := by
    filter_upwards [hall] with t ht
    exact ⟨fun j => (ht j).2.1,fun j => (ht j).2.2⟩
  obtain ⟨ω,_,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' hbox.frequently
  have hω (j) : ω (i j) = a j := by
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp hlim (i j))
    apply tendsto_const_nhds.congr'
    filter_upwards [hφ.tendsto_atTop.eventually ((agree _ _).mp (hray j)),
      hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with t ht hp
    change a j = log ‖(z (i j)).val (φ t)‖ / (φ t:ℝ)
    rw [ht]
    change a j = log ‖(exp (a j * φ t) : ℂ)‖ / (φ t:ℝ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),log_exp,
      mul_div_cancel_right₀ _ (by positivity)]
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually
    (hall.and (common_relations z hrel)))
  let p : LogPath P := {
    y := fun t => values z (φ (t+T))
    nonzero := fun t j => ((hT _ (Nat.le_add_left T t)).1 j).1
    relations := fun t => (hT _ (Nat.le_add_left T t)).2
    time := fun t => φ (t+T)
    large := tendsto_natCast_atTop_atTop.comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat T))
    ω := ω
    rates := fun j => (tendsto_pi_nhds.mp hlim j).comp (tendsto_add_atTop_nat T) }
  refine ⟨p,i,?_⟩
  change LinearIndependent ℤ (fun j => ω (i j))
  simpa only [show (fun j => ω (i j)) = a from funext hω] using ha

end Flatness.Local.Seq
