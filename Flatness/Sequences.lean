import Flatness.Monomials
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Algebra.Polynomial.Lifts

/-! Elementary specialization, I. Complex sequences of at most exponential
growth. We identify sequences once they agree for all sufficiently large
indices. Roots of a monic polynomial still satisfy an exponential bound. -/
open Filter Finset Real Polynomial
open scoped Topology
noncomputable section
namespace Flatness.Local.Seq

def Moderate (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℕ in atTop, ‖f t‖ ≤ exp (C * t)

lemma const_bound (z : ℂ) : Moderate (fun _ => z) := by
  refine ⟨‖z‖,norm_nonneg _,?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  have h : (1:ℝ) ≤ t := by exact_mod_cast ht
  nlinarith [add_one_le_exp (‖z‖ * t), norm_nonneg z]

lemma double_bound {C : ℝ} {t : ℕ} (ht : 1 ≤ t) :
    exp (C*t) + exp (C*t) ≤ exp ((C+1)*t) := by
  rw [add_mul,one_mul,exp_add,← mul_two]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith [add_one_le_exp (t:ℝ), show (1:ℝ) ≤ t by exact_mod_cast ht]

def sequences : Subring (ℕ → ℂ) where
  carrier := {f | Moderate f}
  one_mem' := const_bound 1
  zero_mem' := const_bound 0
  neg_mem' := by
    rintro f ⟨C,hC,hf⟩
    exact ⟨C,hC,by simpa using hf⟩
  add_mem' := by
    rintro f g ⟨C,hC,hf⟩ ⟨D,hD,hg⟩
    refine ⟨C+D+1,by positivity,?_⟩
    filter_upwards [hf,hg,eventually_ge_atTop 1] with t ht hu hv
    have h1 := ht.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (Nat.cast_nonneg t)))
    have h2 := hu.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (Nat.cast_nonneg t)))
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (double_bound hv))
  mul_mem' := by
    rintro f g ⟨C,hC,hf⟩ ⟨D,hD,hg⟩
    refine ⟨C+D,by positivity,?_⟩
    filter_upwards [hf,hg] with t ht hu
    rw [Pi.mul_apply,norm_mul,add_mul,exp_add]
    exact mul_le_mul ht hu (norm_nonneg _) (exp_pos _).le

abbrev B := ↥sequences
abbrev G := Germ (atTop : Filter ℕ) ℂ
def toG : B →+* G := (Germ.coeRingHom atTop).comp sequences.subtype
abbrev R := ↥toG.range
def quotient : B →+* R := toG.rangeRestrict
def atTime (t : ℕ) : B →+* ℂ := (Pi.evalRingHom _ t).comp sequences.subtype

lemma agree (f g : B) : quotient f = quotient g ↔ f.val =ᶠ[atTop] g.val := by
  rw [← Subtype.val_inj]
  exact Germ.coe_eq

def constant : ℂ →+* B where
  toFun z := ⟨fun _ => z, const_bound z⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def scalar : ℂ →+* R := quotient.comp constant

lemma poly_bound (p : Polynomial B) (hp : p.Monic) (z : ℕ → ℂ)
    (hz : ∀ t, (p.map (atTime t)).IsRoot (z t)) : Moderate z := by
  choose C hC hc using (fun i => (show Moderate (p.coeff i).val from (p.coeff i).property))
  let D := ∑ i ∈ range p.natDegree, C i
  have hd : 0 ≤ D := sum_nonneg (fun i _ => hC i)
  refine ⟨D+1,by positivity,?_⟩
  have hfin := (range p.natDegree).eventually_all.mpr
    (fun i _ => hc i)
  filter_upwards [hfin,eventually_ge_atTop 1] with t ht ht'
  have hmono := hp.map (atTime t)
  have hb := (hz t).norm_lt_cauchyBound hmono.ne_zero
  rw [Polynomial.cauchyBound,hmono.leadingCoeff,nnnorm_one,div_one,hp.natDegree_map] at hb
  let r : NNReal := ⟨exp (D*t),(exp_pos _).le⟩
  have hle : (range p.natDegree).sup (fun i => ‖(p.map (atTime t)).coeff i‖₊) ≤ r := by
    apply Finset.sup_le
    intro i hi
    rw [coeff_map]
    change ‖(p.coeff i).val t‖ ≤ exp (D*t)
    have hci : C i ≤ D := single_le_sum (fun j _ => hC j) hi
    exact (ht i hi).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hci (Nat.cast_nonneg _)))
  have hlt : ‖z t‖₊ ≤ r+1 := hb.le.trans (add_le_add hle le_rfl)
  have h1 : 1 ≤ exp (D*t) := Real.one_le_exp (by positivity)
  have h2 : ‖z t‖ ≤ exp (D*t) + 1 := by exact_mod_cast hlt
  exact h2.trans ((add_le_add le_rfl h1).trans (double_bound ht'))

lemma root_sequence (p : Polynomial B) (hp : p.Monic) (hd : 0 < p.natDegree) :
    ∃ w : B, p.eval w = 0 := by
  have he (t : ℕ) : ∃ z, (p.map (atTime t)).IsRoot z := by
    apply IsAlgClosed.exists_root
    intro h
    have hh : (p.map (atTime t)).natDegree = 0 := by simp [Polynomial.natDegree,h]
    rw [hp.natDegree_map] at hh
    exact hd.ne' hh
  choose z hz using he
  let w : B := ⟨z,poly_bound p hp z hz⟩
  refine ⟨w, Subtype.ext (funext fun t => ?_)⟩
  change atTime t (p.eval w) = 0
  rw [← eval_map_apply]
  exact hz t

lemma root (p : Polynomial R) (hp : p.Monic) (hd : 0 < p.natDegree) :
    ∃ w : R, p.eval w = 0 := by
  have hsurj : Function.Surjective quotient := toG.rangeRestrict_surjective
  have hl : p ∈ Polynomial.lifts quotient := Polynomial.mem_lifts_of_surjective hsurj p
  obtain ⟨q,hq,he,hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
  obtain ⟨w,hw⟩ := root_sequence q hm (hd.trans_eq he.symm)
  exact ⟨quotient w,by rw [← hq,eval_map_apply,hw,map_zero]⟩

/-- Extend by a single algebraic generator and apply the preceding root bound. -/
theorem extend {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    [FiniteDimensional K F] (φ : K →+* R) :
    ∃ σ : F →+* R, ∀ a : K, σ (algebraMap K F a) = φ a := by
  letI : Algebra K R := φ.toAlgebra
  let b := Field.powerBasisOfFiniteOfSeparable K F
  have hm := minpoly.monic b.isIntegral_gen
  have hd := minpoly.natDegree_pos b.isIntegral_gen
  have hd' : 0 < ((minpoly K b.gen).map φ).natDegree := by rwa [hm.natDegree_map]
  obtain ⟨w,hw⟩ := root _ (hm.map φ) hd'
  have h : aeval w (minpoly K b.gen) = 0 := by
    rw [Polynomial.aeval_def]
    exact (Polynomial.eval_map φ _).symm.trans hw
  exact ⟨(b.lift w h).toRingHom,fun a => (b.lift w h).commutes a⟩

end Flatness.Local.Seq
