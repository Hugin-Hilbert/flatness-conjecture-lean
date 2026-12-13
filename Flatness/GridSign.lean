import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signs on the integer exponential grid. A finite comparison table suffices
for any real coefficient vector. Its normal vectors depend only on the
monomial exponents, while the integer cutoffs may depend on the coefficients.
A nearby pair can be combined exactly because the weight gaps are integers.
When the least weight is isolated it determines the sign. -/
noncomputable section
open Finset Filter Real MvPolynomial
open scoped Topology
namespace Flatness.Local
namespace Grid
variable {α : Type*} [DecidableEq α]

def agrees (D : Finset α) (N : ℕ) (k l : α → ℤ) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, ∀ b : ℤ, |b| ≤ (N : ℤ) → (k i - k j ≤ b ↔ l i - l j ≤ b)

lemma agrees.restrict {D : Finset α} {N : ℕ} {k l : α → ℤ}
    (h : agrees D N k l) (j : α) : agrees (D.erase j) N k l :=
  fun i hi i' hi' => h i (mem_of_mem_erase hi) i' (mem_of_mem_erase hi')

omit [DecidableEq α] in
lemma agrees.gap {D : Finset α} {N : ℕ} {k l : α → ℤ} {i j : α}
    (h : agrees D N k l) (hi : i ∈ D) (hj : j ∈ D) {b : ℤ} (hb : |b| ≤ (N:ℤ))
    (he : k j - k i = b) : l j - l i = b := by
  have h₁ := (h j hj i hi b hb).mp he.le
  have h₂ := (h i hi j hj (-b) (by rwa [abs_neg])).mp (by omega)
  omega

def value (D : Finset α) (c : α → ℝ) (k : α → ℤ) : ℝ := ∑ i ∈ D, c i * exp (-(k i : ℝ))

lemma drop_zero (D : Finset α) (c : α → ℝ) (k : α → ℤ) {j : α} (hj : c j = 0) :
    value D c k = value (D.erase j) c k := by
  unfold value
  exact (sum_erase _ (by rw [hj,zero_mul])).symm

def fold (c : α → ℝ) (i j : α) (b : ℤ) (x : α) :=
  c x + if x = i then c j * exp (-(b:ℝ)) else 0

lemma merge (D : Finset α) (c : α → ℝ) (k : α → ℤ) {i j : α}
    (hi : i ∈ D) (hj : j ∈ D) (hne : j ≠ i) {b : ℤ} (he : k j - k i = b) :
    value D c k = value (D.erase j) (fold c i j b) k := by
  unfold value fold
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
    if_pos (mem_erase.mpr ⟨hne.symm,hi⟩)]
  rw [← D.sum_erase_add (fun x => c x * exp (-(k x : ℝ))) hj]
  rw [mul_assoc, ← Real.exp_add, ← he, Int.cast_sub]
  congr 3
  ring

omit [DecidableEq α] in
lemma margin (D : Finset α) (c : α → ℝ) (hc : ∀ i ∈ D, c i ≠ 0) :
    ∃ M : ℕ, ∀ i ∈ D, (∑ j ∈ D, |c j|) * exp (-(M:ℝ)) < |c i| := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (∑ j ∈ D, |c j|)
  rw [mul_zero] at h
  apply Filter.Eventually.exists (f := atTop)
  rw [eventually_all_finset]
  exact fun i hi => h.eventually (gt_mem_nhds (abs_pos.mpr (hc i hi)))

lemma dominant (D : Finset α) (c : α → ℝ) (k : α → ℤ) {M : ℕ} {i : α}
    (hi : i ∈ D) (hM : (∑ j ∈ D, |c j|) * exp (-(M:ℝ)) < |c i|)
    (hgap : ∀ j ∈ D, j ≠ i → (M:ℤ) < k j - k i) :
    SignType.sign (value D c k) = SignType.sign (c i) := by
  have hbound : |value (D.erase i) c k| < |c i * exp (-(k i:ℝ))| := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hM (exp_pos (-(k i:ℝ))))
    unfold value
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul,sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i D)
      (fun j _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le) (exp_pos _).le))
    refine sum_le_sum fun j hj => ?_
    rw [abs_mul,abs_of_pos (exp_pos _),mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [exp_le_exp]
    have hm : (M:ℝ) < (k j:ℝ) - k i := by
      exact_mod_cast hgap j (mem_of_mem_erase hj) (mem_erase.mp hj).1
    linarith
  have heq : value D c k = c i * exp (-(k i:ℝ)) + value (D.erase i) c k :=
    (D.add_sum_erase (fun j => c j * exp (-(k j:ℝ))) hi).symm
  rw [heq]
  have hpos : 0 < |c i * exp (-(k i:ℝ))| := (abs_nonneg _).trans_lt hbound
  have hne := (abs_pos.mp hpos)
  have hσ : SignType.sign (c i * exp (-(k i:ℝ))) = SignType.sign (c i) := by
    rw [sign_mul, sign_pos (exp_pos _), mul_one]
  rw [← hσ]
  rcases hne.lt_or_gt with hneg | hpositive
  · rw [abs_of_neg hneg] at hbound
    rw [sign_neg (show c i * exp (-(k i:ℝ)) + value (D.erase i) c k < 0 from
      by linarith [(abs_lt.mp hbound).2]),sign_neg hneg]
  · rw [abs_of_pos hpositive] at hbound
    rw [sign_pos (show 0 < c i * exp (-(k i:ℝ)) + value (D.erase i) c k from
      by linarith [(abs_lt.mp hbound).1]),sign_pos hpositive]


private def stable (D : Finset α) (c : α → ℝ) (N : ℕ) :=
  ∀ k l : α → ℤ, agrees D N k l → SignType.sign (value D c k) = SignType.sign (value D c l)

private lemma induction_step (D : Finset α) (c : α → ℝ) (hD : D.Nonempty)
    (ih : ∀ j ∈ D, ∀ c' : α → ℝ, ∀ᶠ N : ℕ in atTop, stable (D.erase j) c' N) :
    ∀ᶠ N : ℕ in atTop, stable D c N := by
  by_cases hc : ∀ j ∈ D, c j ≠ 0
  · obtain ⟨M,hM⟩ := margin D c hc
    have hr : ∀ᶠ N : ℕ in atTop, ∀ i ∈ D, ∀ j ∈ D, ∀ b ∈ Finset.Icc (0:ℤ) (M:ℤ),
        stable (D.erase j) (fold c i j b) N := by
      simp only [eventually_all_finset]
      exact fun i _ j hj b _ => ih j hj (fold c i j b)
    filter_upwards [hr,eventually_ge_atTop M] with N hn hMN
    intro k l h
    obtain ⟨i,hi,hmin⟩ := exists_min_image D k hD
    by_cases hclose : ∃ j ∈ D, j ≠ i ∧ k j - k i ≤ M
    · obtain ⟨j,hj,hne,hjM⟩ := hclose
      have hb := sub_nonneg.mpr (hmin j hj)
      have hb' : |k j - k i| ≤ N := by
        rw [abs_of_nonneg hb]
        exact hjM.trans (by exact_mod_cast hMN)
      rw [merge D c k hi hj hne (rfl : k j - k i = _),
        merge D c l hi hj hne (h.gap hi hj hb' rfl)]
      exact hn i hi j hj _ (mem_Icc.mpr ⟨hb,hjM⟩) k l (h.restrict j)
    · push Not at hclose
      have hbound : |(M:ℤ)| ≤ N := by simpa using (Int.ofNat_le.mpr hMN)
      have hfar : ∀ j ∈ D, j ≠ i → (M:ℤ) < l j - l i := by
        intro j hj hne
        exact lt_of_not_ge (fun hle => (hclose j hj hne).not_ge
          ((h j hj i hi _ hbound).mpr hle))
      rw [dominant D c k hi (hM i hi) hclose,dominant D c l hi (hM i hi) hfar]
  · push Not at hc
    obtain ⟨j,hj,hzero⟩ := hc
    filter_upwards [ih j hj c] with N hN
    intro k l h
    rw [drop_zero D c k hzero,drop_zero D c l hzero]
    exact hN k l (h.restrict j)

omit [DecidableEq α] in
theorem sign_stable (D : Finset α) (c : α → ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ k l : α → ℤ, agrees D N k l →
        SignType.sign (value D c k) = SignType.sign (value D c l) := by
  classical
  induction D using Finset.strongInductionOn generalizing c with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | hd
    · simp [value]
    exact induction_step D c hd fun j hj c' => ih (D.erase j) (erase_ssubset hj) c'

end Grid
variable {ι : Type*} [Fintype ι]

namespace Grid

def weight (k : ι → ℕ) (v : ι →₀ ℕ) : ℤ := ∑ i, (v i:ℤ) * (k i:ℤ)

lemma eval_eq_value (p : MvPolynomial ι ℝ) (k : ι → ℕ) :
    eval (fun i => exp (-(k i:ℝ))) p =
      value p.support (fun v => MvPolynomial.coeff v p) (weight k) := by
  have h := congrArg (eval (fun i => exp (-(k i:ℝ)))) (MvPolynomial.as_sum p)
  rw [h,map_sum]
  apply sum_congr rfl
  intro v _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  simp only [weight,Int.cast_sum,Int.cast_mul,Int.cast_natCast,← Finset.sum_neg_distrib,
    Real.exp_sum]
  apply prod_congr rfl
  intro i _
  rw [← Real.exp_nat_mul,mul_neg]

def difference (p : (ι →₀ ℕ) × (ι →₀ ℕ)) (i : ι) : ℤ :=
  (p.1 i:ℤ) - (p.2 i:ℤ)

lemma difference_pair (v w : ι →₀ ℕ) (k : ι → ℕ) :
    ∑ i, difference (v,w) i * (k i:ℤ) = weight k v - weight k w := by
  simp only [difference,weight,sub_mul,sum_sub_distrib]

end Grid

/-- The same family of integer linear forms works for every polynomial
supported on D. The thresholds may vary with its coefficients. -/
theorem grid_sign (D : Finset (ι →₀ ℕ)) :
    ∃ B : Finset (ι → ℤ), ∀ p : MvPolynomial ι ℝ, p.support ⊆ D →
      ∃ N : ℕ, ∀ k l : ι → ℕ,
        (∀ a ∈ B, ∀ b : ℤ, |b| ≤ (N:ℤ) →
          ((∑ i, a i * (k i:ℤ)) ≤ b ↔ (∑ i, a i * (l i:ℤ)) ≤ b)) →
        SignType.sign (eval (fun i => exp (-(k i:ℝ))) p) =
          SignType.sign (eval (fun i => exp (-(l i:ℝ))) p) := by
  classical
  refine ⟨(D ×ˢ D).image Grid.difference,?_⟩
  intro p hp
  obtain ⟨N,hN⟩ := (Grid.sign_stable p.support (fun v => MvPolynomial.coeff v p)).exists
  refine ⟨N,?_⟩
  intro k l h
  rw [Grid.eval_eq_value,Grid.eval_eq_value]
  apply hN
  intro v hv w hw b hb
  have hmem : Grid.difference (v,w) ∈ (D ×ˢ D).image Grid.difference :=
    mem_image.mpr ⟨(v,w),mem_product.mpr ⟨hp hv,hp hw⟩,rfl⟩
  simpa only [Grid.difference_pair] using h _ hmem b hb

end Flatness.Local
