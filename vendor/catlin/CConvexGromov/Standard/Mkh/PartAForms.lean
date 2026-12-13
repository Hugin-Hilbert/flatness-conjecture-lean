-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.PartAClifford
import CConvexGromov.Standard.Mkh.PartAIbp

/-!
# Calculus of coefficient families (Part A of the plan `mkh`)

* linearity of the Wirtinger derivatives;
* `IsCoord T`: a functional on pointwise forms that is zero or a multiple of one coordinate (both
 `extMul k · J` and `formCoeffExt · j K` are of this kind), with its calculus;
* `classicalDbarCoeff` and `thetaW` written with `extMul`, `cext` and `deltaW`;
* the support `formSupp v` of a coefficient family, vanishing and continuity of the expressions of
 the interior identity.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff

variable {n q : ℕ}

/-! ### Linearity of the Wirtinger derivatives -/

lemma dPartial_const_mul {f : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x) (c : ℂ)
    (j : Fin n) : dPartial j (fun y => c * f y) x = c * dPartial j f x := by
  rw [dPartial_mul (f := fun _ => c) (g := f) (differentiableAt_const c) hf, dPartial_const]
  ring

lemma dbarPartial_const_mul {f : Cn n → ℂ} {x : Cn n} (hf : DifferentiableAt ℝ f x) (c : ℂ)
    (j : Fin n) : dbarPartial j (fun y => c * f y) x = c * dbarPartial j f x := by
  rw [dbarPartial_mul (f := fun _ => c) (g := f) (differentiableAt_const c) hf, dbarPartial_const]
  ring

lemma dPartial_sum {ι : Type*} (s : Finset ι) {f : ι → Cn n → ℂ} {x : Cn n}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (j : Fin n) :
    dPartial j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, dPartial j (f i) x := by
  have h : fderiv ℝ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, fderiv ℝ (f i) x :=
    (HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt).fderiv
  unfold dPartial
  rw [h, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]

lemma dbarPartial_sum {ι : Type*} (s : Finset ι) {f : ι → Cn n → ℂ} {x : Cn n}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (j : Fin n) :
    dbarPartial j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, dbarPartial j (f i) x := by
  have h : fderiv ℝ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, fderiv ℝ (f i) x :=
    (HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt).fderiv
  unfold dbarPartial
  rw [h, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]

lemma dPartial_neg (f : Cn n → ℂ) (x : Cn n) (j : Fin n) :
    dPartial j (fun y => -f y) x = -dPartial j f x := by
  have h : fderiv ℝ (fun y => -f y) x = -fderiv ℝ f x := fderiv_fun_neg
  unfold dPartial
  rw [h]
  simp only [_root_.neg_apply]
  ring

lemma dbarPartial_neg (f : Cn n → ℂ) (x : Cn n) (j : Fin n) :
    dbarPartial j (fun y => -f y) x = -dbarPartial j f x := by
  have h : fderiv ℝ (fun y => -f y) x = -fderiv ℝ f x := fderiv_fun_neg
  unfold dbarPartial
  rw [h]
  simp only [_root_.neg_apply]
  ring

/-! ### Coordinate functionals -/

/-- A functional on pointwise forms that is identically zero or a multiple of one coordinate. -/
def IsCoord {ι : Type*} (T : (ι → ℂ) → ℂ) : Prop :=
  (∀ η, T η = 0) ∨ ∃ (c : ℂ) (i : ι), ∀ η, T η = c * η i

lemma isCoord_formCoeffExt (j : Fin n) (K : MultiIdx n q) :
    IsCoord (fun η : MultiIdx n (q + 1) → ℂ => formCoeffExt η j K) := by
  by_cases h : j ∈ K.1
  · exact Or.inl fun η => formCoeffExt_of_mem η h
  · exact Or.inr ⟨_, _, fun η => formCoeffExt_of_notMem η h⟩

lemma isCoord_extMul (k : Fin n) (J : MultiIdx n (q + 1)) :
    IsCoord (fun α : MultiIdx n q → ℂ => extMul k α J) := by
  by_cases h : k ∈ J.1
  · exact Or.inr ⟨_, _, fun α => extMul_of_mem k α h⟩
  · exact Or.inl fun α => extMul_of_notMem k α h

namespace IsCoord

variable {ι : Type*} {T : (ι → ℂ) → ℂ}

lemma map_sum (hT : IsCoord T) {κ : Type*} (s : Finset κ) (η : κ → ι → ℂ) :
    T (fun i => ∑ a ∈ s, η a i) = ∑ a ∈ s, T (η a) := by
  rcases hT with h | ⟨c, i, h⟩
  · simp [h]
  · simp only [h, Finset.mul_sum]

lemma map_neg (hT : IsCoord T) (η : ι → ℂ) : T (fun i => -η i) = -T η := by
  rcases hT with h | ⟨c, i, h⟩
  · simp [h]
  · simp only [h, mul_neg]

lemma map_const_mul (hT : IsCoord T) (a : ℂ) (η : ι → ℂ) : T (fun i => a * η i) = a * T η := by
  rcases hT with h | ⟨c, i, h⟩
  · simp [h]
  · simp only [h]; ring

lemma map_sub (hT : IsCoord T) (η ξ : ι → ℂ) : T (fun i => η i - ξ i) = T η - T ξ := by
  rcases hT with h | ⟨c, i, h⟩
  · simp [h]
  · simp only [h, mul_sub]

lemma map_add (hT : IsCoord T) (η ξ : ι → ℂ) : T (fun i => η i + ξ i) = T η + T ξ := by
  rcases hT with h | ⟨c, i, h⟩
  · simp [h]
  · simp only [h, mul_add]

lemma dPartial_comp (hT : IsCoord T) (b : ι → Cn n → ℂ) (x : Cn n)
    (hd : ∀ i, DifferentiableAt ℝ (b i) x) (j : Fin n) :
    dPartial j (fun y => T (fun i => b i y)) x = T (fun i => dPartial j (b i) x) := by
  rcases hT with h | ⟨c, i, h⟩
  · simp [h]
  · simp only [h]
    exact dPartial_const_mul (hd i) c j

lemma dbarPartial_comp (hT : IsCoord T) (b : ι → Cn n → ℂ) (x : Cn n)
    (hd : ∀ i, DifferentiableAt ℝ (b i) x) (j : Fin n) :
    dbarPartial j (fun y => T (fun i => b i y)) x = T (fun i => dbarPartial j (b i) x) := by
  rcases hT with h | ⟨c, i, h⟩
  · simp [h]
  · simp only [h]
    exact dbarPartial_const_mul (hd i) c j

lemma contDiff_comp (hT : IsCoord T) {b : ι → Cn n → ℂ} {k : WithTop ℕ∞}
    (hb : ∀ i, ContDiff ℝ k (b i)) : ContDiff ℝ k (fun y => T (fun i => b i y)) := by
  rcases hT with h | ⟨c, i, h⟩
  · simp only [h]; exact contDiff_const
  · simp only [h]; exact contDiff_const.mul (hb i)

lemma continuous_comp (hT : IsCoord T) {b : ι → Cn n → ℂ}
    (hb : ∀ i, Continuous (b i)) : Continuous (fun y => T (fun i => b i y)) := by
  rcases hT with h | ⟨c, i, h⟩
  · simp only [h]; exact continuous_const
  · simp only [h]; exact continuous_const.mul (hb i)

lemma memLp_comp (hT : IsCoord T) {b : ι → Cn n → ℂ}
    (hb : ∀ i, MemLp (b i) 2 volume) : MemLp (fun y => T (fun i => b i y)) 2 volume := by
  rcases hT with h | ⟨c, i, h⟩
  · simp only [h]; exact MemLp.zero
  · simp only [h]; exact (hb i).const_mul c

lemma eq_zero_of_forall (hT : IsCoord T) {η : ι → ℂ} (h0 : ∀ i, η i = 0) : T η = 0 := by
  rcases hT with h | ⟨c, i, h⟩
  · exact h η
  · rw [h, h0, mul_zero]

end IsCoord

lemma extMul_sum {κ : Type*} (s : Finset κ) (η : κ → MultiIdx n q → ℂ) (k : Fin n)
    (J : MultiIdx n (q + 1)) :
    extMul k (fun I => ∑ a ∈ s, η a I) J = ∑ a ∈ s, extMul k (η a) J :=
  (isCoord_extMul k J).map_sum s η

lemma extMul_neg (η : MultiIdx n q → ℂ) (k : Fin n) (J : MultiIdx n (q + 1)) :
    extMul k (fun I => -η I) J = -extMul k η J :=
  (isCoord_extMul k J).map_neg η

lemma extMul_const_mul (a : ℂ) (η : MultiIdx n q → ℂ) (k : Fin n) (J : MultiIdx n (q + 1)) :
    extMul k (fun I => a * η I) J = a * extMul k η J :=
  (isCoord_extMul k J).map_const_mul a η

lemma formCoeffExt_sum {κ : Type*} (s : Finset κ) (η : κ → MultiIdx n (q + 1) → ℂ) (j : Fin n)
    (K : MultiIdx n q) :
    formCoeffExt (fun I => ∑ a ∈ s, η a I) j K = ∑ a ∈ s, formCoeffExt (η a) j K :=
  (isCoord_formCoeffExt j K).map_sum s η

lemma formCoeffExt_neg (η : MultiIdx n (q + 1) → ℂ) (j : Fin n) (K : MultiIdx n q) :
    formCoeffExt (fun I => -η I) j K = -formCoeffExt η j K :=
  (isCoord_formCoeffExt j K).map_neg η

lemma formCoeffExt_const_mul (a : ℂ) (η : MultiIdx n (q + 1) → ℂ) (j : Fin n)
    (K : MultiIdx n q) : formCoeffExt (fun I => a * η I) j K = a * formCoeffExt η j K :=
  (isCoord_formCoeffExt j K).map_const_mul a η

lemma contDiff_classicalDbarCoeff {v : CForm n q} {k : WithTop ℕ∞}
    (hv : ∀ I, ContDiff ℝ (k + 1) (v I)) (J : MultiIdx n (q + 1)) :
    ContDiff ℝ k (classicalDbarCoeff v J) := by
  unfold classicalDbarCoeff
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_dbarPartial (hv _) le_rfl j.1)

/-! ### The operators written with `extMul`, `cext` and `deltaW` -/

lemma cext_eq (a : CForm n (q + 1)) (j : Fin n) (K : MultiIdx n q) :
    cext a j K = fun y => formCoeffExt (fun I => a I y) j K := rfl

lemma classicalDbarCoeff_eq_sum_extMul (u : CForm n q) (J : MultiIdx n (q + 1)) (x : Cn n) :
    classicalDbarCoeff u J x = ∑ k : Fin n, extMul k (fun I => dbarPartial k (u I) x) J := by
  have h0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ J.1 →
      extMul k (fun I => dbarPartial k (u I) x) J = 0 := fun k _ hk => extMul_of_notMem k _ hk
  rw [← Finset.sum_subset (Finset.subset_univ J.1) h0, ← Finset.sum_attach]
  unfold classicalDbarCoeff
  exact Finset.sum_congr rfl fun k _ => (extMul_of_mem k.1 (fun I => dbarPartial k.1 (u I) x) k.2).symm

lemma thetaW_eq (φ : Cn n → ℝ) (v : CForm n (q + 1)) (K : MultiIdx n q) (x : Cn n) :
    thetaW φ v K x = -∑ j : Fin n, deltaW φ j (cext v j K) x := by
  unfold thetaW thetaC deltaW
  rw [Finset.sum_sub_distrib]
  ring

lemma thetaW_eq_thetaC_add_contrC (φ : Cn n → ℝ) (v : CForm n (q + 1)) (K : MultiIdx n q)
    (x : Cn n) : thetaW φ v K x = thetaC v K x + contrC φ v K x := rfl

lemma dPartial_cext (a : CForm n (q + 1)) (x : Cn n) (hd : ∀ I, DifferentiableAt ℝ (a I) x)
    (j' j : Fin n) (K : MultiIdx n q) :
    dPartial j' (cext a j K) x = formCoeffExt (fun I => dPartial j' (a I) x) j K :=
  (isCoord_formCoeffExt j K).dPartial_comp a x hd j'

lemma dbarPartial_cext (a : CForm n (q + 1)) (x : Cn n) (hd : ∀ I, DifferentiableAt ℝ (a I) x)
    (j' j : Fin n) (K : MultiIdx n q) :
    dbarPartial j' (cext a j K) x = formCoeffExt (fun I => dbarPartial j' (a I) x) j K :=
  (isCoord_formCoeffExt j K).dbarPartial_comp a x hd j'

lemma contDiff_cext {a : CForm n (q + 1)} {k : WithTop ℕ∞} (ha : ∀ I, ContDiff ℝ k (a I))
    (j : Fin n) (K : MultiIdx n q) : ContDiff ℝ k (cext a j K) :=
  (isCoord_formCoeffExt j K).contDiff_comp ha

/-! ### Support of a coefficient family -/

/-- The union of the topological supports of the coefficients. -/
def formSupp (v : CForm n q) : Set (Cn n) := ⋃ I, tsupport (v I)

lemma isCompact_formSupp {v : CForm n q} (hvc : ∀ I, HasCompactSupport (v I)) :
    IsCompact (formSupp v) := isCompact_iUnion fun I => hvc I

lemma coeff_eq_zero_of_notMem_formSupp {v : CForm n q} {x : Cn n} (hx : x ∉ formSupp v)
    (I : MultiIdx n q) (j : Fin n) :
    v I x = 0 ∧ dbarPartial j (v I) x = 0 ∧ dPartial j (v I) x = 0 :=
  eq_zero_of_notMem_tsupport (fun h => hx (Set.mem_iUnion.mpr ⟨I, h⟩)) j

lemma cext_eq_zero_of_notMem_formSupp {v : CForm n (q + 1)} {x : Cn n} (hx : x ∉ formSupp v)
    (j : Fin n) (K : MultiIdx n q) : cext v j K x = 0 :=
  (isCoord_formCoeffExt j K).eq_zero_of_forall
    fun I => (coeff_eq_zero_of_notMem_formSupp hx I j).1

lemma tsupport_cext_subset (v : CForm n (q + 1)) (j : Fin n) (K : MultiIdx n q) :
    tsupport (cext v j K) ⊆ formSupp v := by
  rcases isCoord_formCoeffExt (q := q) j K with h | ⟨c, I, h⟩
  · have : cext v j K = fun _ => 0 := by funext y; exact h _
    rw [this, tsupport_fun_zero]
    exact Set.empty_subset _
  · have : cext v j K = fun y => c * v I y := by funext y; exact h _
    rw [this]
    exact (tsupport_mul_subset_right).trans (Set.subset_iUnion (fun I => tsupport (v I)) I)

lemma hasCompactSupport_cext {v : CForm n (q + 1)} (hvc : ∀ I, HasCompactSupport (v I))
    (j : Fin n) (K : MultiIdx n q) : HasCompactSupport (cext v j K) :=
  (isCompact_formSupp hvc).of_isClosed_subset (isClosed_tsupport _) (tsupport_cext_subset v j K)

lemma cext_deriv_eq_zero_of_notMem_formSupp {v : CForm n (q + 1)} {x : Cn n}
    (hx : x ∉ formSupp v) (j : Fin n) (K : MultiIdx n q) (j' : Fin n) :
    cext v j K x = 0 ∧ dbarPartial j' (cext v j K) x = 0 ∧ dPartial j' (cext v j K) x = 0 :=
  eq_zero_of_notMem_tsupport (fun h => hx (tsupport_cext_subset v j K h)) j'

lemma classicalDbarCoeff_eq_zero_of_notMem_formSupp {v : CForm n q} {x : Cn n}
    (hx : x ∉ formSupp v) (J : MultiIdx n (q + 1)) : classicalDbarCoeff v J x = 0 := by
  unfold classicalDbarCoeff
  exact Finset.sum_eq_zero fun j _ => by
    rw [(coeff_eq_zero_of_notMem_formSupp hx _ j.1).2.1, mul_zero]

lemma thetaC_eq_zero_of_notMem_formSupp {v : CForm n (q + 1)} {x : Cn n}
    (hx : x ∉ formSupp v) (K : MultiIdx n q) : thetaC v K x = 0 := by
  unfold thetaC
  rw [neg_eq_zero]
  exact Finset.sum_eq_zero fun j _ => (cext_deriv_eq_zero_of_notMem_formSupp hx j K j).2.2

lemma contrC_eq_zero_of_notMem_formSupp (a : Cn n → ℝ) {v : CForm n (q + 1)} {x : Cn n}
    (hx : x ∉ formSupp v) (K : MultiIdx n q) : contrC a v K x = 0 := by
  unfold contrC
  exact Finset.sum_eq_zero fun j _ => by
    rw [cext_eq_zero_of_notMem_formSupp hx j K, mul_zero]

lemma thetaW_eq_zero_of_notMem_formSupp (φ : Cn n → ℝ) {v : CForm n (q + 1)} {x : Cn n}
    (hx : x ∉ formSupp v) (K : MultiIdx n q) : thetaW φ v K x = 0 := by
  rw [thetaW_eq_thetaC_add_contrC, thetaC_eq_zero_of_notMem_formSupp hx,
    contrC_eq_zero_of_notMem_formSupp φ hx, add_zero]

lemma gradbarSq_eq_zero_of_notMem_formSupp {v : CForm n q} {x : Cn n}
    (hx : x ∉ formSupp v) : gradbarSq v x = 0 := by
  unfold gradbarSq
  exact Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun j _ => by
    rw [(coeff_eq_zero_of_notMem_formSupp hx I j).2.1]; simp

lemma leviC_eq_zero_of_notMem_formSupp (φ : Cn n → ℝ) {v : CForm n (q + 1)} {x : Cn n}
    (hx : x ∉ formSupp v) : leviC φ v x = 0 := by
  unfold leviC
  exact Finset.sum_eq_zero fun K _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
    rw [cext_eq_zero_of_notMem_formSupp hx j K]; simp

/-- A continuous function vanishing outside a compact set is integrable. -/
lemma integrable_of_cont_vanish {F : Type*} [NormedAddCommGroup F] {S : Set (Cn n)}
    (hS : IsCompact S) {T : Cn n → F} (hT : Continuous T) (h0 : ∀ x, x ∉ S → T x = 0) :
    Integrable T volume :=
  hT.integrable_of_hasCompactSupport (HasCompactSupport.intro hS h0)

/-! ### Continuity -/

lemma continuous_dbarPartial {f : Cn n → ℂ} (hf : ContDiff ℝ 1 f) (j : Fin n) :
    Continuous (dbarPartial j f) :=
  (contDiff_dbarPartial hf (m := 0) (by norm_num) j).continuous

lemma continuous_dPartial {f : Cn n → ℂ} (hf : ContDiff ℝ 1 f) (j : Fin n) :
    Continuous (dPartial j f) :=
  (contDiff_dPartial hf (m := 0) (by norm_num) j).continuous

lemma continuous_ddbarTest {φ : Cn n → ℝ} (hφ : ContDiff ℝ 2 φ) (j k : Fin n) :
    Continuous (ddbarTest φ j k) :=
  continuous_dPartial (contDiff_dbarPartial (contDiff_ofReal hφ) (m := 1) (by norm_num) k) j

lemma continuous_classicalDbarCoeff {v : CForm n q} (hv : ∀ I, ContDiff ℝ 1 (v I))
    (J : MultiIdx n (q + 1)) : Continuous (classicalDbarCoeff v J) := by
  unfold classicalDbarCoeff
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_dbarPartial (hv _) j.1)

lemma continuous_thetaC {v : CForm n (q + 1)} (hv : ∀ I, ContDiff ℝ 1 (v I))
    (K : MultiIdx n q) : Continuous (thetaC v K) := by
  unfold thetaC
  exact (continuous_finsetSum _ fun j _ => continuous_dPartial (contDiff_cext hv j K) j).neg

lemma continuous_contrC {a : Cn n → ℝ} (ha : ContDiff ℝ 1 a) {v : CForm n (q + 1)}
    (hv : ∀ I, Continuous (v I)) (K : MultiIdx n q) : Continuous (contrC a v K) := by
  unfold contrC
  exact continuous_finsetSum _ fun j _ =>
    (continuous_dPartial (contDiff_ofReal ha) j).mul
      ((isCoord_formCoeffExt j K).continuous_comp hv)

lemma continuous_thetaW {φ : Cn n → ℝ} (hφ : ContDiff ℝ 1 φ) {v : CForm n (q + 1)}
    (hv : ∀ I, ContDiff ℝ 1 (v I)) (K : MultiIdx n q) : Continuous (thetaW φ v K) :=
  (continuous_thetaC hv K).add (continuous_contrC hφ (fun I => (hv I).continuous) K)

lemma continuous_gradbarSq {v : CForm n q} (hv : ∀ I, ContDiff ℝ 1 (v I)) :
    Continuous (gradbarSq v) := by
  unfold gradbarSq
  exact continuous_finsetSum _ fun I _ => continuous_finsetSum _ fun j _ =>
    (continuous_dbarPartial (hv I) j).norm.pow 2

lemma continuous_leviC {φ : Cn n → ℝ} (hφ : ContDiff ℝ 2 φ) {v : CForm n (q + 1)}
    (hv : ∀ I, Continuous (v I)) : Continuous (leviC φ v) := by
  unfold leviC
  exact continuous_finsetSum _ fun K _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => Complex.continuous_re.comp
      (((continuous_ddbarTest hφ j k).mul ((isCoord_formCoeffExt j K).continuous_comp hv)).mul
        (continuous_star.comp ((isCoord_formCoeffExt k K).continuous_comp hv)))

end CConvexGromov.Standard.Mkh
