import Flatness.SimplexVolume
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Select independent integer columns from a lattice quotient and lower-bound
the determinant after weighting column j by j+1. -/
noncomputable section
namespace Flatness
variable {n d : ℕ}

def col (q : QuotientMap n d) (j : Fin n) := q.q (Pi.single j 1)

lemma col_span (q : QuotientMap n d) : Submodule.span ℝ (Set.range (col q)) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (col q))
  have him (x : V n) : q.q x ∈ S := by
    have hx : x = ∑ i, x i • (Pi.single i 1 : V n) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    refine S.sum_mem fun i _ => ?_
    rw [map_smul]
    exact S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have hstd (i : Fin d) : Pi.single i (1:ℝ) ∈ S := by
    obtain ⟨z,hz⟩ := q.onto (Pi.single i 1)
    have h' := him (grid z)
    rw [hz] at h'
    have he : grid (Pi.single i 1) = Pi.single i (1:ℝ) := by
      ext j
      by_cases h : j = i <;> simp [grid,h]
    exact he ▸ h'
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i, x i • (Pi.single i 1 : V d) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  exact S.sum_mem fun i _ => S.smul_mem _ (hstd i)

lemma choose_columns (q : QuotientMap n d) :
    ∃ j : Fin d → Fin n, Function.Injective j ∧
      Submodule.span ℝ (Set.range (col q ∘ j)) = ⊤ := by
  have h := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range (col q))
  rw [col_span, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
  obtain ⟨f,hf,hsp,hli⟩ := h
  choose j hj using hf
  have he : col q ∘ j = f := funext hj
  refine ⟨j, fun a b hab => hli.injective ?_, by rw [he,hsp]⟩
  rw [← hj a, ← hj b, hab]

lemma factorial_le_product {j : Fin d → Fin n} (hj : Function.Injective j) :
    (d.factorial : ℝ) ≤ ∏ i, ((j i).val + 1 : ℕ) := by
  let σ := Tuple.sort j
  have hmono : StrictMono (j ∘ σ) :=
    (Tuple.monotone_sort j).strictMono_of_injective (hj.comp σ.injective)
  have hval (k : ℕ) (hk : k < d) : k ≤ ((j ∘ σ) ⟨k,hk⟩).val := by
    induction k with
    | zero => omega
    | succ k ih =>
      have ht := hmono (show (⟨k,by omega⟩ : Fin d) < ⟨k+1,hk⟩ by simp [Fin.lt_def])
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Fin.lt_def.mp ht))
  have hprod : d.factorial ≤ ∏ i, ((j i).val + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial,
      ← Fin.prod_univ_eq_prod_range (fun i => i + 1) d,
      ← Equiv.prod_comp σ (fun i => (j i).val + 1)]
    exact Finset.prod_le_prod' (fun i _ => Nat.add_le_add_right (hval i.val i.isLt) 1)
  exact_mod_cast hprod

def minor (q : QuotientMap n d) (j : Fin d → Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k => col q (j k) i

lemma minor_abs (q : QuotientMap n d) {j : Fin d → Fin n}
    (hsp : Submodule.span ℝ (Set.range (col q ∘ j)) = ⊤) :
    1 ≤ |(minor q j).det| := by
  let M := minor q j
  have htop : LinearMap.range M.toLin' = ⊤ := by
    rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl
  have hne : M.det ≠ 0 := by
    intro h
    have he : LinearMap.det M.toLin' = 0 := by
      rw [← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin', h]
    exact (LinearMap.range_lt_top_of_det_eq_zero he).ne htop
  have hcol (i : Fin d) : ∃ z : Z d, col q (j i) = grid z := by
    obtain ⟨z,hz⟩ := q.integral (Pi.single (j i) 1)
    refine ⟨z,?_⟩
    unfold col
    rw [← hz]
    congr 1
    ext k
    by_cases h : k = j i <;> simp [grid,h]
  choose z hz using hcol
  let N : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i k => z k i
  have hcast : (N.det : ℝ) = M.det := by
    rw [Int.cast_det]
    congr 1
    ext i k
    exact (congrFun (hz k) i).symm
  have hn : N.det ≠ 0 := by
    intro h
    apply hne
    rw [← hcast,h,Int.cast_zero]
  change 1 ≤ |M.det|
  rw [← hcast]
  exact_mod_cast Int.one_le_abs hn

def weightedMap (q : QuotientMap n d) (j : Fin d → Fin n) :=
  Matrix.toLin' (Matrix.of fun i k => (((j k).val + 1 : ℕ):ℝ) * minor q j i k)

lemma weighted_det (q : QuotientMap n d) {j : Fin d → Fin n} (hj : Function.Injective j)
    (hsp : Submodule.span ℝ (Set.range (col q ∘ j)) = ⊤) :
    (d.factorial : ℝ) ≤ |LinearMap.det (weightedMap q j)| := by
  rw [weightedMap, ← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin',
      Matrix.det_mul_row _ (minor q j), abs_mul, abs_of_nonneg (by positivity)]
  have hp := factorial_le_product hj
  push_cast at hp ⊢
  exact hp.trans (le_mul_of_one_le_right (by positivity) (minor_abs q hsp))

end Flatness
