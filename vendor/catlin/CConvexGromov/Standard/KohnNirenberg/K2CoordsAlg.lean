import CConvexGromov.Standard.KohnNirenberg.K2Coords

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Pointwise algebra of vectors and antisymmetric matrices in `ℂⁿ` (blueprint K2.11)

All products are bilinear (no conjugation) unless a `starRingEnd ℂ` is written.

* `k2Wedge a y j k = a_j y_k − a_k y_j` (`(a ∧ y)_{jk}`), `k2Contr a Θ k = ∑_j a_j Θ_{jk}`
 (`(a ⌟ Θ)_k`).
* K2.11(i) `k2Contr_wedge`: `a ⌟ (b ∧ y) = (a·b) y − (a·y) b`; Hermitian variant
 `k2Contr_wedge_conj`: `c ⌟ (c̄ ∧ γ) = |c|² γ − (c·γ) c̄`, and `= |c|² γ` if `c·γ = 0`.
* K2.11(ii) `k2_dot_contr_self`: `a·(a ⌟ Θ) = 0` for antisymmetric `Θ`.
* K2.11(iii) `k2_pairing_wedge_lt` / `k2_pairing_wedge_half`:
 `∑_{j<k} (a ∧ y)_{jk} Θ_{jk} = ½ ∑_{j,k} (a ∧ y)_{jk} Θ_{jk} = y·(a ⌟ Θ)`.
* K2.11(iv) (data `c`, `|c|² = ∑ c_j c̄_j`, `N z = c (c̄·z)/|c|²`, `N̄ y = c̄ (c·y)/|c|²`):
 `c̄·β = 1`, `c·b = 1`, `N c = c`, `c̄·(z − N z) = 0`, `c·(y − N̄ y) = 0`, `N` Hermitian,
 `Nᵗ = N̄`, `N² = N`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open scoped ComplexConjugate

variable {n : ℕ}

/-- The wedge `(a ∧ y)_{jk} = a_j y_k − a_k y_j`. -/
def k2Wedge (a y : Fin n → ℂ) (j k : Fin n) : ℂ := a j * y k - a k * y j

/-- The bilinear contraction `(a ⌟ Θ)_k = ∑_j a_j Θ_{jk}`. -/
def k2Contr (a : Fin n → ℂ) (Θ : Fin n → Fin n → ℂ) (k : Fin n) : ℂ := ∑ j, a j * Θ j k

lemma k2Wedge_swap (a y : Fin n → ℂ) (j k : Fin n) : k2Wedge a y k j = -k2Wedge a y j k := by
  simp only [k2Wedge]; ring

@[simp] lemma k2Wedge_self (a y : Fin n → ℂ) (j : Fin n) : k2Wedge a y j j = 0 := by
  simp only [k2Wedge]; ring

lemma k2Wedge_comm (a y : Fin n → ℂ) (j k : Fin n) : k2Wedge y a j k = -k2Wedge a y j k := by
  simp only [k2Wedge]; ring

/-- **K2.11(i)**: `a ⌟ (b ∧ y) = (a·b) y − (a·y) b`. -/
lemma k2Contr_wedge (a b y : Fin n → ℂ) (k : Fin n) :
    k2Contr a (k2Wedge b y) k = (∑ j, a j * b j) * y k - (∑ j, a j * y j) * b k := by
  simp only [k2Contr, k2Wedge, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **K2.11(i)**, Hermitian variant: `c ⌟ (c̄ ∧ γ) = (c·c̄) γ − (c·γ) c̄`. -/
lemma k2Contr_wedge_conj (c γ : Fin n → ℂ) (k : Fin n) :
    k2Contr c (k2Wedge (fun j => conj (c j)) γ) k =
      (∑ j, c j * conj (c j)) * γ k - (∑ j, c j * γ j) * conj (c k) :=
  k2Contr_wedge c _ γ k

/-- `c·c̄ = |c|² = ∑_j ‖c_j‖²`. -/
lemma k2_sum_mul_conj (c : Fin n → ℂ) :
    (∑ j, c j * conj (c j)) = ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun j _ => Complex.mul_conj' (c j)

lemma k2_sum_mul_conj_ne_zero {c : Fin n → ℂ} (hc : c ≠ 0) : (∑ j, c j * conj (c j)) ≠ 0 := by
  rw [k2_sum_mul_conj, Complex.ofReal_ne_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
  refine ne_of_gt (lt_of_lt_of_le (by positivity : 0 < ‖c j‖ ^ 2) ?_)
  exact Finset.single_le_sum (f := fun j => ‖c j‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ j)

/-- **K2.11(i)** as used in K2.14(b): if `c·γ = 0` then `c ⌟ (c̄ ∧ γ) = |c|² γ`. -/
lemma k2Contr_wedge_conj_of_dot_eq_zero (c γ : Fin n → ℂ) (hcγ : ∑ j, c j * γ j = 0)
    (k : Fin n) :
    k2Contr c (k2Wedge (fun j => conj (c j)) γ) k = (∑ j, c j * conj (c j)) * γ k := by
  rw [k2Contr_wedge_conj, hcγ, zero_mul, sub_zero]

/-- **K2.11(ii)**: `a·(a ⌟ Θ) = ∑_{j,k} a_j a_k Θ_{jk} = 0` for antisymmetric `Θ`. -/
lemma k2_dot_contr_self (a : Fin n → ℂ) (Θ : Fin n → Fin n → ℂ)
    (hΘ : ∀ j k, Θ k j = -Θ j k) : ∑ k, a k * k2Contr a Θ k = 0 := by
  have hX : ∑ k, a k * k2Contr a Θ k = ∑ k, ∑ j, a k * a j * Θ j k := by
    simp only [k2Contr, Finset.mul_sum, mul_assoc]
  have hY : ∑ k, ∑ j, a k * a j * Θ j k = -∑ k, ∑ j, a k * a j * Θ j k := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hΘ y x]
    ring
  rw [hX]
  linear_combination (1 / 2 : ℂ) * hY

/-- The full double sum in K2.11(iii): `∑_{j,k} (a ∧ y)_{jk} Θ_{jk} = 2 y·(a ⌟ Θ)`. -/
lemma k2_pairing_wedge_full (a y : Fin n → ℂ) (Θ : Fin n → Fin n → ℂ)
    (hΘ : ∀ j k, Θ k j = -Θ j k) :
    ∑ j, ∑ k, k2Wedge a y j k * Θ j k = 2 * ∑ k, y k * k2Contr a Θ k := by
  have h1 : ∑ j, ∑ k, k2Wedge a y j k * Θ j k =
      ∑ j, ∑ k, a j * y k * Θ j k - ∑ j, ∑ k, a k * y j * Θ j k := by
    simp only [k2Wedge, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ j, ∑ k, a k * y j * Θ j k = -∑ j, ∑ k, a j * y k * Θ j k := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hΘ x z]
    ring
  have h3 : ∑ j, ∑ k, a j * y k * Θ j k = ∑ k, y k * k2Contr a Θ k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [k2Contr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3]
  ring

/-- **K2.11(iii)**: `∑_{j<k} (a ∧ y)_{jk} Θ_{jk} = y·(a ⌟ Θ)` for antisymmetric `Θ`. -/
lemma k2_pairing_wedge_lt (a y : Fin n → ℂ) (Θ : Fin n → Fin n → ℂ)
    (hΘ : ∀ j k, Θ k j = -Θ j k) :
    (∑ j, ∑ k, if j < k then k2Wedge a y j k * Θ j k else 0) = ∑ k, y k * k2Contr a Θ k := by
  have hsym := k2_sum_sum_symm_eq_two_mul (fun j k => k2Wedge a y j k * Θ j k)
    (fun j k => by
      show k2Wedge a y k j * Θ k j = k2Wedge a y j k * Θ j k
      rw [k2Wedge_swap, hΘ]; ring)
    (fun j => by simp)
  have hfull := k2_pairing_wedge_full a y Θ hΘ
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have := hsym.symm.trans hfull
  exact mul_left_cancel₀ h2 this

/-- **K2.11(iii)**, half-sum form: `½ ∑_{j,k} (a ∧ y)_{jk} Θ_{jk} = y·(a ⌟ Θ)`. -/
lemma k2_pairing_wedge_half (a y : Fin n → ℂ) (Θ : Fin n → Fin n → ℂ)
    (hΘ : ∀ j k, Θ k j = -Θ j k) :
    (1 / 2 : ℂ) * ∑ j, ∑ k, k2Wedge a y j k * Θ j k = ∑ k, y k * k2Contr a Θ k := by
  rw [k2_pairing_wedge_full a y Θ hΘ]
  ring

/-! ### K2.11(iv): the projection `N` -/

/-- `|c|² = ∑_j c_j c̄_j` as a complex number. -/
noncomputable def k2NormSq (c : Fin n → ℂ) : ℂ := ∑ j, c j * conj (c j)

/-- `(N z)_i = c_i (c̄·z)/|c|²`. -/
noncomputable def k2ProjN (c z : Fin n → ℂ) (i : Fin n) : ℂ :=
  c i * (∑ j, conj (c j) * z j) / k2NormSq c

/-- `(N̄ y)_i = c̄_i (c·y)/|c|²`. -/
noncomputable def k2ProjNbar (c y : Fin n → ℂ) (i : Fin n) : ℂ :=
  conj (c i) * (∑ j, c j * y j) / k2NormSq c

lemma k2NormSq_eq (c : Fin n → ℂ) : k2NormSq c = ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) :=
  k2_sum_mul_conj c

lemma k2NormSq_ne_zero {c : Fin n → ℂ} (hc : c ≠ 0) : k2NormSq c ≠ 0 :=
  k2_sum_mul_conj_ne_zero hc

lemma k2_sum_conj_mul (c : Fin n → ℂ) : (∑ j, conj (c j) * c j) = k2NormSq c :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `c^*·β = 1` with `β = c/|c|²`. -/
lemma k2_conj_dot_beta {c : Fin n → ℂ} (hc : k2NormSq c ≠ 0) :
    ∑ k, conj (c k) * (c k / k2NormSq c) = 1 := by
  simp only [mul_div_assoc', ← Finset.sum_div, k2_sum_conj_mul]
  exact div_self hc

/-- `c·b = 1` with `b = c̄/|c|²`. -/
lemma k2_dot_b {c : Fin n → ℂ} (hc : k2NormSq c ≠ 0) :
    ∑ k, c k * (conj (c k) / k2NormSq c) = 1 := by
  simp only [mul_div_assoc', ← Finset.sum_div]
  exact div_self hc

/-- `N c = c`, i.e. `(I − N) c = 0`. -/
lemma k2ProjN_self {c : Fin n → ℂ} (hc : k2NormSq c ≠ 0) : k2ProjN c c = c := by
  funext i
  simp only [k2ProjN, k2_sum_conj_mul]
  field_simp

/-- `c^*·((I − N) z) = 0`. -/
lemma k2_conj_dot_sub_projN {c : Fin n → ℂ} (hc : k2NormSq c ≠ 0) (z : Fin n → ℂ) :
    ∑ i, conj (c i) * (z i - k2ProjN c z i) = 0 := by
  have h : ∑ i, conj (c i) * k2ProjN c z i =
      (∑ i, conj (c i) * c i) * (∑ j, conj (c j) * z j) / k2NormSq c := by
    rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [k2ProjN]; ring
  simp only [mul_sub, Finset.sum_sub_distrib, h, k2_sum_conj_mul]
  field_simp
  ring

/-- `c·((I − N̄) y) = 0`. -/
lemma k2_dot_sub_projNbar {c : Fin n → ℂ} (hc : k2NormSq c ≠ 0) (y : Fin n → ℂ) :
    ∑ i, c i * (y i - k2ProjNbar c y i) = 0 := by
  have h : ∑ i, c i * k2ProjNbar c y i =
      (∑ i, c i * conj (c i)) * (∑ j, c j * y j) / k2NormSq c := by
    rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [k2ProjNbar]; ring
  simp only [mul_sub, Finset.sum_sub_distrib, h]
  change (∑ i, c i * y i) - k2NormSq c * (∑ j, c j * y j) / k2NormSq c = 0
  field_simp
  ring

/-- `N` is Hermitian: `z^*·(N w) = (N z)^*·w`. -/
lemma k2ProjN_hermitian (c z w : Fin n → ℂ) :
    ∑ i, conj (z i) * k2ProjN c w i = ∑ i, conj (k2ProjN c z i) * w i := by
  have hs : conj (k2NormSq c) = k2NormSq c := by
    simp only [k2NormSq, map_sum, map_mul, Complex.conj_conj]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hL : ∑ i, conj (z i) * k2ProjN c w i =
      (∑ i, c i * conj (z i)) * (∑ j, conj (c j) * w j) / k2NormSq c := by
    rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [k2ProjN]; ring
  have hR : ∑ i, conj (k2ProjN c z i) * w i =
      (∑ i, conj (c i) * w i) * (∑ j, c j * conj (z j)) / k2NormSq c := by
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [k2ProjN, map_div₀, map_mul, map_sum, Complex.conj_conj, hs]
    ring
  rw [hL, hR]
  ring

/-- `Nᵗ = N̄`: `y·(N z) = (N̄ y)·z`. -/
lemma k2ProjN_transpose (c y z : Fin n → ℂ) :
    ∑ i, y i * k2ProjN c z i = ∑ i, k2ProjNbar c y i * z i := by
  have hL : ∑ i, y i * k2ProjN c z i =
      (∑ i, c i * y i) * (∑ j, conj (c j) * z j) / k2NormSq c := by
    rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [k2ProjN]; ring
  have hR : ∑ i, k2ProjNbar c y i * z i =
      (∑ i, conj (c i) * z i) * (∑ j, c j * y j) / k2NormSq c := by
    rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [k2ProjNbar]; ring
  rw [hL, hR]
  ring

/-- `N² = N`. -/
lemma k2ProjN_idem {c : Fin n → ℂ} (hc : k2NormSq c ≠ 0) (z : Fin n → ℂ) :
    k2ProjN c (k2ProjN c z) = k2ProjN c z := by
  have h : ∑ j, conj (c j) * k2ProjN c z j = ∑ j, conj (c j) * z j := by
    have := k2_conj_dot_sub_projN hc z
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at this
    exact this.symm
  funext i
  simp only [k2ProjN] at h ⊢
  rw [h]

end CConvexGromov.Standard.KohnNirenberg
