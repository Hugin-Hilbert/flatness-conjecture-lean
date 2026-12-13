import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Foundations.API.Psh

/-!
# Clifford relations for wedge and contraction of pointwise forms (Part A of the plan `mkh`)

`extMul k` is the wedge `e_k` with `dz̄_k` and `formCoeffExt · j` is the contraction `ι_j`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov

variable {n m : ℕ}

lemma wedgeSign_mul_self (J : Finset (Fin n)) (j : Fin n) : wedgeSign J j * wedgeSign J j = 1 := by
  unfold wedgeSign
  rw [← pow_add, ← two_mul, pow_mul]
  simp

lemma star_wedgeSign (J : Finset (Fin n)) (j : Fin n) : star (wedgeSign J j) = wedgeSign J j := by
  unfold wedgeSign
  simp

lemma wedgeSign_insert_self (J : Finset (Fin n)) (j : Fin n) :
    wedgeSign (insert j J) j = wedgeSign J j := by
  unfold wedgeSign
  rw [Finset.filter_insert, if_neg (lt_irrefl j)]

lemma wedgeSign_insert_of_lt {J : Finset (Fin n)} {j k : Fin n} (hj : j ∉ J) (hjk : j < k) :
    wedgeSign (insert j J) k = -wedgeSign J k := by
  unfold wedgeSign
  rw [Finset.filter_insert, if_pos hjk, Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
  ring

lemma wedgeSign_insert_of_not_lt {J : Finset (Fin n)} {j k : Fin n} (hjk : ¬ j < k) :
    wedgeSign (insert j J) k = wedgeSign J k := by
  unfold wedgeSign
  rw [Finset.filter_insert, if_neg hjk]

lemma wedgeSign_erase_self (J : Finset (Fin n)) (j : Fin n) :
    wedgeSign (J.erase j) j = wedgeSign J j := by
  by_cases hj : j ∈ J
  · conv_rhs => rw [← Finset.insert_erase hj]
    rw [wedgeSign_insert_self]
  · rw [Finset.erase_eq_of_notMem hj]

lemma wedgeSign_erase_of_lt {J : Finset (Fin n)} {j k : Fin n} (hk : k ∈ J) (hkj : k < j) :
    wedgeSign (J.erase k) j = -wedgeSign J j := by
  have h := wedgeSign_insert_of_lt (J := J.erase k) (j := k) (k := j) (Finset.notMem_erase k J) hkj
  rw [Finset.insert_erase hk] at h
  rw [h, neg_neg]

lemma wedgeSign_erase_of_not_lt {J : Finset (Fin n)} {j k : Fin n} (hkj : ¬ k < j) :
    wedgeSign (J.erase k) j = wedgeSign J j := by
  by_cases hk : k ∈ J
  · conv_rhs => rw [← Finset.insert_erase hk]
    rw [wedgeSign_insert_of_not_lt hkj]
  · rw [Finset.erase_eq_of_notMem hk]

lemma extMul_of_mem (k : Fin n) (α : MultiIdx n m → ℂ) {J : MultiIdx n (m + 1)} (h : k ∈ J.1) :
    extMul k α J = wedgeSign J.1 k * α (J.erase k h) := by
  simp [extMul, h]

lemma extMul_of_notMem (k : Fin n) (α : MultiIdx n m → ℂ) {J : MultiIdx n (m + 1)}
    (h : k ∉ J.1) : extMul k α J = 0 := by
  simp [extMul, h]

/-- The equivalence `J ↦ J ∖ {k}` between the index sets containing `k` and those not
containing `k`. -/
def eraseEquiv (k : Fin n) (m : ℕ) :
    {J : MultiIdx n (m + 1) // k ∈ J.1} ≃ {K : MultiIdx n m // k ∉ K.1} where
  toFun J := ⟨J.1.erase k J.2, Finset.notMem_erase k J.1.1⟩
  invFun K := ⟨⟨insert k K.1.1, by rw [Finset.card_insert_of_notMem K.2, K.1.2]⟩,
    Finset.mem_insert_self k K.1.1⟩
  left_inv := by
    rintro ⟨⟨J, hJ⟩, h⟩
    ext : 2
    simp [MultiIdx.erase, Finset.insert_erase h]
  right_inv := by
    rintro ⟨⟨K, hK⟩, h⟩
    ext : 2
    simp [MultiIdx.erase, Finset.erase_insert h]

/-- Clifford relation (i): `⟨e_k α, β⟩ = ⟨α, ι_k β⟩`. -/
theorem sum_extMul_mul_star (k : Fin n) (α : MultiIdx n m → ℂ) (β : MultiIdx n (m + 1) → ℂ) :
    ∑ J, extMul k α J * star (β J) = ∑ K, α K * star (formCoeffExt β k K) := by
  have hL := Fintype.sum_subtype_add_sum_subtype (fun J : MultiIdx n (m + 1) => k ∈ J.1)
    (fun J => extMul k α J * star (β J))
  have hL0 : (∑ J : {J : MultiIdx n (m + 1) // ¬ k ∈ J.1}, extMul k α J.1 * star (β J.1)) = 0 :=
    Finset.sum_eq_zero fun J _ => by rw [extMul_of_notMem k α J.2, zero_mul]
  have hR := Fintype.sum_subtype_add_sum_subtype (fun K : MultiIdx n m => k ∉ K.1)
    (fun K => α K * star (formCoeffExt β k K))
  have hR0 : (∑ K : {K : MultiIdx n m // ¬ k ∉ K.1}, α K.1 * star (formCoeffExt β k K.1)) = 0 :=
    Finset.sum_eq_zero fun K _ => by
      rw [formCoeffExt_of_mem β (not_not.mp K.2), star_zero, mul_zero]
  rw [← hL, hL0, add_zero, ← hR, hR0, add_zero,
    ← (eraseEquiv k m).sum_comp (fun K => α K.1 * star (formCoeffExt β k K.1))]
  refine Finset.sum_congr rfl fun J _ => ?_
  obtain ⟨⟨J, hJ⟩, h⟩ := J
  have hn : k ∉ (MultiIdx.erase ⟨J, hJ⟩ k h).1 := Finset.notMem_erase k J
  have hβ : β ⟨insert k (MultiIdx.erase ⟨J, hJ⟩ k h).1,
      by rw [Finset.card_insert_of_notMem hn, (MultiIdx.erase ⟨J, hJ⟩ k h).2]⟩ = β ⟨J, hJ⟩ :=
    congrArg β (Subtype.ext (Finset.insert_erase h))
  show extMul k α ⟨J, hJ⟩ * star (β ⟨J, hJ⟩) =
    α (MultiIdx.erase ⟨J, hJ⟩ k h) * star (formCoeffExt β k (MultiIdx.erase ⟨J, hJ⟩ k h))
  rw [extMul_of_mem k α h, formCoeffExt_of_notMem β hn, hβ, star_mul', star_wedgeSign]
  show wedgeSign J k * α (MultiIdx.erase ⟨J, hJ⟩ k h) * star (β ⟨J, hJ⟩) =
    α (MultiIdx.erase ⟨J, hJ⟩ k h) * (wedgeSign (J.erase k) k * star (β ⟨J, hJ⟩))
  rw [wedgeSign_erase_self]
  ring

/-- Clifford relation (ii): `ι_j e_k η + e_k ι_j η = δ_{jk} η`. -/
theorem formCoeffExt_extMul_add (j k : Fin n) (η : MultiIdx n (m + 1) → ℂ)
    (I : MultiIdx n (m + 1)) :
    formCoeffExt (extMul k η) j I + extMul k (formCoeffExt η j) I = if j = k then η I else 0 := by
  obtain ⟨I, hI⟩ := I
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl]
    by_cases hj : j ∈ I
    · have h1 : formCoeffExt (extMul j η) j ⟨I, hI⟩ = 0 := formCoeffExt_of_mem _ hj
      have hn : j ∉ (MultiIdx.erase ⟨I, hI⟩ j hj).1 := Finset.notMem_erase j I
      have hη : η ⟨insert j (MultiIdx.erase ⟨I, hI⟩ j hj).1,
          by rw [Finset.card_insert_of_notMem hn, (MultiIdx.erase ⟨I, hI⟩ j hj).2]⟩ = η ⟨I, hI⟩ :=
        congrArg η (Subtype.ext (Finset.insert_erase hj))
      rw [h1, zero_add, extMul_of_mem j _ (J := ⟨I, hI⟩) hj, formCoeffExt_of_notMem η hn, hη]
      show wedgeSign I j * (wedgeSign (I.erase j) j * η ⟨I, hI⟩) = η ⟨I, hI⟩
      rw [wedgeSign_erase_self, ← mul_assoc, wedgeSign_mul_self, one_mul]
    · have h2 : extMul j (formCoeffExt η j) ⟨I, hI⟩ = 0 := extMul_of_notMem _ _ hj
      have hm : j ∈ (⟨insert j I, by rw [Finset.card_insert_of_notMem hj, hI]⟩ :
          MultiIdx n (m + 1 + 1)).1 := Finset.mem_insert_self j I
      have hη : η (MultiIdx.erase ⟨insert j I, by rw [Finset.card_insert_of_notMem hj, hI]⟩ j hm) =
          η ⟨I, hI⟩ := congrArg η (Subtype.ext (Finset.erase_insert hj))
      rw [h2, add_zero, formCoeffExt_of_notMem _ (K := ⟨I, hI⟩) hj, extMul_of_mem j η hm, hη]
      show wedgeSign I j * (wedgeSign (insert j I) j * η ⟨I, hI⟩) = η ⟨I, hI⟩
      rw [wedgeSign_insert_self, ← mul_assoc, wedgeSign_mul_self, one_mul]
  · rw [if_neg hjk]
    by_cases hj : j ∈ I
    · have h1 : formCoeffExt (extMul k η) j ⟨I, hI⟩ = 0 := formCoeffExt_of_mem _ hj
      rw [h1, zero_add]
      by_cases hk : k ∈ I
      · have hm : j ∈ (MultiIdx.erase ⟨I, hI⟩ k hk).1 := Finset.mem_erase.mpr ⟨hjk, hj⟩
        rw [extMul_of_mem k _ (J := ⟨I, hI⟩) hk, formCoeffExt_of_mem η hm, mul_zero]
      · exact extMul_of_notMem _ _ hk
    · by_cases hk : k ∈ I
      · have hm : k ∈ (⟨insert j I, by rw [Finset.card_insert_of_notMem hj, hI]⟩ :
            MultiIdx n (m + 1 + 1)).1 := Finset.mem_insert_of_mem hk
        have hn : j ∉ (MultiIdx.erase ⟨I, hI⟩ k hk).1 := fun h => hj (Finset.mem_of_mem_erase h)
        have hη : η (MultiIdx.erase ⟨insert j I, by rw [Finset.card_insert_of_notMem hj, hI]⟩ k hm) =
            η ⟨insert j (MultiIdx.erase ⟨I, hI⟩ k hk).1,
              by rw [Finset.card_insert_of_notMem hn, (MultiIdx.erase ⟨I, hI⟩ k hk).2]⟩ :=
          congrArg η (Subtype.ext (Finset.erase_insert_of_ne hjk))
        rw [formCoeffExt_of_notMem _ (K := ⟨I, hI⟩) hj, extMul_of_mem k η hm,
          extMul_of_mem k _ (J := ⟨I, hI⟩) hk, formCoeffExt_of_notMem η hn, hη]
        show wedgeSign I j * (wedgeSign (insert j I) k * _) +
          wedgeSign I k * (wedgeSign (I.erase k) j * _) = 0
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · rw [wedgeSign_insert_of_lt hj hlt, wedgeSign_erase_of_not_lt (not_lt.mpr hlt.le)]
          ring
        · rw [wedgeSign_insert_of_not_lt (not_lt.mpr hgt.le), wedgeSign_erase_of_lt hk hgt]
          ring
      · have hm : k ∉ (⟨insert j I, by rw [Finset.card_insert_of_notMem hj, hI]⟩ :
            MultiIdx n (m + 1 + 1)).1 := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hjk h.symm, hk⟩
        have h2 : extMul k (formCoeffExt η j) ⟨I, hI⟩ = 0 := extMul_of_notMem _ _ hk
        rw [h2, add_zero, formCoeffExt_of_notMem _ (K := ⟨I, hI⟩) hj, extMul_of_notMem k η hm,
          mul_zero]

/-- Clifford relation (iii): `⟨e_j A, e_k B⟩ = δ_{jk} ⟨A, B⟩ - ⟨ι_k A, ι_j B⟩`. -/
theorem sum_extMul_mul_star_extMul (j k : Fin n) (A B : MultiIdx n (m + 1) → ℂ) :
    ∑ J, extMul j A J * star (extMul k B J) =
      (if j = k then ∑ I, A I * star (B I) else 0) -
        ∑ K, formCoeffExt A k K * star (formCoeffExt B j K) := by
  have h1 : ∑ J, extMul j A J * star (extMul k B J) =
      ∑ I, formCoeffExt (extMul j A) k I * star (B I) := by
    have h := congrArg star (sum_extMul_mul_star k B (extMul j A))
    rw [star_sum, star_sum] at h
    simpa [star_mul', mul_comm] using h
  have h2 : ∀ I, formCoeffExt (extMul j A) k I =
      (if k = j then A I else 0) - extMul j (formCoeffExt A k) I := fun I =>
    eq_sub_of_add_eq (formCoeffExt_extMul_add k j A I)
  rw [h1]
  simp only [h2, sub_mul, Finset.sum_sub_distrib]
  rw [sum_extMul_mul_star j (formCoeffExt A k) B]
  congr 1
  by_cases hjk : j = k
  · subst hjk
    simp
  · have hkj : ¬ k = j := fun h => hjk h.symm
    simp [hjk, hkj]

end CConvexGromov.Standard.Mkh
