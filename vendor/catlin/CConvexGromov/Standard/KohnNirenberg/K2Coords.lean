import CConvexGromov.Standard.KohnNirenberg.K4Interior
import CConvexGromov.Standard.KohnNirenberg.K3Forms

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The weak `∂̄` equations in coordinates, degrees `0` and `1` (blueprint K2.1(i),(ii))

Bookkeeping for functions (`L2Form n 0`), `(0,1)`-forms (`L2Form n 1`) and `(0,2)`-forms
(`L2Form n 2`).

* Indices: the unique element `default` of `MultiIdx n 0` (instance `instUniqueMultiIdxZero`);
 `k2Idx1Equiv : MultiIdx n 1 ≃ Fin n` (inverse `singleIdx`, from `K4Interior`);
 `k2PairIdx h = {j, k}` for `h : j ≠ k`; `k2Idx2Equiv : MultiIdx n 2 ≃ {p // p.1 < p.2}`.
* Sums: `k2_sum_multiIdx_one`, `k2_sum_multiIdx_two`, `k2_sum_sum_eq_diag_add_lt`.
* Signs: `k2_wedgeSign_single`, `k2_wedgeSign_pair_left`, `k2_wedgeSign_pair_right`.
* Coefficients: `u.ofLp (singleIdx k)` for a 1-form; the antisymmetric matrix `k2Coeff2 ζ j k`
 of a 2-form; inverse constructions `k2Form0`, `k2Form1`, `k2Form2`; norms and inner products;
 `SupportedIn` componentwise.
* `IsDbar` in coordinates: `k2_isDbar_zero_iff`, `k2_isDbar_one_iff`, `k2_isDbar_one_iff_lt`.

Pairings in `IsDbar` are bilinear (no conjugation). Derived signs (from `IsDbar`, `wedgeSign`):
`(∂̄w)_k = ∂̄_k w` and `(∂̄u)_{jk} = ∂̄_j u_k − ∂̄_k u_j`, i.e. weakly
`∫ ζ_{jk} φ = −∫ u_k ∂̄_j φ + ∫ u_j ∂̄_k φ`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

variable {n : ℕ}

/-! ### Indices -/

lemma k2_multiIdx_zero_eq_default (I : MultiIdx n 0) : I = default :=
  Unique.eq_default I

lemma k2_default_multiIdx_zero_val : (default : MultiIdx n 0).1 = ∅ := rfl

@[simp] lemma k2_singleIdx_val (j : Fin n) : (singleIdx j).1 = {j} := rfl

lemma k2_singleIdx_injective : Function.Injective (singleIdx (n := n)) := fun _ _ h =>
  Finset.singleton_injective (congrArg Subtype.val h)

/-- `MultiIdx n 1 ≃ Fin n`: `{j} ↔ j`. -/
def k2Idx1Equiv : MultiIdx n 1 ≃ Fin n where
  toFun I := I.1.min' (Finset.card_pos.mp (by rw [I.2]; exact Nat.one_pos))
  invFun := singleIdx
  left_inv I := by
    rcases I with ⟨s, hs⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
    apply Subtype.ext
    simp [singleIdx]
  right_inv j := by simp [singleIdx]

@[simp] lemma k2Idx1Equiv_symm_apply (j : Fin n) : k2Idx1Equiv.symm j = singleIdx j := rfl

@[simp] lemma k2Idx1Equiv_singleIdx (j : Fin n) : k2Idx1Equiv (singleIdx j) = j :=
  k2Idx1Equiv.apply_symm_apply j

lemma k2_eq_singleIdx (I : MultiIdx n 1) : I = singleIdx (k2Idx1Equiv I) :=
  (k2Idx1Equiv.symm_apply_apply I).symm

/-- Sum over `MultiIdx n 1` as a sum over `Fin n`. -/
lemma k2_sum_multiIdx_one {M : Type*} [AddCommMonoid M] (F : MultiIdx n 1 → M) :
    ∑ I, F I = ∑ j : Fin n, F (singleIdx j) :=
  (Equiv.sum_comp k2Idx1Equiv.symm F).symm

/-- The multi-index `{j, k}` for `j ≠ k`. -/
def k2PairIdx {j k : Fin n} (h : j ≠ k) : MultiIdx n 2 :=
  ⟨{j, k}, Finset.card_pair h⟩

@[simp] lemma k2PairIdx_val {j k : Fin n} (h : j ≠ k) : (k2PairIdx h).1 = {j, k} := rfl

lemma k2PairIdx_comm {j k : Fin n} (h : j ≠ k) : k2PairIdx h.symm = k2PairIdx h :=
  Subtype.ext (Finset.pair_comm k j)

lemma k2_min'_pair {j k : Fin n} (h : j < k) (hne : ({j, k} : Finset (Fin n)).Nonempty) :
    ({j, k} : Finset (Fin n)).min' hne = j := by
  refine le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ fun y hy => ?_)
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact le_rfl
  · rw [Finset.mem_singleton.mp hy]; exact h.le

lemma k2_max'_pair {j k : Fin n} (h : j < k) (hne : ({j, k} : Finset (Fin n)).Nonempty) :
    ({j, k} : Finset (Fin n)).max' hne = k := by
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy => ?_) (Finset.le_max' _ _ (by simp))
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact h.le
  · rw [Finset.mem_singleton.mp hy]

lemma k2_card_pos_of_two (J : MultiIdx n 2) : J.1.Nonempty :=
  Finset.card_pos.mp (by rw [J.2]; exact Nat.two_pos)

/-- `MultiIdx n 2 ≃ {(j, k) : j < k}`: `{j, k} ↔ (min, max)`. -/
def k2Idx2Equiv : MultiIdx n 2 ≃ {p : Fin n × Fin n // p.1 < p.2} where
  toFun J := ⟨(J.1.min' (k2_card_pos_of_two J), J.1.max' (k2_card_pos_of_two J)),
    Finset.min'_lt_max'_of_card _ (by rw [J.2]; exact Nat.one_lt_two)⟩
  invFun p := k2PairIdx p.2.ne
  left_inv J := by
    apply Subtype.ext
    have hlt : J.1.min' (k2_card_pos_of_two J) < J.1.max' (k2_card_pos_of_two J) :=
      Finset.min'_lt_max'_of_card _ (by rw [J.2]; exact Nat.one_lt_two)
    have hsub : ({J.1.min' (k2_card_pos_of_two J), J.1.max' (k2_card_pos_of_two J)} :
        Finset (Fin n)) ⊆ J.1 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.min'_mem _ _
      · rw [Finset.mem_singleton.mp hy]; exact Finset.max'_mem _ _
    change ({J.1.min' (k2_card_pos_of_two J), J.1.max' (k2_card_pos_of_two J)} :
      Finset (Fin n)) = J.1
    exact Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [J.2, Finset.card_pair hlt.ne]))
  right_inv p := by
    rcases p with ⟨⟨j, k⟩, h⟩
    apply Subtype.ext
    simp only [k2PairIdx_val]
    rw [Prod.mk.injEq]
    exact ⟨k2_min'_pair h _, k2_max'_pair h _⟩

@[simp] lemma k2Idx2Equiv_symm_apply (p : {p : Fin n × Fin n // p.1 < p.2}) :
    k2Idx2Equiv.symm p = k2PairIdx p.2.ne := rfl

lemma k2Idx2Equiv_pair {j k : Fin n} (h : j < k) :
    k2Idx2Equiv (k2PairIdx h.ne) = ⟨(j, k), h⟩ :=
  k2Idx2Equiv.apply_symm_apply ⟨(j, k), h⟩

/-- Every `J : MultiIdx n 2` is `{j, k}` with `j < k`. -/
lemma k2_eq_pairIdx (J : MultiIdx n 2) :
    J = k2PairIdx (k2Idx2Equiv J).2.ne :=
  (k2Idx2Equiv.symm_apply_apply J).symm

/-- Sum over `MultiIdx n 2` as a sum over pairs `j < k`. -/
lemma k2_sum_multiIdx_two {M : Type*} [AddCommMonoid M] (F : MultiIdx n 2 → M) :
    ∑ J, F J = ∑ j : Fin n, ∑ k : Fin n, if h : j < k then F (k2PairIdx h.ne) else 0 := by
  rw [← Equiv.sum_comp k2Idx2Equiv.symm F, ← Fintype.sum_prod_type']
  simp only [k2Idx2Equiv_symm_apply]
  rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun p : Fin n × Fin n => p.1 < p.2)
    (fun x _ hx => by by_contra h; exact hx (dite_eq_right_iff.mpr fun h' => absurd h' h))]
  refine Finset.sum_bij' (fun p _ => (p.1 : Fin n × Fin n)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩)
    (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun p _ => ?_)
  rw [dif_pos p.2]

/-- Sum over ordered pairs: diagonal plus the pairs `j < k` taken in both orders. -/
lemma k2_sum_sum_eq_diag_add_lt {M : Type*} [AddCommMonoid M] (S : Fin n → Fin n → M) :
    ∑ j, ∑ k, S j k = ∑ j, S j j + ∑ j, ∑ k, if j < k then S j k + S k j else 0 := by
  have hsplit : ∀ j k, S j k = (if j < k then S j k else 0) + (if j = k then S j k else 0) +
      (if k < j then S j k else 0) := by
    intro j k
    rcases lt_trichotomy j k with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  have h1 : ∑ j, ∑ k, S j k = ∑ j, ∑ k, (if j < k then S j k else 0) +
      ∑ j, ∑ k, (if j = k then S j k else 0) + ∑ j, ∑ k, (if k < j then S j k else 0) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hsplit j k
  have h2 : ∑ j, ∑ k, (if j = k then S j k else 0) = ∑ j, S j j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq]; simp
  have h3 : ∑ j, ∑ k, (if k < j then S j k else 0) = ∑ j, ∑ k, (if j < k then S k j else 0) :=
    Finset.sum_comm
  rw [h1, h2, h3]
  have h4 : ∑ j, ∑ k, (if j < k then S j k + S k j else 0) =
      ∑ j, ∑ k, (if j < k then S j k else 0) + ∑ j, ∑ k, (if j < k then S k j else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [h4]
  abel

/-- For a symmetric family with zero diagonal, the sum over all ordered pairs is twice the sum
over `j < k`. -/
lemma k2_sum_sum_symm_eq_two_mul {R : Type*} [CommRing R] (S : Fin n → Fin n → R)
    (hS : ∀ j k, S k j = S j k) (hdiag : ∀ j, S j j = 0) :
    ∑ j, ∑ k, S j k = 2 * ∑ j, ∑ k, if j < k then S j k else 0 := by
  rw [k2_sum_sum_eq_diag_add_lt, Finset.sum_eq_zero (fun j _ => hdiag j), zero_add,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [hS]; ring
  · ring

/-! ### Signs -/

lemma k2_wedgeSign_single (j : Fin n) : wedgeSign ({j} : Finset (Fin n)) j = 1 := by
  simp [wedgeSign, Finset.filter_singleton]

lemma k2_wedgeSign_pair_left {j k : Fin n} (h : j < k) :
    wedgeSign ({j, k} : Finset (Fin n)) j = 1 := by
  have hf : ({j, k} : Finset (Fin n)).filter (· < j) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl)
    · exact lt_irrefl _
    · exact h.not_gt
  simp [wedgeSign, hf]

lemma k2_wedgeSign_pair_right {j k : Fin n} (h : j < k) :
    wedgeSign ({j, k} : Finset (Fin n)) k = -1 := by
  have hf : ({j, k} : Finset (Fin n)).filter (· < k) = {j} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hi⟩
      · rfl
      · exact absurd hi (lt_irrefl _)
    · rintro rfl
      exact ⟨Or.inl rfl, h⟩
  simp [wedgeSign, hf]

/-! ### The right-hand side of `IsDbar` on one- and two-element multi-indices -/

/-- Rewriting the dependent sum over `J.attach` in `IsDbar` as a sum over `J`. -/
lemma k2_sum_attach_erase {q : ℕ} {M : Type*} [AddCommMonoid M] (J : MultiIdx n (q + 1))
    (G : Fin n → MultiIdx n q → M) :
    ∑ i ∈ J.1.attach, G i.1 (J.erase i.1 i.2) =
      ∑ i ∈ J.1, if hi : i ∈ J.1 then G i (J.erase i hi) else 0 := by
  rw [← Finset.sum_attach J.1 (fun i => if hi : i ∈ J.1 then G i (J.erase i hi) else 0)]
  exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]

lemma k2_erase_single (j : Fin n) (hj : j ∈ (singleIdx j).1) :
    (singleIdx j).erase j hj = default :=
  Unique.eq_default _

lemma k2_erase_pair_left {j k : Fin n} (h : j ≠ k) (hj : j ∈ (k2PairIdx h).1) :
    (k2PairIdx h).erase j hj = singleIdx k := by
  apply Subtype.ext
  simp [MultiIdx.erase, singleIdx, Finset.erase_insert_eq_erase, h]

lemma k2_erase_pair_right {j k : Fin n} (h : j ≠ k) (hk : k ∈ (k2PairIdx h).1) :
    (k2PairIdx h).erase k hk = singleIdx j := by
  apply Subtype.ext
  simp [MultiIdx.erase, singleIdx, Finset.erase_insert_of_ne h]

/-- The right-hand side of `IsDbar` (without its minus sign) for `J = {k}`. -/
lemma k2_dbarSum_single (w : L2Form n 0) (k : Fin n) (φ : Cn n → ℂ) :
    (∑ i ∈ (singleIdx k).1.attach, wedgeSign (singleIdx k).1 i.1 *
      ∫ x, ((w.ofLp ((singleIdx k).erase i.1 i.2) : L2Fn n) : Cn n → ℂ) x *
        dbarPartial i.1 φ x) =
      ∫ x, ((w.ofLp default : L2Fn n) : Cn n → ℂ) x * dbarPartial k φ x := by
  rw [k2_sum_attach_erase (singleIdx k) (fun i K => wedgeSign (singleIdx k).1 i *
    ∫ x, ((w.ofLp K : L2Fn n) : Cn n → ℂ) x * dbarPartial i φ x)]
  change ∑ i ∈ ({k} : Finset (Fin n)), _ = _
  rw [Finset.sum_singleton, dif_pos (show k ∈ (singleIdx k).1 from Finset.mem_singleton_self k),
    k2_erase_single]
  have e : wedgeSign (singleIdx k).1 k = 1 := k2_wedgeSign_single k
  rw [e, one_mul]

/-- The right-hand side of `IsDbar` (without its minus sign) for `J = {j, k}`, `j < k`:
`wedgeSign {j,k} j = 1`, `wedgeSign {j,k} k = -1`, `{j,k} ∖ j = {k}`, `{j,k} ∖ k = {j}`. -/
lemma k2_dbarSum_pair (u : L2Form n 1) {j k : Fin n} (h : j < k) (φ : Cn n → ℂ) :
    (∑ i ∈ (k2PairIdx h.ne).1.attach, wedgeSign (k2PairIdx h.ne).1 i.1 *
      ∫ x, ((u.ofLp ((k2PairIdx h.ne).erase i.1 i.2) : L2Fn n) : Cn n → ℂ) x *
        dbarPartial i.1 φ x) =
      (∫ x, ((u.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * dbarPartial j φ x) -
        (∫ x, ((u.ofLp (singleIdx j) : L2Fn n) : Cn n → ℂ) x * dbarPartial k φ x) := by
  rw [k2_sum_attach_erase (k2PairIdx h.ne) (fun i K => wedgeSign (k2PairIdx h.ne).1 i *
    ∫ x, ((u.ofLp K : L2Fn n) : Cn n → ℂ) x * dbarPartial i φ x)]
  change ∑ i ∈ ({j, k} : Finset (Fin n)), _ = _
  rw [Finset.sum_pair h.ne, dif_pos (show j ∈ (k2PairIdx h.ne).1 by simp),
    dif_pos (show k ∈ (k2PairIdx h.ne).1 by simp), k2_erase_pair_left, k2_erase_pair_right]
  have e1 : wedgeSign (k2PairIdx h.ne).1 j = 1 := k2_wedgeSign_pair_left h
  have e2 : wedgeSign (k2PairIdx h.ne).1 k = -1 := k2_wedgeSign_pair_right h
  rw [e1, e2]
  ring

/-! ### Coefficients -/

/-- A function as a `(0,0)`-form. -/
def k2Form0 (w : L2Fn n) : L2Form n 0 := WithLp.toLp 2 fun _ => w

@[simp] lemma k2Form0_ofLp (w : L2Fn n) (I : MultiIdx n 0) : (k2Form0 w).ofLp I = w := rfl

lemma k2Form0_ofLp_default (w : L2Form n 0) : k2Form0 (w.ofLp default) = w := by
  apply WithLp.ofLp_injective 2
  funext I
  rw [k2_multiIdx_zero_eq_default I]
  rfl

lemma k2_ext_zero {w w' : L2Form n 0} (h : w.ofLp default = w'.ofLp default) : w = w' := by
  rw [← k2Form0_ofLp_default w, ← k2Form0_ofLp_default w', h]

/-- The `(0,1)`-form `∑_k F_k dz̄_k`. -/
def k2Form1 (F : Fin n → L2Fn n) : L2Form n 1 := WithLp.toLp 2 fun I => F (k2Idx1Equiv I)

@[simp] lemma k2Form1_ofLp_single (F : Fin n → L2Fn n) (k : Fin n) :
    (k2Form1 F).ofLp (singleIdx k) = F k := by
  simp [k2Form1]

lemma k2Form1_ofLp_single_eq (u : L2Form n 1) :
    k2Form1 (fun k => u.ofLp (singleIdx k)) = u := by
  apply WithLp.ofLp_injective 2
  funext I
  conv_rhs => rw [k2_eq_singleIdx I]
  rfl

lemma k2_ext_one {u v : L2Form n 1} (h : ∀ k, u.ofLp (singleIdx k) = v.ofLp (singleIdx k)) :
    u = v := by
  rw [← k2Form1_ofLp_single_eq u, ← k2Form1_ofLp_single_eq v]
  simp only [h]

/-- The antisymmetric coefficient matrix of a `(0,2)`-form: `ζ_{jk} = ζ_{{j,k}}` for `j < k`,
`ζ_{jk} = -ζ_{{j,k}}` for `j > k`, `ζ_{jj} = 0`. -/
noncomputable def k2Coeff2 (ζ : L2Form n 2) (j k : Fin n) : L2Fn n :=
  if h : j < k then ζ.ofLp (k2PairIdx h.ne)
  else if h' : k < j then -ζ.ofLp (k2PairIdx h'.ne)
  else 0

lemma k2Coeff2_of_lt (ζ : L2Form n 2) {j k : Fin n} (h : j < k) :
    k2Coeff2 ζ j k = ζ.ofLp (k2PairIdx h.ne) := by
  simp [k2Coeff2, h]

lemma k2Coeff2_of_gt (ζ : L2Form n 2) {j k : Fin n} (h : k < j) :
    k2Coeff2 ζ j k = -ζ.ofLp (k2PairIdx h.ne) := by
  simp [k2Coeff2, h, h.not_gt]

@[simp] lemma k2Coeff2_self (ζ : L2Form n 2) (j : Fin n) : k2Coeff2 ζ j j = 0 := by
  simp [k2Coeff2]

lemma k2Coeff2_swap (ζ : L2Form n 2) (j k : Fin n) : k2Coeff2 ζ k j = -k2Coeff2 ζ j k := by
  rcases lt_trichotomy j k with h | rfl | h
  · rw [k2Coeff2_of_gt ζ h, k2Coeff2_of_lt ζ h]
  · simp
  · rw [k2Coeff2_of_lt ζ h, k2Coeff2_of_gt ζ h, neg_neg]

/-- For `j ≠ k` (in either order), `ζ_{{j,k}} = ζ_{jk}` if `j < k` and `= ζ_{kj}` otherwise. -/
lemma k2_ofLp_pairIdx (ζ : L2Form n 2) {j k : Fin n} (h : j ≠ k) :
    ζ.ofLp (k2PairIdx h) = if j < k then k2Coeff2 ζ j k else k2Coeff2 ζ k j := by
  split_ifs with hjk
  · rw [k2Coeff2_of_lt ζ hjk]
  · have hkj : k < j := lt_of_le_of_ne (not_lt.mp hjk) h.symm
    rw [k2Coeff2_of_lt ζ hkj, k2PairIdx_comm]

@[simp] lemma k2Coeff2_zero (j k : Fin n) : k2Coeff2 (0 : L2Form n 2) j k = 0 := by
  simp [k2Coeff2]

lemma k2Coeff2_add (ζ η : L2Form n 2) (j k : Fin n) :
    k2Coeff2 (ζ + η) j k = k2Coeff2 ζ j k + k2Coeff2 η j k := by
  unfold k2Coeff2
  split_ifs <;> simp [add_comm]

lemma k2Coeff2_neg (ζ : L2Form n 2) (j k : Fin n) :
    k2Coeff2 (-ζ) j k = -k2Coeff2 ζ j k := by
  unfold k2Coeff2
  split_ifs <;> simp

lemma k2Coeff2_sub (ζ η : L2Form n 2) (j k : Fin n) :
    k2Coeff2 (ζ - η) j k = k2Coeff2 ζ j k - k2Coeff2 η j k := by
  rw [sub_eq_add_neg, k2Coeff2_add, k2Coeff2_neg, ← sub_eq_add_neg]

lemma k2Coeff2_smul (c : ℂ) (ζ : L2Form n 2) (j k : Fin n) :
    k2Coeff2 (c • ζ) j k = c • k2Coeff2 ζ j k := by
  unfold k2Coeff2
  split_ifs <;> simp

/-- The `(0,2)`-form with coefficients `ζ_{{j,k}} = Z j k` (`j < k`). Only the entries above the
diagonal are used; for an antisymmetric `Z` its matrix is `Z` (`k2Coeff2_k2Form2`). -/
def k2Form2 (Z : Fin n → Fin n → L2Fn n) : L2Form n 2 :=
  WithLp.toLp 2 fun J => Z (k2Idx2Equiv J).1.1 (k2Idx2Equiv J).1.2

lemma k2Form2_ofLp_pair (Z : Fin n → Fin n → L2Fn n) {j k : Fin n} (h : j < k) :
    (k2Form2 Z).ofLp (k2PairIdx h.ne) = Z j k := by
  simp [k2Form2, k2Idx2Equiv_pair h]

lemma k2Coeff2_k2Form2 (Z : Fin n → Fin n → L2Fn n) (hZ : ∀ j k, Z k j = -Z j k)
    (j k : Fin n) : k2Coeff2 (k2Form2 Z) j k = Z j k := by
  rcases lt_trichotomy j k with h | rfl | h
  · rw [k2Coeff2_of_lt _ h, k2Form2_ofLp_pair Z h]
  · rw [k2Coeff2_self]
    have h2 : (2 : ℂ) • Z j j = 0 := by
      rw [two_smul]; nth_rewrite 1 [hZ j j]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero |>.symm
  · rw [k2Coeff2_of_gt _ h, k2Form2_ofLp_pair Z h, hZ, neg_neg]

lemma k2Form2_k2Coeff2 (ζ : L2Form n 2) : k2Form2 (k2Coeff2 ζ) = ζ := by
  apply WithLp.ofLp_injective 2
  funext J
  change k2Coeff2 ζ (k2Idx2Equiv J).1.1 (k2Idx2Equiv J).1.2 = ζ.ofLp J
  rw [k2Coeff2_of_lt ζ (k2Idx2Equiv J).2, ← k2_eq_pairIdx]

lemma k2_ext_two {ζ η : L2Form n 2} (h : ∀ j k, k2Coeff2 ζ j k = k2Coeff2 η j k) : ζ = η := by
  rw [← k2Form2_k2Coeff2 ζ, ← k2Form2_k2Coeff2 η]
  simp only [funext fun j => funext fun k => h j k]

/-! ### Norms and inner products -/

lemma k2_norm_sq_zero (w : L2Form n 0) : ‖w‖ ^ 2 = ‖w.ofLp default‖ ^ 2 := by
  rw [L2Form.norm_sq_eq_sum, Fintype.sum_unique]

lemma k2_norm_zero (w : L2Form n 0) : ‖w‖ = ‖w.ofLp default‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (k2_norm_sq_zero w)

lemma k2_inner_zero (w w' : L2Form n 0) :
    ⟪w, w'⟫_ℂ = ⟪w.ofLp default, w'.ofLp default⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_unique]

lemma k2_norm_sq_one (u : L2Form n 1) : ‖u‖ ^ 2 = ∑ k, ‖u.ofLp (singleIdx k)‖ ^ 2 := by
  rw [L2Form.norm_sq_eq_sum, k2_sum_multiIdx_one]

lemma k2_inner_one (u v : L2Form n 1) :
    ⟪u, v⟫_ℂ = ∑ k, ⟪u.ofLp (singleIdx k), v.ofLp (singleIdx k)⟫_ℂ := by
  rw [PiLp.inner_apply, k2_sum_multiIdx_one]

/-- `‖ζ‖² = ∑_{j<k} ‖ζ_{jk}‖²`. -/
lemma k2_norm_sq_two_lt (ζ : L2Form n 2) :
    ‖ζ‖ ^ 2 = ∑ j, ∑ k, if j < k then ‖k2Coeff2 ζ j k‖ ^ 2 else 0 := by
  rw [L2Form.norm_sq_eq_sum, k2_sum_multiIdx_two]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [k2Coeff2_of_lt ζ h]
  · rfl

/-- `‖ζ‖² = ½ ∑_{j,k} ‖ζ_{jk}‖²`. -/
lemma k2_norm_sq_two (ζ : L2Form n 2) :
    ‖ζ‖ ^ 2 = (1 / 2 : ℝ) * ∑ j, ∑ k, ‖k2Coeff2 ζ j k‖ ^ 2 := by
  rw [k2_sum_sum_symm_eq_two_mul (fun j k => ‖k2Coeff2 ζ j k‖ ^ 2)
    (fun j k => by
      show ‖k2Coeff2 ζ k j‖ ^ 2 = ‖k2Coeff2 ζ j k‖ ^ 2
      rw [k2Coeff2_swap, norm_neg]) (fun j => by simp),
    k2_norm_sq_two_lt]
  ring

/-- `⟪ζ, η⟫ = ∑_{j<k} ⟪ζ_{jk}, η_{jk}⟫`. -/
lemma k2_inner_two_lt (ζ η : L2Form n 2) :
    ⟪ζ, η⟫_ℂ = ∑ j, ∑ k, if j < k then ⟪k2Coeff2 ζ j k, k2Coeff2 η j k⟫_ℂ else 0 := by
  rw [PiLp.inner_apply, k2_sum_multiIdx_two]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [k2Coeff2_of_lt ζ h, k2Coeff2_of_lt η h]
  · rfl

/-- `⟪ζ, η⟫ = ½ ∑_{j,k} ⟪ζ_{jk}, η_{jk}⟫`. -/
lemma k2_inner_two (ζ η : L2Form n 2) :
    ⟪ζ, η⟫_ℂ = (1 / 2 : ℂ) * ∑ j, ∑ k, ⟪k2Coeff2 ζ j k, k2Coeff2 η j k⟫_ℂ := by
  rw [k2_sum_sum_symm_eq_two_mul (fun j k => ⟪k2Coeff2 ζ j k, k2Coeff2 η j k⟫_ℂ)
    (fun j k => by
      show ⟪k2Coeff2 ζ k j, k2Coeff2 η k j⟫_ℂ = ⟪k2Coeff2 ζ j k, k2Coeff2 η j k⟫_ℂ
      rw [k2Coeff2_swap ζ, k2Coeff2_swap η, inner_neg_left, inner_neg_right, neg_neg])
    (fun j => by simp), k2_inner_two_lt]
  ring

/-! ### `SupportedIn` componentwise -/

lemma k2_supportedIn_zero_iff (D : Set (Cn n)) (w : L2Form n 0) :
    SupportedIn D w ↔
      ((w.ofLp default : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ] 0 := by
  constructor
  · intro h; exact h default
  · intro h I; rw [k2_multiIdx_zero_eq_default I]; exact h

lemma k2_supportedIn_one_iff (D : Set (Cn n)) (u : L2Form n 1) :
    SupportedIn D u ↔
      ∀ k, ((u.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ] 0 := by
  constructor
  · intro h k; exact h _
  · intro h I; rw [k2_eq_singleIdx I]; exact h _

lemma k2_coeFn_neg_ae_zero {D : Set (Cn n)} {f : L2Fn n}
    (hf : (f : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ] 0) :
    ((-f : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ] 0 := by
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_neg f), hf] with x hx hfx
  rw [hx, Pi.neg_apply, hfx, Pi.zero_apply, neg_zero]

lemma k2_supportedIn_two_iff (D : Set (Cn n)) (ζ : L2Form n 2) :
    SupportedIn D ζ ↔
      ∀ j k, ((k2Coeff2 ζ j k : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ] 0 := by
  constructor
  · intro h j k
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · rw [k2Coeff2_of_lt ζ hjk]; exact h _
    · rw [k2Coeff2_self]; exact ae_restrict_of_ae l2Fn_coeFn_zero
    · rw [k2Coeff2_of_gt ζ hjk]; exact k2_coeFn_neg_ae_zero (h _)
  · intro h J
    rw [k2_eq_pairIdx J, ← k2Coeff2_of_lt ζ (k2Idx2Equiv J).2]
    exact h _ _

/-! ### `IsDbar` in coordinates -/

lemma k2_integral_neg_mul (f : L2Fn n) (φ : Cn n → ℂ) :
    (∫ x, ((-f : L2Fn n) : Cn n → ℂ) x * φ x) = -∫ x, (f : Cn n → ℂ) x * φ x := by
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg f] with x hx
  rw [hx, Pi.neg_apply, neg_mul]

/-- **K2.1(i)**: `∂̄w = F` for a function `w` iff `F` vanishes off `D` and
`∫ F_k φ = −∫ w ∂φ/∂z̄_k` for all `k` and all test functions `φ` on `D`. -/
theorem k2_isDbar_zero_iff {D : Set (Cn n)} {w : L2Form n 0} {F : L2Form n 1} :
    IsDbar D w F ↔ SupportedIn D F ∧ ∀ (k : Fin n) (φ : Cn n → ℂ), IsTestFn D φ →
      (∫ x, ((F.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * φ x) =
        -∫ x, ((w.ofLp default : L2Fn n) : Cn n → ℂ) x * dbarPartial k φ x := by
  constructor
  · intro h
    exact ⟨h.1, fun k φ hφ => IsDbar.integral_single h k hφ⟩
  · rintro ⟨hF, h⟩
    refine ⟨hF, fun J φ hφ => ?_⟩
    rw [k2_eq_singleIdx J, k2_dbarSum_single]
    exact h _ φ hφ

/-- **K2.1(ii)**, for `j < k` only: `∂̄u = ζ` for a `(0,1)`-form `u` iff `ζ` vanishes off `D` and
`∫ ζ_{{j,k}} φ = −∫ u_k ∂φ/∂z̄_j + ∫ u_j ∂φ/∂z̄_k` for all `j < k` and all test functions `φ`. -/
theorem k2_isDbar_one_iff_lt {D : Set (Cn n)} {u : L2Form n 1} {ζ : L2Form n 2} :
    IsDbar D u ζ ↔ SupportedIn D ζ ∧ ∀ (j k : Fin n) (h : j < k) (φ : Cn n → ℂ), IsTestFn D φ →
      (∫ x, ((ζ.ofLp (k2PairIdx h.ne) : L2Fn n) : Cn n → ℂ) x * φ x) =
        -(∫ x, ((u.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * dbarPartial j φ x) +
          (∫ x, ((u.ofLp (singleIdx j) : L2Fn n) : Cn n → ℂ) x * dbarPartial k φ x) := by
  constructor
  · intro hd
    refine ⟨hd.1, fun j k h φ hφ => ?_⟩
    rw [hd.2 (k2PairIdx h.ne) φ hφ, k2_dbarSum_pair u h φ]
    ring
  · rintro ⟨hζ, h⟩
    refine ⟨hζ, fun J φ hφ => ?_⟩
    have hJ := k2_eq_pairIdx J
    have key := h _ _ (k2Idx2Equiv J).2 φ hφ
    rw [← hJ] at key
    rw [key]
    conv_rhs => rw [hJ]
    rw [k2_dbarSum_pair u (k2Idx2Equiv J).2 φ]
    ring

/-- **K2.1(ii)**, matrix form: `∂̄u = ζ` iff `ζ` vanishes off `D` and, for ALL `j, k` and all
test functions `φ` on `D`, `∫ ζ_{jk} φ = −∫ u_k ∂φ/∂z̄_j + ∫ u_j ∂φ/∂z̄_k`, i.e.
`(∂̄u)_{jk} = ∂u_k/∂z̄_j − ∂u_j/∂z̄_k` weakly. -/
theorem k2_isDbar_one_iff {D : Set (Cn n)} {u : L2Form n 1} {ζ : L2Form n 2} :
    IsDbar D u ζ ↔ SupportedIn D ζ ∧ ∀ (j k : Fin n) (φ : Cn n → ℂ), IsTestFn D φ →
      (∫ x, ((k2Coeff2 ζ j k : L2Fn n) : Cn n → ℂ) x * φ x) =
        -(∫ x, ((u.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * dbarPartial j φ x) +
          (∫ x, ((u.ofLp (singleIdx j) : L2Fn n) : Cn n → ℂ) x * dbarPartial k φ x) := by
  rw [k2_isDbar_one_iff_lt]
  constructor
  · rintro ⟨hζ, h⟩
    refine ⟨hζ, fun j k φ hφ => ?_⟩
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · rw [k2Coeff2_of_lt ζ hjk]; exact h j k hjk φ hφ
    · rw [k2Coeff2_self, integral_zero_l2Fn_mul]; ring
    · rw [k2Coeff2_of_gt ζ hjk, k2_integral_neg_mul, h k j hjk φ hφ]; ring
  · rintro ⟨hζ, h⟩
    refine ⟨hζ, fun j k hjk φ hφ => ?_⟩
    rw [← k2Coeff2_of_lt ζ hjk]
    exact h j k φ hφ

end CConvexGromov.Standard.KohnNirenberg
