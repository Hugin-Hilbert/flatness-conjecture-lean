import Flatness.Layers

/-! Proposition 5, dimension of the actual Taylor quotient after Euclidean
division. No Taylor map or length bound is part of the input. -/
noncomputable section
open MvPolynomial
namespace Flatness.Local
variable {n d E l : ℕ} {P : Ideal (Poly n)} {x : Point n}

abbrev jetIdeal (P : Ideal (Poly n)) (x : Point n) (l : ℕ) :=
  P ⊔ pointIdeal x ^ l

/-- At a given order l, w are the d chosen forms and u complete the
linear coordinates modulo the gradients in P. The last inclusion is (9).
Only the first-order spanning property of the chosen coordinates is needed. -/
def EuclideanDivision (P : Ideal (Poly n)) (x : Point n) (E d l : ℕ) : Prop :=
  ∃ (w : Fin d → Poly n) (u : Fin (E-d) → Poly n),
    generated w ≤ pointIdeal x ∧ generated u ≤ pointIdeal x ∧
    pointIdeal x ≤ P ⊔ generated w ⊔ generated u ⊔ pointIdeal x ^ 2 ∧
    pointIdeal x ^ (2*d+1) ≤ jetIdeal P x l ⊔ generated w

lemma full_division (P : Ideal (Poly n)) (x : Point n) (l : ℕ) :
    EuclideanDivision P x n n l := by
  refine ⟨fun i => X i - C (x i), fun _ => 0, le_rfl,?_,?_,?_⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.zero_mem _
  · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  · exact le_sup_of_le_right (Ideal.pow_le_self (by omega))

/-- The two layers of representatives have sizes (E+d choose 2d) and
(l+d-1 choose d). Each layer uses unordered products. -/
theorem jet_size (hE : d ≤ E) (hl : 0 < l) (h : EuclideanDivision P x E d l) :
    FiniteDimensional ℂ (Poly n ⧸ jetIdeal P x l) ∧
      Module.finrank ℂ (Poly n ⧸ jetIdeal P x l) ≤ jetCount E d l := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨w,u,hw,hu,hs,hd⟩ := h
  let M := pointIdeal x
  let J := jetIdeal P x (k+1) ⊔ generated w
  have hPJ : P ⊔ generated w ≤ J := sup_le_sup_right le_sup_left _
  have hm : M ≤ J ⊔ generated u := by
    apply eliminate_higher _ (hd.trans (le_sup_left : J ≤ J ⊔ generated u))
    exact hs.trans (sup_le_sup_right (sup_le_sup_right hPJ _) _)
  have base := (point_span x).mono hm
  have first := layer_span base hu (2*d)
  have first' := first.mono (show J ⊔ M^(2*d+1) ≤ J from sup_le le_rfl hd)
  have second := layer_span first' hw k
  have last := second.mono (show jetIdeal P x (k+1) ⊔ M^(k+1) ≤ jetIdeal P x (k+1)
    from sup_le le_rfl le_sup_right)
  obtain ⟨hf,hr⟩ := last.size
  refine ⟨hf,hr.trans_eq ?_⟩
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_unit,one_mul,
    Sym.card_sym_eq_choose,Sym.card_sym_eq_choose,
    Fintype.card_option,Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
  unfold jetCount multiplicity
  rw [show E-d+1+2*d-1 = E+d by omega,show d+1+k-1 = d+k by omega,
    show k.succ+d-1 = d+k by omega, Nat.choose_symm_add (a := d) (b := k)]

/-- Formal linear map to the quotient. Rank-nullity now produces a
nonzero vector whose polynomial vanishes to the required order. -/
theorem vanishing_vector {a : ℕ} (F : Coords a →ₗ[ℂ] Poly n)
    (hE : d ≤ E) (hl : 0 < l) (h : EuclideanDivision P x E d l)
    (hlt : jetCount E d l < a) :
    ∃ f, f ≠ 0 ∧ F f ∈ jetIdeal P x l := by
  obtain ⟨hf,hr⟩ := jet_size hE hl h
  let T := (Ideal.Quotient.mkₐ ℂ (jetIdeal P x l)).toLinearMap.comp F
  have ht : Module.finrank ℂ (Poly n ⧸ jetIdeal P x l) < Module.finrank ℂ (Coords a) := by
    simpa only [Coords,Module.finrank_pi,Fintype.card_fin] using hr.trans_lt hlt
  obtain ⟨f,hf',hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) ht)
  exact ⟨f,hf0,Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hf')⟩

end Flatness.Local
