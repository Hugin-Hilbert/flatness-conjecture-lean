import Flatness.LRRBasis
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A dual lattice vector is the Riesz representative of an integer
coordinate functional. Compactness gives the maximum oscillation in each
direction. A ball in the body bounds the integer coordinates of all
directions whose oscillation is small, so the minimum is attained. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Topology
namespace Flatness.LRR
variable {n : ℕ}

/-- The integer functional in basis coordinates. -/
def coordinateFunctional (a : Z n) : V n →ₗ[ℝ] ℝ where
  toFun := evaluates a
  map_add' := by
    intro x y
    simp [evaluates, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [evaluates, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The corresponding Euclidean normal. -/
def dualVector (B : BasisMap n) (a : Z n) : Space n :=
  (InnerProductSpace.toDual ℝ (Space n)).symm
    ((coordinateFunctional a).toContinuousLinearMap.comp B.symm.toContinuousLinearMap)

@[simp] lemma dualVector_apply (B : BasisMap n) (a : Z n) (x : V n) :
    ⟪dualVector B a, B x⟫ = evaluates a x := by
  rw [dualVector, InnerProductSpace.toDual_symm_apply]
  change evaluates a (B.symm (B x)) = _
  rw [B.symm_apply_apply]

@[simp] lemma dualVector_basis (B : BasisMap n) (a : Z n) (i : Fin n) :
    ⟪dualVector B a, B (Pi.single i 1)⟫ = (a i : ℝ) := by
  rw [dualVector_apply]
  simp [evaluates, Pi.single_apply]

@[simp] lemma dualVector_zero (B : BasisMap n) : dualVector B 0 = 0 := by
  apply ext_inner_right ℝ
  intro x
  obtain ⟨z,rfl⟩ := B.surjective x
  simp [evaluates]

lemma dualVector_injective (B : BasisMap n) : Function.Injective (dualVector B) := by
  intro a a' h
  ext i
  apply Int.cast_injective (α := ℝ)
  rw [← dualVector_basis B a i, ← dualVector_basis B a' i, h]

lemma dualVector_ne_zero (B : BasisMap n) {a : Z n} : dualVector B a ≠ 0 ↔ a ≠ 0 := by
  rw [← dualVector_zero B, (dualVector_injective B).ne_iff]

lemma dualVector_mem (B : BasisMap n) (a : Z n) : dualVector B a ∈ dual B := by
  rintro _ ⟨z,rfl⟩
  refine ⟨∑ i, a i * z i, ?_⟩
  rw [dualVector_apply]
  simp [evaluates,grid]

theorem dual_eq_range (B : BasisMap n) : dual B = Set.range (dualVector B) := by
  ext y
  constructor
  · intro hy
    have he (i : Fin n) : B (Pi.single i 1) ∈ lattice B := by
      refine ⟨Pi.single i 1, congrArg B ?_⟩
      ext j
      simp [grid,Pi.single_apply]
    choose a ha using fun i => hy _ (he i)
    refine ⟨a, ?_⟩
    apply ext_inner_right ℝ
    intro x
    obtain ⟨z,rfl⟩ := B.surjective x
    have hsum : ∑ i, z i • (Pi.single i 1 : V n) = z := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [dualVector_apply]
    conv_rhs => rw [← hsum, map_sum, inner_sum]
    simp only [map_smul,real_inner_smul_right,ha,evaluates]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rintro ⟨a,rfl⟩
    exact dualVector_mem B a

lemma dualVector_sub (B : BasisMap n) (a : Z n) (x y : V n) :
    ⟪dualVector B a, B x - B y⟫ = evaluates a x - evaluates a y := by
  rw [inner_sub_right,dualVector_apply,dualVector_apply]

theorem widthLower_iff (B : BasisMap n) (K : Set (Space n)) (w : ℝ) :
    widthLower B K w ↔ WidthAtLeast (B ⁻¹' K) w := by
  constructor
  · intro hw a ha
    obtain ⟨x,hx,y,hy,h⟩ := hw _ (dualVector_mem B a) ((dualVector_ne_zero B).mpr ha)
    obtain ⟨p,rfl⟩ := B.surjective x
    obtain ⟨q,rfl⟩ := B.surjective y
    exact ⟨p,hx,q,hy,by rwa [dualVector_sub] at h⟩
  · intro hw y hy hy'
    rw [dual_eq_range] at hy
    obtain ⟨a,rfl⟩ := hy
    obtain ⟨p,hp,q,hq,h⟩ := hw a ((dualVector_ne_zero B).mp hy')
    exact ⟨B p,hp,B q,hq,by rwa [dualVector_sub]⟩

variable {K : Set (Space n)}

private lemma directional_max (hK : ConvexBody K) (y : Space n) :
    ∃ m : ℝ, (∀ x ∈ K, ∀ z ∈ K, ⟪y, x-z⟫ ≤ m) ∧
      ∃ x ∈ K, ∃ z ∈ K, ⟪y, x-z⟫ = m := by
  have hk : K.Nonempty := hK.2.2.mono interior_subset
  let f := fun p : Space n × Space n => ⟪y,p.1-p.2⟫
  have hc : Continuous f := continuous_const.inner (continuous_fst.sub continuous_snd)
  obtain ⟨⟨x,z⟩,hxz,hmax⟩ := (hK.1.prod hK.1).exists_isMaxOn (hk.prod hk) hc.continuousOn
  exact ⟨f (x,z),fun u hu v hv => hmax (show (u,v) ∈ K ×ˢ K from ⟨hu,hv⟩),
    x,hxz.1,z,hxz.2,rfl⟩

private lemma step_into_body {p : Space n} (hp : p ∈ interior K) (v : Space n) :
    ∃ t : ℝ, 0 < t ∧ p+t • v ∈ K := by
  have hc : Continuous (fun t : ℝ => p + t • v) := by fun_prop
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), p + t • v ∈ K :=
    hc.continuousAt (by simpa using mem_interior_iff_mem_nhds.mp hp)
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (hr.and (hm.filter_mono nhdsWithin_le_nhds)).exists

lemma finite_directions (B : BasisMap n) (hK : ConvexBody K) (C : ℝ) :
    {a : Z n | ∀ x ∈ K, ∀ z ∈ K, ⟪dualVector B a, x-z⟫ ≤ C}.Finite := by
  obtain ⟨p,hp⟩ := hK.2.2
  choose t ht hm using fun i : Fin n => step_into_body hp (B (Pi.single i 1))
  let M : Z n := fun i => ⌊C / t i⌋
  apply (Set.finite_Icc (-M) M).subset
  intro a ha
  have hb (i : Fin n) : -(M i) ≤ a i ∧ a i ≤ M i := by
    have hu := ha _ (hm i) p (interior_subset hp)
    have hl := ha p (interior_subset hp) _ (hm i)
    rw [add_sub_cancel_left,real_inner_smul_right,dualVector_basis] at hu
    rw [← neg_sub,add_sub_cancel_left,inner_neg_right,real_inner_smul_right,
      dualVector_basis] at hl
    constructor
    · rw [neg_le]
      apply Int.le_floor.mpr
      rw [le_div_iff₀ (ht i), Int.cast_neg, neg_mul, mul_comm]
      exact hl
    · apply Int.le_floor.mpr
      rwa [le_div_iff₀ (ht i),mul_comm]
  exact ⟨fun i => (hb i).1,fun i => (hb i).2⟩

/-- There is a minimizing nonzero dual vector, and a pair of points of
the body realizes its oscillation. -/
theorem width_attained (hn : 0 < n) (B : BasisMap n) (hK : ConvexBody K) :
    ∃ y ∈ dual B, y ≠ 0 ∧
      (∀ x ∈ K, ∀ z ∈ K, ⟪y,x-z⟫ ≤ width B K) ∧
      ∃ x ∈ K, ∃ z ∈ K, ⟪y,x-z⟫ = width B K := by
  choose m hm hs using directional_max hK
  let i : Fin n := ⟨0,hn⟩
  let u : Z n := Pi.single i 1
  have hu : u ≠ 0 := by
    intro he
    simpa [u] using congrFun he i
  let f (a : Z n) := m (dualVector B a)
  let S := {a : Z n | a ≠ 0 ∧ f a ≤ f u}
  have hfin : S.Finite := by
    refine (finite_directions B hK (f u)).subset fun a ha x hx z hz =>
      (hm _ x hx z hz).trans ha.2
  have hus : u ∈ S := ⟨hu,le_rfl⟩
  obtain ⟨a,ha,hmin⟩ := Set.exists_min_image S f hfin ⟨u,hus⟩
  have hle (b : Z n) (hb : b ≠ 0) : f a ≤ f b := by
    rcases le_total (f b) (f u) with h|h
    · exact hmin b ⟨hb,h⟩
    · exact ha.2.trans h
  have hne := (dualVector_ne_zero B).mpr ha.1
  have he : width B K = f a := by
    apply IsLeast.csInf_eq
    refine ⟨⟨dualVector B a,dualVector_mem B a,hne,hm _⟩,?_⟩
    rintro t ⟨y,hy,hy',ht⟩
    rw [dual_eq_range] at hy
    obtain ⟨b,rfl⟩ := hy
    obtain ⟨x,hx,z,hz,he⟩ := hs (dualVector B b)
    exact (hle b ((dualVector_ne_zero B).mp hy')).trans (he.ge.trans (ht x hx z hz))
  rw [he]
  exact ⟨dualVector B a,dualVector_mem B a,hne,hm _,hs _⟩

theorem width_le_iff (hn : 0 < n) (B : BasisMap n) (hK : ConvexBody K) (w : ℝ) :
    w ≤ width B K ↔ widthLower B K w := by
  constructor
  · intro hw y hy hy'
    obtain ⟨m,hm,x,hx,z,hz,he⟩ := directional_max hK y
    refine ⟨x,hx,z,hz,hw.trans ?_⟩
    rw [he]
    unfold width
    refine csInf_le ?_ ⟨y,hy,hy',hm⟩
    refine ⟨0,?_⟩
    rintro t ⟨v,_,_,ht⟩
    obtain ⟨p,hp⟩ := hK.2.2.mono interior_subset
    simpa using ht p hp p hp
  · intro hw
    obtain ⟨y,hy,hy',hmax,_⟩ := width_attained hn B hK
    obtain ⟨x,hx,z,hz,h⟩ := hw y hy hy'
    exact h.trans (hmax x hx z hz)

theorem width_pos (hn : 0 < n) (B : BasisMap n) (hK : ConvexBody K) : 0 < width B K := by
  obtain ⟨y,_,hy,hmax,_⟩ := width_attained hn B hK
  obtain ⟨p,hp⟩ := hK.2.2
  obtain ⟨t,ht,hm⟩ := step_into_body hp y
  have h := hmax _ hm p (interior_subset hp)
  rw [add_sub_cancel_left,real_inner_smul_right] at h
  exact (mul_pos ht (real_inner_self_pos.mpr hy)).trans_le h

end Flatness.LRR
