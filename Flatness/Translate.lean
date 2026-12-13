import Flatness.Main

/-! Translating the body does not preserve hollowness at a fixed origin.
Keep track of the missed translate explicitly. -/
open Set MeasureTheory
noncomputable section
namespace Flatness
variable {n d : ℕ} {K : Set (V n)}

def shift (a : V n) (K : Set (V n)) := (fun x => a + x) ⁻¹' K

lemma shift_mem {a x : V n} : x ∈ shift a K ↔ a+x ∈ K := Iff.rfl

lemma shift_image (a : V n) (K : Set (V n)) :
    shift a K = (fun x => x-a) '' K := by
  ext x
  rw [shift_mem]
  constructor
  · intro h
    exact ⟨a+x,h,add_sub_cancel_left a x⟩
  · rintro ⟨y,hy,rfl⟩
    simpa using hy

lemma interior_shift (a : V n) (K : Set (V n)) :
    interior (shift a K) = shift a (interior K) := by
  apply Set.Subset.antisymm
  · have hsub : (fun x => x-a) ⁻¹' interior (shift a K) ⊆ K := by
      intro x hx
      have h : a+(x-a) ∈ K := shift_mem.mp (interior_subset hx)
      simpa using h
    have h := interior_maximal hsub (isOpen_interior.preimage (continuous_id.sub (continuous_const (y := a))))
    intro x hx
    exact h (show (a+x)-a ∈ interior (shift a K) by simpa using hx)
  · exact interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage (continuous_const.add continuous_id))

lemma center (hk : Body K) {a : V n} (ha : a ∈ interior K) :
    IsCompact (shift a K) ∧ Convex ℝ (shift a K) ∧ 0 ∈ interior (shift a K) := by
  refine ⟨?_,?_,?_⟩
  · rw [shift_image]
    exact hk.1.image (continuous_id.sub (continuous_const (y := a)))
  · intro x hx y hy r s hr hs hrs
    rw [shift_mem] at hx hy ⊢
    have he : a+(r • x+s • y) = r • (a+x) + s • (a+y) := by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hrs,one_smul]
    rw [he]
    exact hk.2.1 hx hy hr hs hrs
  · rw [interior_shift,shift_mem,add_zero]
    exact ha

lemma radius_shift (a : V n) : radius (shift a K) = radius K := by
  unfold radius
  congr 1
  ext r
  change Covers (shift a K) r ↔ Covers K r
  constructor
  · intro h
    refine ⟨h.1,fun b => ?_⟩
    obtain ⟨x,hx,z,hz⟩ := h.2 (b+r • a)
    exact ⟨a+x,hx,z,by rw [smul_add,← add_assoc,hz]⟩
  · intro h
    refine ⟨h.1,fun b => ?_⟩
    obtain ⟨x,hx,z,hz⟩ := h.2 (b-r • a)
    refine ⟨x-a,by rw [shift_mem]; simpa using hx,z,?_⟩
    rw [smul_sub,← hz]
    abel

lemma projection_shift (q : QuotientMap n d) (a : V n) :
    q.q '' shift a K = shift (q.q a) (q.q '' K) := by
  rw [shift_image,shift_image,image_image,image_image]
  simp only [map_sub]

lemma profile_shift (a : V n) : profile (shift a K) = profile K := by
  funext d
  have h (q : QuotientMap n d) : projectedVolume (shift a K) q = projectedVolume K q := by
    rw [projectedVolume,projection_shift,shift,measure_preimage_add,projectedVolume]
  simp only [profile,h]

lemma largest_shift (a : V n) : largest (shift a K) = largest K := by
  rw [largest,profile_shift,largest]

lemma width_shift {w : ℝ} (hw : WidthAtLeast K w) (a : V n) : WidthAtLeast (shift a K) w := by
  intro k hk
  obtain ⟨x,hx,y,hy,h⟩ := hw k hk
  refine ⟨x-a,by rw [shift_mem]; simpa using hx,y-a,by rw [shift_mem]; simpa using hy,?_⟩
  simp only [evaluates,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,sub_sub_sub_cancel_right]
  exact h

lemma shift_misses (hh : Hollow K) (a : V n) : MissesTranslate (shift a K) := by
  refine ⟨a,fun z hz => hh z ?_⟩
  rw [interior_shift,shift_mem] at hz
  simpa using hz

end Flatness
