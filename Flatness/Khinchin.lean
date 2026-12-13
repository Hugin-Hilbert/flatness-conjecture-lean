import Flatness.IntegerWidth

/-! Classical finiteness bounds from Khinchin's theorem. This proof treats
a missed translate of rK and therefore works for hollow bodies which have
lattice points on their boundary. -/
noncomputable section
open Cslib.Geometry Set
open scoped Pointwise
namespace Flatness
variable {n : ℕ} {K : Set (V n)} {r : ℝ}

def finiteBound (n : ℕ) : ℝ := flatnessConst n

lemma finiteBound_nonneg (n : ℕ) : 0 ≤ finiteBound n := Nat.cast_nonneg _

lemma narrow_of_missed (hn : 0 < n) (hk : IsCompact K) (hv : Convex ℝ K)
    (hr : 0 < r) (hm : ¬ Covers K r) :
    ∃ a : Z n, a ≠ 0 ∧ ∀ x ∈ K, ∀ y ∈ K,
      evaluates a x - evaluates a y ≤ finiteBound n / r := by
  have h : ¬ ∀ b : V n, ∃ x ∈ K, ∃ z : Z n, b + r • x = grid z :=
    fun hf => hm ⟨hr.le,hf⟩
  obtain ⟨b,hb⟩ := not_forall.mp h
  let S := ({b} : Set (V n)) + r • K
  have hc : IsCompact S := isCompact_singleton.add (hk.smul _)
  have hc' : Convex ℝ S := (convex_singleton (𝕜 := ℝ) b).add (hv.smul _)
  have hf : S ∩ intLattice n = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨hx,hz⟩
    obtain ⟨w,hw,t,ht,rfl⟩ := mem_add.mp hx
    have heq : w = b := hw
    subst w
    obtain ⟨x,hx',rfl⟩ := mem_smul_set.mp ht
    choose z he using (show ∀ i, ∃ k : ℤ, (b + r • x) i = k from hz)
    exact hb ⟨x,hx',z,funext he⟩
  obtain ⟨a,ha,hw⟩ := khinchin_flatness hn hc hc' hf
  have mem {x : V n} (hx : x ∈ K) : b + r • x ∈ S :=
    mem_add.mpr ⟨_,rfl,_,mem_smul_set.mpr ⟨x,hx,rfl⟩,rfl⟩
  refine ⟨a,ha,fun x hx y hy => ?_⟩
  have hd : evaluates a (b+r • x) - evaluates a (b+r • y) ≤ finiteBound n :=
    hw _ (mem hx) _ (mem hy)
  rw [eval_add,eval_add,eval_smul,eval_smul,add_sub_add_left_eq_sub,← mul_sub] at hd
  rwa [le_div_iff₀ hr,mul_comm]

theorem khinchin_width (hn : 0 < n) (hK : Body K) (hh : Hollow K)
    {w : ℝ} (hw : WidthAtLeast K w) : w ≤ finiteBound n := by
  by_contra! h
  have hw' := (finiteBound_nonneg n).trans_lt h
  obtain ⟨t,ht,ht'⟩ := exists_between ((div_lt_one hw').mpr h)
  have ht0 := (div_nonneg (finiteBound_nonneg n) hw'.le).trans_lt ht
  obtain ⟨a,ha,hd⟩ := narrow_of_missed hn hK.1 hK.2.1 ht0
    (fun hc => ht'.not_ge (one_le_of_hollow hK.2.1 hK.2.2 hh hc))
  obtain ⟨x,hx,y,hy,hxy⟩ := hw a ha
  have hle := (le_div_iff₀ ht0).mp (hxy.trans (hd x hx y hy))
  rw [mul_comm] at hle
  exact (not_lt.mpr hle) ((div_lt_iff₀ hw').mp ht)

theorem khinchin_cover (hn : 0 < n) (hK : Body K) :
    radius K ≤ finiteBound n * largest K := by
  obtain ⟨a,ha⟩ := hK.2.2
  obtain ⟨hk,hv,hi⟩ := center hK ha
  rw [← radius_shift a,← largest_shift a]
  have hpos := (profile_nonneg (shift a K) 1).trans (le_largest one_pos hn)
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  have h0 := (mul_nonneg (finiteBound_nonneg n) hpos).trans_lt hr
  obtain ⟨u,hu,hw⟩ := narrow_of_missed hn hk hv h0
    (fun hcov => hr'.not_ge (radius_le_of_cover hcov))
  have hv' := width_inverse_le hn hk hi hu (div_nonneg (finiteBound_nonneg n) h0.le) hw
  rw [div_mul_eq_mul_div,le_div_iff₀ h0,one_mul] at hv'
  exact hr.not_ge hv'

end Flatness
