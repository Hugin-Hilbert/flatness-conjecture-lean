import Flatness.ConeBound
import Flatness.Radial

/-! Complete the chosen forms to linear coordinates in the ambient space. -/
noncomputable section
open MvPolynomial
namespace Flatness.Local.Cone
variable {n d : ℕ} {x : Point n} {w : Fin d → Poly n}

lemma linear_form {f : Poly n} (hf : f ∈ linear x) :
    ∃ a : Point n →ₗ[ℂ] ℂ, ∀ y, a (y-x) = eval y f := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨LinearMap.proj i,fun y => by simp [offset]⟩
  | zero => exact ⟨0,fun y => by simp⟩
  | add f g _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a+b,fun y => by simp only [LinearMap.add_apply,ha,hb,map_add]⟩
  | smul c f _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨c • a,fun y => by rw [smul_eq_C_mul,map_mul,eval_C,
      LinearMap.smul_apply,smul_eq_mul,ha]⟩

lemma full_coordinates (hw : ∀ i, w i ∈ linear x) (hs : Attains w) :
    ∃ e : Point n ≃L[ℂ] (Point d × Point (n-d)),
       ∀ y, (e (y-x)).1 = fun i => eval y (w i) := by
  choose a ha using fun i => linear_form (hw i)
  let F : Point n →ₗ[ℂ] Point d := LinearMap.pi a
  have hon : Function.Surjective F := by
    intro b
    obtain ⟨y,hy⟩ := hs b
    exact ⟨y-x,funext fun i => (ha i y).trans (hy i)⟩
  let K := LinearMap.ker F
  have hdim : d + Module.finrank ℂ K = n := by
    have h := F.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hon] at h
    simpa only [K, Point, finrank_top,Module.finrank_pi,Fintype.card_fin] using h
  let b : K ≃ₗ[ℂ] Point (n-d) := (Module.finBasisOfFinrankEq ℂ K (show
    Module.finrank ℂ K = n-d by omega)).equivFun
  obtain ⟨g,hg⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let A := F.prod (b.toLinearMap.comp g)
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro y hy
    have h₁ : y ∈ K := (LinearMap.mem_ker).mpr (congrArg Prod.fst hy)
    have h₂ : b (g y) = 0 := congrArg Prod.snd hy
    have hg' : g y = ⟨y,h₁⟩ := LinearMap.congr_fun hg ⟨y,h₁⟩
    rw [hg'] at h₂
    exact congrArg Subtype.val (b.map_eq_zero_iff.mp h₂)
  have he : Module.finrank ℂ (Point n) =
      Module.finrank ℂ (Point d × Point (n-d)) := by
    simp only [Point,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    omega
  exact ⟨(A.linearEquivOfInjective hi he).toContinuousLinearEquiv,fun y =>
    funext fun i => ha i y⟩

end Flatness.Local.Cone
