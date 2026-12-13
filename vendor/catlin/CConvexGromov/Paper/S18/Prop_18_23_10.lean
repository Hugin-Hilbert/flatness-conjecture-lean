-- Adapted for Lean and mathlib 4.32.0. See vendor/catlin/README.md.
import CConvexGromov.Standard.Mkh.Twist
import CConvexGromov.Standard.Mkh.PartAL2
import CConvexGromov.Paper.S18.Prop_18_23_7
import CConvexGromov.Paper.S18.Lem_18_23_9

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- `[prop:R-twisted-cutoff]` The twisted inequality for `χu`, where `χ` is a real test function on
`D` and `u` has `∂̄u = f` and `ϑu = g` weakly on `D` (no boundary condition), with a twist `a ≥ 0`.
Here `g_φ = g + ∂φ ⌟ u`, `∂̄(χu) = χf + ∂̄χ ∧ u` and `ϑ_φ(χu) = χ g_φ - ∂χ ⌟ u`. -/
theorem prop_18_23_10 {n q : ℕ} (D : Set (Cn n)) (hD : IsOpen D) (φ a : Cn n → ℝ)
    (hφ : ContDiff ℝ 2 φ) (ha : ContDiff ℝ 2 a) (ha0 : ∀ x, 0 ≤ a x)
    (u : L2Form n (q + 1)) (f : L2Form n (q + 1 + 1)) (g : L2Form n q)
    (hu : SupportedIn D u) (hf : IsDbar D u f) (hg : IsWeakTheta D u g)
    (χ : Cn n → ℝ) (hχ : IsTestFn D (fun x => (χ x : ℂ))) :
    (∫ x, χ x ^ 2 * (a x * leviFormForm φ u x - leviFormForm a u x) * Real.exp (-φ x)) +
      2 * (∫ x, (∑ K : MultiIdx n q, (χ x : ℂ) * dPhiContract a u K x *
          star ((χ x : ℂ) * (frm g K x + dPhiContract φ u K x) - dPhiContract χ u K x)).re *
            Real.exp (-φ x)) ≤
    (∫ x, a x * (∑ J : MultiIdx n (q + 1 + 1),
        ‖(χ x : ℂ) * frm f J x + wedgeC χ (frm u) J x‖ ^ 2) * Real.exp (-φ x)) +
    (∫ x, a x * (∑ K : MultiIdx n q,
        ‖(χ x : ℂ) * (frm g K x + dPhiContract φ u K x) - dPhiContract χ u K x‖ ^ 2) *
          Real.exp (-φ x)) := by
  have hχ1 : ContDiff ℝ 1 (fun x => (χ x : ℂ)) := hχ.1.of_le (by simp)
  have hχc : HasCompactSupport (fun x => (χ x : ℂ)) := hχ.2.1
  obtain ⟨S, v, hS, -, hv, h1, h2, h3⟩ := lem_18_23_9 D hD u f g hf hg χ hχ
  obtain ⟨S', hS'def⟩ : ∃ S' : Set (Cn n), S' = S ∪ tsupport (fun x => (χ x : ℂ)) := ⟨_, rfl⟩
  have hS' : IsCompact S' := by
    rw [hS'def]
    exact hS.union hχc
  have hSS' : ∀ x, x ∉ S' → x ∉ S := fun x hx h => hx (by rw [hS'def]; exact Or.inl h)
  have hχS' : ∀ x, x ∉ S' → x ∉ tsupport (fun x => (χ x : ℂ)) :=
    fun x hx h => hx (by rw [hS'def]; exact Or.inr h)
  have hvS : ∀ m x, x ∉ S' → x ∉ formSupp (v m) := fun m x hx h => by
    obtain ⟨I, hI⟩ := Set.mem_iUnion.mp h
    exact hSS' x hx ((hv m I).2 hI)
  have hv2 : ∀ m I, ContDiff ℝ 2 (v m I) := fun m I =>
    (hv m I).1.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have hv1 : ∀ m I, ContDiff ℝ 1 (v m I) := fun m I => (hv m I).1.1.of_le (by simp)
  have hvc : ∀ m I, HasCompactSupport (v m I) := fun m I => (hv m I).1.2.1
  have hV : ∀ I, L2Lim S' (fun m => v m I) (cutV χ u I) := fun I =>
    ⟨fun m => (hv1 m I).continuous.memLp_of_hasCompactSupport (hvc m I),
      memLp_cutV hχ1 hχc u I,
      fun m x hx => image_eq_zero_of_notMem_tsupport fun h => hSS' x hx ((hv m I).2 h),
      fun x hx => cutV_eq_zero (hχS' x hx) u I, h1 I⟩
  have hF : ∀ J, L2Lim S' (fun m => classicalDbarCoeff (v m) J) (cutF χ u f J) := fun J =>
    ⟨fun m => (isTestFn_classicalDbarCoeff (fun I => (hv m I).1) J).1.continuous.memLp_of_hasCompactSupport
        (isTestFn_classicalDbarCoeff (fun I => (hv m I).1) J).2.1,
      memLp_cutF hχ1 hχc u f J,
      fun m x hx => classicalDbarCoeff_eq_zero_of_notMem_formSupp (hvS m x hx) J,
      fun x hx => cutF_eq_zero (hχS' x hx) u f J, h2 J⟩
  have hΘ : ∀ K, L2Lim S' (fun m => thetaC (v m) K) (cutG χ u g K) := fun K =>
    ⟨fun m => (continuous_thetaC (hv1 m) K).memLp_of_hasCompactSupport
        (HasCompactSupport.intro hS' fun x hx =>
          thetaC_eq_zero_of_notMem_formSupp (hvS m x hx) K),
      memLp_cutG hχ1 hχc u g K,
      fun m x hx => thetaC_eq_zero_of_notMem_formSupp (hvS m x hx) K,
      fun x hx => cutG_eq_zero (hχS' x hx) u g K, h3 K⟩
  obtain ⟨T1, T2, T3, T4⟩ := twisted_limit hS' φ a hφ ha v (cutV χ u)
    (fun m => classicalDbarCoeff (v m)) (cutF χ u f) (fun m => thetaC (v m)) (cutG χ u g)
    hV hF hΘ
  have hineq : ∀ m,
      (∫ x, (a x * leviC φ (v m) x - leviC a (v m) x) * Real.exp (-φ x)) +
        2 * (∫ x, (∑ K : MultiIdx n q, contrC a (v m) K x *
          star (thetaC (v m) K x + contrC φ (v m) K x)).re * Real.exp (-φ x)) ≤
      (∫ x, a x * (∑ J : MultiIdx n (q + 1 + 1), ‖classicalDbarCoeff (v m) J x‖ ^ 2) *
          Real.exp (-φ x)) +
        (∫ x, a x * (∑ K : MultiIdx n q, ‖thetaC (v m) K x + contrC φ (v m) K x‖ ^ 2) *
          Real.exp (-φ x)) := fun m =>
    (prop_18_23_7 φ a hφ ha ha0 (v m) (hv2 m) (hvc m)).2
  have hlim := le_of_tendsto_of_tendsto' (T1.add (T2.const_mul 2)) (T3.add T4) hineq
  have key2 : ∀ (K : MultiIdx n q) (x : Cn n),
      cutG χ u g K x + (χ x : ℂ) * dPhiContract φ u K x =
        (χ x : ℂ) * (frm g K x + dPhiContract φ u K x) - dPhiContract χ u K x := fun K x => by
    unfold cutG
    ring
  have E1 : (∫ x, (a x * leviC φ (cutV χ u) x - leviC a (cutV χ u) x) * Real.exp (-φ x)) =
      ∫ x, χ x ^ 2 * (a x * leviFormForm φ u x - leviFormForm a u x) * Real.exp (-φ x) :=
    integral_congr_ae (Eventually.of_forall fun x => by
      show (a x * leviC φ (cutV χ u) x - leviC a (cutV χ u) x) * Real.exp (-φ x) =
        χ x ^ 2 * (a x * leviFormForm φ u x - leviFormForm a u x) * Real.exp (-φ x)
      rw [leviC_cutV, leviC_cutV]
      ring)
  rw [E1] at hlim
  simp only [contrC_cutV, key2] at hlim
  exact hlim

end CConvexGromov.Paper
