import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Sobolev

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Kohn–Nirenberg regularity: basic vocabulary

* `mulFn φ f`, `mulForm φ u`: the pointwise product of an `L²` function / form with a function
 `φ : ℂⁿ → ℂ` (junk value `0` when the product is not in `L²`; for bounded measurable `φ` it is
 the product).
* `KNTriple D f u g`: the data of the canonical solution: `f` is a `∂̄`-closed `(0,1)`-form,
 `u ∈ 𝒱₁(D)` with `∂̄u = 0` and `∂̄*u = g`, and `∂̄g = f`. For `u = N₁ f`, `g = S₁ f`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory
open scoped ENNReal InnerProductSpace

variable {n : ℕ}

/-- Pointwise product `φ · f` of an `L²` function with a function `φ` (`0` if not in `L²`). -/
noncomputable def mulFn (φ : Cn n → ℂ) (f : L2Fn n) : L2Fn n :=
  open Classical in
  if h : MemLp (fun x => φ x * (f : Cn n → ℂ) x) 2 volume then h.toLp _ else 0

/-- Coefficientwise product `φ · u` of an `L²` form with a function `φ`. -/
noncomputable def mulForm (φ : Cn n → ℂ) {q : ℕ} (u : L2Form n q) : L2Form n q :=
  WithLp.toLp 2 fun I => mulFn φ (u.ofLp I)

@[simp]
lemma mulForm_ofLp (φ : Cn n → ℂ) {q : ℕ} (u : L2Form n q) (I : MultiIdx n q) :
    (mulForm φ u).ofLp I = mulFn φ (u.ofLp I) := rfl

/-- The data of the canonical solution in degree one: `f` is `∂̄`-closed, `u ∈ 𝒱₁(D)`,
`∂̄u = 0`, `∂̄*u = g`, `∂̄g = f`. -/
structure KNTriple (D : Set (Cn n)) (f u : L2Form n 1) (g : L2Form n 0) : Prop where
  closed : IsDbarClosed D f
  inV : InV D u
  dbar_u : IsDbar D u 0
  dbarStar_u : IsDbarStar D u g
  dbar_g : IsDbar D g f

end CConvexGromov.Standard.KohnNirenberg
