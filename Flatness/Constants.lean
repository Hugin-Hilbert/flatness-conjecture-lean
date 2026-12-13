import Flatness.Khinchin

/-! Actual real infima and suprema. Khinchin's bound suffices for their
existence, independently of any asymptotic upper bound. -/
noncomputable section
namespace Flatness

def uniformConstants (n : ℕ) :=
  {C : ℝ | 0 ≤ C ∧ ∀ K : Set (V n), Body K → radius K ≤ C * largest K}

def C_KL (n : ℕ) := sInf (uniformConstants n)

def hollowWidths (n : ℕ) :=
  {w : ℝ | ∃ K : Set (V n), Body K ∧ Hollow K ∧ WidthAtLeast K w}

def Flt (n : ℕ) := sSup (hollowWidths n)

variable {n : ℕ}

theorem uniform_finiteBound (hn : 0 < n) : finiteBound n ∈ uniformConstants n :=
  ⟨finiteBound_nonneg n,fun _ hK => khinchin_cover hn hK⟩

theorem hollowWidths_bounded (hn : 0 < n) : finiteBound n ∈ upperBounds (hollowWidths n) := by
  rintro _ ⟨K,hK,hh,hw⟩
  exact khinchin_width hn hK hh hw

theorem dimension_mem_hollowWidths (hn : 0 < n) : (n:ℝ) ∈ hollowWidths n :=
  ⟨wide n,wide_body hn,wide_hollow hn,wide_lower n⟩

theorem harmonic_le_C_KL (hn : 0 < n) : (harmonic n : ℝ) ≤ C_KL n :=
  le_csInf ⟨_,uniform_finiteBound hn⟩ fun _ h => (subspace_lower hn h.1 h.2).2

theorem dimension_le_Flt (hn : 0 < n) : (n:ℝ) ≤ Flt n :=
  le_csSup ⟨_,hollowWidths_bounded hn⟩ (dimension_mem_hollowWidths hn)

theorem C_KL_le_finiteBound (hn : 0 < n) : C_KL n ≤ finiteBound n :=
  csInf_le (show BddBelow (uniformConstants n) from ⟨0,fun _ h => h.1⟩)
    (uniform_finiteBound hn)

theorem Flt_le_finiteBound (hn : 0 < n) : Flt n ≤ finiteBound n :=
  csSup_le ⟨_,dimension_mem_hollowWidths hn⟩ fun _ h => hollowWidths_bounded hn h

end Flatness
