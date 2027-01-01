/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Appendix.Unmarked

@[expose] public section

/-!
# Strictness in Appendix A and the unitary overlap appearing in (A6)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Appendix

open Component Modes Word
open Qatlib.Foundations.PureStateMath
open Real (sqrt)
open Finset
variable {M L I : Type} [Fintype M] [Fintype L] [Fintype I]
open Matrix

/-- The inner product in Appendix A is literally the selected coordinate
after applying the inverse reference gate. -/
theorem inverse [DecidableEq I] (A : Matrix I I ℂ) (s : I) (g : QState I) :
    overlap (ApplyGate A (Ket s)) g = ApplyGate Aᴴ g s := by
  unfold overlap
  simp only [column]
  rfl

/-- Equality occurs at the source's prescribed optimal input, contradicting
the strict inequality preceding (A8) but leaving the following big-O bound valid. -/
theorem equality [DecidableEq I] (A : Matrix I I ℂ)
    (hA : A ∈ unitaryGroup I ℂ) (s : I) :
    let g := ApplyGate A (Ket s)
    Normalized g ∧ ApplyGate Aᴴ g s = 1 ∧ ¬ ‖ApplyGate Aᴴ g s‖ < 1 := by
  intro g
  have hg : Normalized g := normalized_applyGate hA (normalized_ket _)
  have he : ApplyGate Aᴴ g s = 1 := by
    unfold g
    rw [← inverse,Component.self]
    change ((mass g:ℝ):ℂ) = 1
    rw [show mass g = 1 from hg,Complex.ofReal_one]
  exact ⟨hg,he,by rw [he,norm_one];exact lt_irrefl _⟩

end Qatlib.Papers.RecurGrover00.MainResults.Appendix
