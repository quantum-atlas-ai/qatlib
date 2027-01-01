/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.DyadicValue.Round

@[expose] public section

/-!
# Complex component access preserving Hermiticity
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.DyadicValue

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults

variable {D d n b l m : ℕ} {M x : ℝ} {z : ℂ}

/-- Use false for real and true for imaginary. -/
def component (z : ℂ) (s : Bool) := if s then z.im else z.re

/-- One signed component of a response at requested precision. -/
def bits (M : ℝ) (b : ℕ) (z : ℂ) (s : Bool) : Option (Fin (b+1)) → Bool
  | none => decide (component z s < 0)
  | some i => (magnitude M b (component z s)).testBit i.val

theorem absent (M : ℝ) (b : ℕ) (s : Bool) (i : Fin (b+1)) :
    bits M b 0 s (some i) = false := by
  simp [bits,component,magnitude_zero]

theorem bounded (hz : ‖z‖ ≤ M) (s : Bool) : |component z s| ≤ M := by
  cases s
  · exact (Complex.abs_re_le_norm _).trans hz
  · exact (Complex.abs_im_le_norm _).trans hz

/-- Componentwise signed truncation. -/
def approximate (M : ℝ) (b : ℕ) (z : ℂ) : ℂ :=
  ⟨truncate M b z.re,truncate M b z.im⟩

theorem conjugate (M : ℝ) (b : ℕ) (z : ℂ) :
    approximate M b (conj z) = conj (approximate M b z) := by
  apply Complex.ext <;> simp [approximate,odd]

theorem distance (h : 0 < M) (b : ℕ) (z : ℂ) :
    ‖approximate M b z - z‖ ≤ 2*step M b := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (error h b z.re).le (error h b z.im).le)

def matrix (M : ℝ) (b : ℕ) (A : Operator D) : Operator D :=
  Matrix.of fun i j => approximate M b (A i j)

theorem hermitian (M : ℝ) (b : ℕ) {A : Operator D} (h : A.IsHermitian) :
    (matrix M b A).IsHermitian := by
  have he (i j : Fin D) : conj (A j i) = A i j := h.apply i j
  ext i j
  change conj (approximate M b (A j i)) = approximate M b (A i j)
  rw [←conjugate,he]

end Qatlib.Papers.LindbladSim16.MainResults.DyadicValue
