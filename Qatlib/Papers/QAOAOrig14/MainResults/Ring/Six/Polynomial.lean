/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six.Evolution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial cancellation on the six-site example

Factor out a common scalar from each physical gate. At the
two-layer angles the resulting coordinates are polynomials in
u = exp(−2iθ). Every suboptimal coordinate contains the same factor.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six

/-- Relative amplitudes after the first phase and mixer. -/
def first (u : ℂ) : Row := mix (u^2) u 1 (drive (u^4) (u^2) 1 (fun _ => 1))

/-- Relative amplitudes after both rounds. -/
def output (u : ℂ) : Row := mix 1 (u^2) (u^4) (drive 1 u (u^2) (first u))

private theorem first_eq (u : ℂ) :
    first u =
      ![(3*u^6+10*u^5+13*u^4-4*u^3-3*u^2-6*u+3)/16,
        (3*u^6+2*u^5+5*u^4-4*u^3+13*u^2+2*u-5)/16,
        (3*u^6-2*u^5+9*u^4+4*u^3+5*u^2-2*u-1)/16,
        (3*u^6-6*u^5+13*u^4-4*u^3-3*u^2+10*u+3)/16,
        (3*u^6-6*u^5+13*u^4+12*u^3-3*u^2-6*u+3)/16] := by
  funext i
  fin_cases i <;> norm_num [first,mix,uniform,positive,negative,adjacency,drive] <;> ring

private theorem low (u : ℂ) : output u 0 = factor u ^ 2 / 256 := by
  rw [output,first_eq]
  norm_num [mix,uniform,positive,negative,adjacency,drive,factor]
  ring

private theorem three_adjacent (u : ℂ) :
    output u 1 = -factor u * (5*u^6-10*u^5+3*u^4+4*u^3+11*u^2+6*u-3) / 256 := by
  rw [output,first_eq]
  norm_num [mix,uniform,positive,negative,adjacency,drive,factor]
  ring

private theorem two_adjacent (u : ℂ) :
    output u 2 = -factor u * (u^3-3*u^2+3*u+3) * (u^3+u^2+3*u-1) / 256 := by
  rw [output,first_eq]
  norm_num [mix,uniform,positive,negative,adjacency,drive,factor]
  ring

private theorem alternating (u : ℂ) :
    output u 4 = factor u * (3*u^6-6*u^5-3*u^4+12*u^3-19*u^2-6*u+3) / 256 := by
  rw [output,first_eq]
  norm_num [mix,uniform,positive,negative,adjacency,drive,factor]
  ring

/-- All four suboptimal classes vanish simultaneously at a root. -/
theorem output_vanish {u : ℂ} (h : factor u = 0) (i : Fin 5) (hi : i ≠ 3) :
    output u i = 0 := by
  fin_cases i
  · simpa [h] using low u
  · simpa [h] using three_adjacent u
  · simpa [h] using two_adjacent u
  · exact (hi rfl).elim
  · simpa [h] using alternating u

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six
