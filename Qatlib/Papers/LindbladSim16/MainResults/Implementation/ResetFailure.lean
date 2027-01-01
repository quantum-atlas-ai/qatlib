/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The claimed bound after Equation (118) fails throughout a punctured interval

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Reset
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.ReferenceError.RefTraceError
variable {δ : ℝ}
open Qatlib.Foundations.PureStateMath.BornBridge

namespace ResetExample

/-- The leading surplus exceeds the two controlled third-order errors. -/
theorem strict_surplus (ht : 0 < δ) (hs : δ ≤ 1/100) :
    Real.exp δ - 1 - δ ≤ δ^2/2 * (27/25) - (2*δ)^3 * (2/9) := by
  have h := scalar_tail ht.le (by linarith only [hs])
  have hb := mul_le_mul_of_nonneg_left hs (sq_nonneg δ)
  linarith only [h,hb,sq_nonneg δ]

/-- The bound fails for every normalized qubit input and all sufficiently small
positive times, with the first register initialized exactly as required. -/
theorem equation118 (ht : 0 < δ) (hs : δ ≤ 1/100)
    {x : QState (Fin 2)} (hx : Normalized x) :
    Real.exp δ - 1 - δ < ‖remainder δ x‖ :=
  (strict_surplus ht hs).trans_lt (estimate ht hs hx)

/-- No choice of a normalized remainder vector can satisfy both the printed
vector equation and its scalar budget. -/
theorem no_choice (ht : 0 < δ) (hs : δ ≤ 1/100)
    {x : QState (Fin 2)} (hx : Normalized x) :
    ¬ ∃ (s : ℝ) (y : QState (Fin 2 × Fin 3)), 0 ≤ s ∧ s ≤ Real.exp δ - 1 - δ ∧
      Normalized y ∧
        NormedSpace.exp (exponent off δ) *ᵥ (seed *ᵥ x) = seed *ᵥ x +
          exponent off δ *ᵥ (seed *ᵥ x) + (s:ℂ) • y := by
  rintro ⟨s,y,h₀,hb,hy,e⟩
  have h := equation118 ht hs hx
  simp only [remainder,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,
    e,add_sub_cancel_left] at h
  change Real.exp δ - 1 - δ < ‖(s:ℂ) • toEuclidean_fromVec y‖ at h
  rw [norm_smul,Complex.norm_of_nonneg h₀,(normalized_iff_norm_toEuclidean_fromVec y).mp hy,
    mul_one] at h
  exact (not_lt_of_ge hb) h

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
