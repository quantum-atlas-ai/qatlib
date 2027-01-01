/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Promise.Boundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact predicate-query count for promise search
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Promise

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open BHMTTh16 zoo_amplitude_amplification_known_a_exact

variable {N t : ℕ}


/-- Each mark instruction costs one query. The final label is validated once. -/
def evaluations (N t : ℕ) :=
  marksCount (design ((t:ℝ)/N)).2 + 1

theorem program_budget (a : ℝ) (hp : 0 < a) (hu : a ≤ 1) :
    1/sqrt a ≤ 2 * ((marksCount (design a).2 + 1:ℕ):ℝ) ∧
    ((marksCount (design a).2 + 1:ℕ):ℝ) ≤ (pi/2+2)/sqrt a := by
  rcases hu.eq_or_lt with rfl|h
  · norm_num [design,marksCount]
    linarith only [Real.pi_pos]
  obtain ⟨_,_,_,_,_,_,hl,hb⟩ := parameters a hp h
  simp only [design,ite_eq_right h.ne,promise_program_marks,Nat.cast_add,Nat.cast_one]
  constructor
  · linarith only [hl]
  · linarith only [hb,Nat.cast_nonneg (α:=ℝ) (iterations a)]

theorem query_order (hN : 0 < N) (ht : 0 < t) (hb : t ≤ N) :
    1/2 * sqrt ((N:ℝ)/t) ≤ (evaluations N t:ℝ) ∧
    (evaluations N t:ℝ) ≤ (pi/2+2)*sqrt ((N:ℝ)/t) := by
  obtain ⟨hp,hu⟩ := promise_probability_domain N t hN ht hb
  obtain ⟨hl,hr⟩ := program_budget _ hp hu
  have hi : sqrt ((N:ℝ)/t) = 1/sqrt ((t:ℝ)/N) := by
    rw [one_div,← Real.sqrt_inv,inv_div]
  unfold evaluations
  rw [hi,← mul_div_assoc (pi/2+2),mul_one]
  exact ⟨by linarith only [hl],hr⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Promise
