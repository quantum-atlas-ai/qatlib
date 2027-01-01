/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Promise.Witness
public import Qatlib.Papers.AmpEstBrass00.MainResults.Promise.Queries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 16 with an explicit distribution on verified outputs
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


/-- For each feasible nonzero promised size, the same preparation and
program serve both cases. Reporting one verified witness is uniform
on the marked set in the positive case. The verification itself adds
one predicate evaluation to the phase instructions of the word. -/
theorem theorem16 (hN : 0 < N) (ht : 0 < t) (hb : t ≤ N)
    (S : Finset (Fin N)) (hp : S.card = 0 ∨ S.card = t) :
    (∑ i, read (output hN S t) i) = 1 ∧
    probability hN S t none = (if S.card = 0 then 1 else 0) ∧
    (∀ i, probability hN S t (some i) = if i ∈ S then 1 / (t:ℝ) else 0) ∧
    1/2 * sqrt ((N:ℝ)/t) ≤ (evaluations N t:ℝ) ∧
    (evaluations N t:ℝ) ≤ (pi/2+2)*sqrt ((N:ℝ)/t) := by
  refine ⟨(read_total _).trans (normalized hN ht hb S hp),?_,?_,query_order hN ht hb⟩
  · rcases hp with h|h
    · rw [ite_eq_left h,card_eq_zero.mp h]
      exact reject_empty hN ht hb
    · rw [ite_eq_right (show S.card ≠ 0 from h.symm ▸ ht.ne')]
      exact no_reject hN ht S h
  · intro i
    rcases hp with h|h
    · rw [card_eq_zero.mp h]
      simp [probability,validate]
    · exact witness hN ht S h i

end Qatlib.Papers.AmpEstBrass00.MainResults.Promise
