/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.DirectedSearchPlane
public import Qatlib.Papers.FixedPntSrch05.MainResults.DirectedSearchFlag
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual early-exit probabilities for directed search

[Tulsi et al., Section 4](https://arxiv.org/pdf/quant-ph/0505007v1)
give the contribution of each flag measurement to the deterministic
part of the output. These terms are Born probabilities of the global
continued branch followed by the actual second-ancilla measurement.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace Qatlib.Papers.FixedPntSrch05.MainResults

/-- The actual probability of the first early exit with the source initialization. -/
theorem directed_first_stop_mass {I : Type} [Fintype I] [DecidableEq I]
    (ψ : I → ℝ) (tag : I) (ε : ℝ) (hmark : (ψ tag)^2 = (1-ε)/2) :
    (∑ i, Complex.normSq
      (ApplyGate (directedFlagOracle tag) (directedFlagInput (fun j => (ψ j : ℂ))) (i,true))) =
      (1-ε)/2 := by
  rw [directed_flag_stop_mass, Complex.normSq_ofReal, ← pow_two, hmark]

/-- The actual probability of exiting at the next flag measurement after
`k+1` previous continued steps. The branch state retains its accumulated norm. -/
theorem directed_later_stop_mass {I : Type} [Fintype I] [DecidableEq I]
    (ψ : I → ℝ) (tag : I) (b ε : ℝ) (k : ℕ) (hb : b ≠ 0)
    (hunit : ∑ i, ψ i ^ 2 = 1) (hmark : (ψ tag)^2 = (1-ε)/2)
    (hbias : b^2 = (1+ε)/2) :
    (∑ i, Complex.normSq
      (ApplyGate (directedFlagOracle tag)
        (directedFlagInput (fun j => ((((registerContinue ψ tag)^[k+1]) ψ j) : ℂ))) (i,true))) =
      ((1+ε)/2)*(1-ε^2)*ε^(2*k) := by
  have hrem : b^2 = 1 - (ψ tag)^2 := by rw [hbias, hmark]; ring
  have hcoef : 2*b^2-1 = ε := by rw [hbias]; ring
  rw [directed_flag_stop_mass, Complex.normSq_ofReal, ← pow_two]
  change (((registerContinue ψ tag)^[k+1]) ψ tag)^2 = _
  rw [register_continue_iterate ψ tag b (k+1) hb hunit hrem]
  rw [show searchPlaneLift ψ tag b (((continueSearch (ψ tag) b)^[k+1]) ![ψ tag,b]) tag =
      (((continueSearch (ψ tag) b)^[k+1]) ![ψ tag,b]) 0 by simp [searchPlaneLift]]
  rw [Function.iterate_succ_apply', continued_branch_amplitudes]
  change (2 * ψ tag * b * (((continueSearch (ψ tag) b)^[k]) ![ψ tag,b]) 1)^2 = _
  rw [continued_branch_amplitude_iterate, hcoef, Nat.mul_comm 2 k, pow_mul]
  calc
    _ = 4 * (ψ tag)^2 * (b^2)^2 * (ε^k)^2 := by ring
    _ = _ := by rw [hmark, hbias]; ring

end Qatlib.Papers.FixedPntSrch05.MainResults
