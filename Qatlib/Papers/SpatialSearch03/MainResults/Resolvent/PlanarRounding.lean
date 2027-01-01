/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.WindingInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The additive constant in (42) rounds to the reported value

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

theorem log_correction_interval :
    -0.035169 < (eulerMascheroniConstant + log 2 / 2 - log π)/(2*π) ∧
    (eulerMascheroniConstant + log 2 / 2 - log π)/(2*π) < -0.035124 := by
  have hp : 0 < 2*π := by positivity
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  obtain ⟨h1,h2⟩ := harmonic_interval
  obtain ⟨h3,h4⟩ := log_pi_interval
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,pi_gt_d6,pi_lt_d6]

/-- Interval arithmetic for the exact constant, including every omitted
term of the exponential series. -/
theorem planarAdditive_interval : 0.048755 < planarAdditive ∧ planarAdditive < 0.048837 := by
  rw [planarAdditive_explicit]
  change 0.048755 < 1/12 + (eulerMascheroniConstant + log 2/2 - log π)/(2*π) +
    windingConstant ∧ 1/12 + (eulerMascheroniConstant + log 2/2 - log π)/(2*π) +
      windingConstant < 0.048837
  obtain ⟨hl,hr⟩ := log_correction_interval
  constructor <;> linarith [windingConstant_lower,windingConstant_upper]

/-- The reported value A in (42) is correct within
half of a unit in the last printed decimal place. -/
theorem planarAdditive_rounding : |planarAdditive - 0.0488| < 0.00005 := by
  rw [abs_lt]
  obtain ⟨h1,h2⟩ := planarAdditive_interval
  constructor <;> linarith

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
