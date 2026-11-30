/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SemidirectHSP26.MainResults.BlockMeasurement

/-!
# One-copy discrimination for the reflection action modulo nine

The multiplier is the nonidentity reflection unit. Its order is two, while the
exponent register has four entries, so the witness has repeated Fourier fibers.
-/

open scoped BigOperators
open Qatlib.Papers.SemidirectHSP26.MainResults.BlockMeasurement

/-- The order-two reflection multiplier modulo nine. -/
private def reflection : (ZMod 9)ˣ := -1

/-- The reflection modulo nine is distinct from the identity unit. -/
private theorem reflection_ne_one : reflection ≠ 1 := by decide

/-- The reflection squares to the identity, even though four exponents are used. -/
private theorem reflection_prime_power : reflection ^ (2 ^ 1 : ℕ) = 1 := by decide

example : Function.Injective (fun r : Fin 2 => actionSum reflection (2 + r.val)) :=
  action_sum_injective_interval reflection (by decide) reflection_ne_one reflection_prime_power 2

example : ((Finset.univ : Finset (Fin 2)).image fun r => actionSum reflection r.val).card = 2 :=
  card_action_sum_labels reflection (by decide) reflection_ne_one reflection_prime_power

example : multiplicity 2 2 reflection (8 : ZMod 9) 8 ≤ 2 :=
  multiplicity_le_blocks reflection reflection (by decide) reflection_ne_one reflection_prime_power 2 8

example : multiplicity 2 2 reflection (8 : ZMod 9) 8 = 2 := by decide

example : ∑ d : ZMod 9, densityBlock 2 2 reflection 8 d =
    Matrix.diagonal (fun w => (multiplicity 2 2 reflection 8 w : ℂ) / (2 * 2)) :=
  sum_density_blocks 2 2 reflection 8

example : successTrace 2 2 reflection 4 = successTrace 2 2 reflection 7 := by
  rw [success_trace_eq, success_trace_eq]

example : (Nat.totient 9 : ℝ) * 2 / (9 : ℝ) ^ 2 ≤ successTrace 2 2 reflection 4 :=
  totient_lower_bound_success_trace reflection (by decide) reflection_ne_one reflection_prime_power
    (by decide) 4

#print axioms action_sum_injective_interval
#print axioms card_action_sum_labels
#print axioms multiplicity_le_blocks
#print axioms sum_density_blocks
#print axioms success_trace_eq
#print axioms totient_lower_bound_success_trace
