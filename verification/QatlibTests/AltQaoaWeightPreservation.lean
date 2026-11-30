/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AltQAOAHad19.QuditMix.WeightPreservation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two-wire XY preservation checks

The exchange has a nonzero coefficient inside the one-hot sector, while evolution
under the two-wire Hamiltonian has zero amplitude into the vacuum sector.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.ProbabilityCore.DistributionAA (cubeHamming cubeSwap cube_hamming_eq_sum)
open Qatlib.Papers.AltQAOAHad19.QuditMix

/-- A single live qubit on the first wire. -/
private def firstBit (i : Fin 2) : Bool := decide (i = 0)

/-- A single live qubit on the second wire. -/
private def secondBit (i : Fin 2) : Bool := decide (i = 1)

/-- The XY exchange transfers the first occupied wire to the second with coefficient one. -/
example : xyExchange (0 : Fin 2) 1 secondBit firstBit = 1 := by
  have hswap : secondBit = cubeSwap firstBit 0 1 := by
    funext i
    fin_cases i <;> decide
  have hbits : firstBit 0 ≠ firstBit 1 := by decide
  simp [xyExchange, hbits, hswap]

/-- The true matrix exponential has no amplitude from a one-hot state to the vacuum. -/
example :
    NormedSpace.exp (Complex.I • xyMixer {((0 : Fin 2), 1)} (fun _ => 2))
      (fun _ => false) firstBit = 0 := by
  apply exp_xy_mixer_preserves_weight
  rw [cube_hamming_eq_sum, cube_hamming_eq_sum]
  norm_num [Fin.sum_univ_two, firstBit]
