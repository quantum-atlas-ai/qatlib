/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation.PoweredProgram
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic

/-!
# Controlled-unitary repetitions for phase estimation

[KayeLaflammeMosca2007], §7.2, Figs. 7.9–7.10. A controlled power of a general
device may be implemented by repeatedly applying the controlled device at
the same phase-register bit. The count changes if efficient powered
implementations are supplied separately, as in modular multiplication.
-/

@[expose] public section

namespace Qatlib.Papers.KayeLafMos07

open Qatlib.Papers.QAlgorithms97.MainResults.InterferencePattern
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation.PoweredProgram
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

private theorem conditional_pow {C I : Type} [Fintype C] [DecidableEq C] [Fintype I]
    [DecidableEq I] (A : C → Matrix I I ℂ) (k : ℕ) :
    (conditionalGate A) ^ k = conditionalGate (fun x => (A x) ^ k) := by
  let transport := Matrix.reindexRingEquiv ℂ (Equiv.prodComm I C)
  change (transport (Matrix.blockDiagonal A)) ^ k = transport (Matrix.blockDiagonal (A ^ k))
  rw [Matrix.blockDiagonal_pow, map_pow]

/-- A powered instruction is exactly the product of the indicated number of
primitive gates controlled by the same phase bit. No eigenstate assumption is needed. -/
theorem repeated_control_power {I : Type} [Fintype I] [DecidableEq I] (m : ℕ)
    (U : Matrix I I ℂ) (i : Fin m) :
    (conditionalGate (fun x : Reg m => if x i then U else 1)) ^ (2 ^ (m - 1 - i.val)) =
      powerMatrix m U i := by
  rw [conditional_pow, powerMatrix]
  congr 1
  funext x
  cases x i <;> simp

/-- Primitive-query charge for each instruction when powers are implemented
by sequential applications of the controlled unitary. Known gates are free of device calls. -/
def repeatedCalls {m : ℕ} : Instruction m → ℕ
  | .power i => 2 ^ (m - 1 - i.val)
  | .known _ => 0

/-- The executed QPE word uses m powered instructions, and sequential
implementation uses precisely 2^m−1 controlled-device calls. -/
theorem repeated_word_cost (m : ℕ) :
    deviceCalls (word m) = m ∧ ((word m).map repeatedCalls).sum = 2 ^ m - 1 := by
  refine ⟨(word_resources m).1, ?_⟩
  have hsum (s : ℕ) : (∑ j ∈ Finset.range s, 2 ^ j) + 1 = (2 : ℕ) ^ s := by
    induction s with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ, pow_succ]; omega
  simp only [word, List.map_append, List.map_map, List.sum_append]
  simp only [Function.comp_def, repeatedCalls, List.map_const', List.sum_replicate, nsmul_zero,
    zero_add, add_zero]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  change ∑ j : Fin m, (2 : ℕ) ^ (m - 1 - j.val) = 2 ^ m - 1
  rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℕ) ^ (m - 1 - j)),
    Finset.sum_range_reflect (fun j => (2 : ℕ) ^ j)]
  have := hsum m
  omega

end Qatlib.Papers.KayeLafMos07
