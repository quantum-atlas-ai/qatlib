/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.AcceptedGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A scalar example in the actual repeated LCU circuit

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
variable {U P : Matrix H H ℂ} {V Y Z : Matrix H I ℂ} {c : ℝ} {n : ℕ}


set_option synthInstance.maxSize 4096

namespace Indication

/-- The Kraus Gram for the repeated identity-Hamiltonian example. -/
theorem scalar_effect {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∑ a : Fin n → Option (Fin 1),
      (word (scalar.kraus t) a)ᴴ * word (scalar.kraus t) a) =
        (((1+t^2)^n : ℝ) : ℂ) • (1 : Operator 2) := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique,word]
    simp
  | succ k ih =>
    rw [word_gram,ih]
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,← Finset.smul_sum]
    rw [Corrections.scalar_gram ht,smul_smul,pow_succ]
    push_cast
    rfl

/-- The same Gram matrix appears after the physical padding and ordering of the registers. -/
theorem ideal_scalar {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    let Z := columns (ideal (scalarLists.rows t) (zeroLabel 1 1) n)
    Zᴴ * Z = (((1+t^2)^n : ℝ) : ℂ) • (1 : Operator 2) := by
  have h := ideal_defect (scalarLists.rows t) (zeroLabel 1 1) n
  rw [Lists.rows_eq,scalar_spec,errorGram,scalar_effect ht] at h
  simpa only [sub_add_cancel] using congrArg (fun y : Operator 2 => y + 1) h

/-- A concrete physical dilation, initialized at its prescribed labels with the
success predicate that checks all indicators. -/
theorem scalar_prepared {t : ℝ} (ht : 0 ≤ t)
    (hw : (scalarLists.rows t).weight ^ n ≤ 4) :
    let R := scalarLists.rows t
    let z := zeroLabel 1 1
    Prepared (batch R none z n) (encodingFiber (I := Fin 2) (initial none z n))
      (columns (ideal R z n)) (indicator 2 (success z n)) := by
  intro R z
  have hp := scalarLists.weight_pos ht
  exact ⟨batch_unitary R none z hp hw,encodingFiber_isIsometry _,
    indicator_projector _ _,indicator_scaled _ _ _ (batch_branch R none z n hp)⟩

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
