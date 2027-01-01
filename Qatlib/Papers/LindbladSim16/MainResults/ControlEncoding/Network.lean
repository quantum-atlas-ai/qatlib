/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Amplify

@[expose] public section

/-!
# Ordered h-layer implementation with the same encoder on both ends
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Completion
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (LabelPair access records)

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- Original phased operations in chronological order, with an
identity in each unused slot. The matrix product runs right to left. -/
def selections (r h : ℕ) :=
  List.ofFn fun i : Fin h =>
    select fun x : LabelPair z r h => access R (records R z x i.rev)

theorem selections_length (r h : ℕ) : (selections R z r h).length = h := List.length_ofFn

theorem selections_legal {U} (hu : U ∈ selections R z r h) :
    U ∈ Matrix.unitaryGroup _ ℂ := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  refine select_unitary _ fun x => ?_
  rw [access]
  split
  · exact phaseAbsorbed_unitary _ _ (R.unitary _) _
  · exact R.unitary _ _

theorem selections_prod (hc : R.coeff z.1 z.2 = 1) (hg : R.gate z.1 z.2 = 1)
    (r h : ℕ) :
    (selections R z r h).prod = select (table (compressed R z r h)) := by
  rw [selections,select_prod]
  refine congrArg select (funext fun x => ?_)
  rw [Addressed.reverse_records (fun i => access R (records R z x i)),
    ← Addressed.word_list]
  exact Addressed.records_eq R z hc hg x

/-- One traversal of the low-weight circuit, using only E, E inverse
and h original phased selection layers. -/
def encoded (r h : ℕ) : Gate (LabelPair z r h) D :=
  prepareRegister (E R z r h)ᴴ * (selections R z r h).prod * prepareRegister (E R z r h)

theorem encoded_network (hc : R.coeff z.1 z.2 = 1) (hg : R.gate z.1 z.2 = 1)
    (r h : ℕ) :
    encoded R z r h =
      encodedRow (compressed R z r h) (vacant z.1 r h) (vacant z r h) := by
  rw [encoded,selections_prod R z hc hg]
  rfl

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
