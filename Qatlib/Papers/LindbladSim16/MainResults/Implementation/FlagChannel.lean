/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagFlow
public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Reference
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ChannelStructureKraus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ancilla initialization and deterministic readout on the full input space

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
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m q : ℕ} {A B : Operator D} {u t ε : ℝ}
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.RawChannelWord.CptpWordBound


namespace Padding

/-- Initialize the additional flag to zero. -/
def enter (D : ℕ) : QuantumChannel D (2*D) :=
  krausChannel (fun _ : Fin 1 => leg D 0) (by
    simp [KrausComplete,read_leg])

/-- Trace out the flag even when approximation errors populate the inactive sector. -/
def leave (D : ℕ) : QuantumChannel (2*D) D :=
  krausChannel (fun b : Fin 2 => (leg D b)ᴴ) (by
    simpa only [KrausComplete,Fin.sum_univ_two,conjTranspose_conjTranspose] using complete D)

/-- Exact upper-left inclusion formula. -/
theorem enter_apply (X : Operator D) : (enter D).map X = sector 0 X := by
  change krausMap (fun _ : Fin 1 => leg D 0) X = _
  rw [krausForm_krausMap _ X]
  simp only [Fin.sum_univ_one,sector]

/-- The readout keeps both diagonal blocks and never conditions on success. -/
theorem leave_apply (X : Operator (2*D)) :
    (leave D).map X = (leg D 0)ᴴ * X * leg D 0 + (leg D 1)ᴴ * X * leg D 1 := by
  change krausMap (fun b : Fin 2 => (leg D b)ᴴ) X = _
  rw [krausForm_krausMap _ X,Fin.sum_univ_two]
  simp only [conjTranspose_conjTranspose]

/-- Discarding the flag after an exact inclusion leaves the input unchanged. -/
theorem leave_sector (X : Operator D) : (leave D).map (sector 0 X) = X := by
  rw [leave_apply,extract]
  have h : (leg D 1)ᴴ * sector 0 X = 0 := by
    rw [sector,← Matrix.mul_assoc,← Matrix.mul_assoc,read_leg,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0),Matrix.zero_mul,Matrix.zero_mul]
  rw [h,Matrix.zero_mul,add_zero]

/-- Decode a simulation on the enlarged space without inspecting its input. -/
def decode (T : QuantumChannel (2*D) (2*D)) := (leave D).comp (T.comp (enter D))

/-- Equality of the recovered channel on arbitrary matrices. -/
theorem exact_channel (S : Spec D m) (hu : 0 < u) (ht : 0 ≤ t) :
    (decode ((raised S u).channel (t/u) (div_nonneg ht hu.le))).map = S.flow t ht := by
  ext X : 1
  change (leave D).map ((raised S u).flow (t/u) (div_nonneg ht hu.le) ((enter D).map X)) = _
  rw [enter_apply,evolution S hu,leave_sector]

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
