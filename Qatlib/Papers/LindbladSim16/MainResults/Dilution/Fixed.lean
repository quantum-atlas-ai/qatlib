/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Dilution.Rotation

@[expose] public section

/-!
# The encoded program with the original uncompressed dilution angle
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Dilution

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
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Addressed (LabelPair)

set_option synthInstance.maxSize 4096

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- The h selections between E and its inverse, on the same
one-word register used by the low-weight program. -/
def route (r h : ℕ) : Gate (Fin 1 → LabelPair z r h) D :=
  series (encodedRow (compressed R z r h) (vacant z.1 r h) (vacant z r h)) 1

theorem route_unitary (hc : R.coeff z.1 z.2 = 1) (r h : ℕ) :
    route R z r h ∈ Matrix.unitaryGroup _ ℂ :=
  series_unitary (encoded_unitary _ _ _ (compressed_pos R z hc r h)) _

/-- The additional control qubit has precisely the same rotation
as in the complete program before the Hamming cutoff. -/
def fixedBatch (r h : ℕ) :=
  fresh (route R z r h) (dilute D (R.root^r/2))

theorem fixed_unitary (hc : R.coeff z.1 z.2 = 1) (hw : R.weight^r ≤ 4) (h : ℕ) :
    fixedBatch R z r h ∈ Matrix.unitaryGroup _ ℂ :=
  fresh_unitary (route_unitary R z hc r h)
    (dilute_unitary _ (dilution_nonneg R r) (dilution_le R hw))

/-- The physical output with the two original tests, the encoded
basis change and the unchanged dilution qubit. -/
def fixed (hc : R.coeff z.1 z.2 = 1) (hw : R.weight^r ≤ 4) (h : ℕ) :=
  Circuit.output _ (fixed_unitary R z hc hw h)
    (initial (vacant z.1 r h) (vacant z r h) 1) (success (vacant z r h) 1)

theorem fixed_close (hc : R.coeff z.1 z.2 = 1) (hw : R.weight^r ≤ 4)
    (hη : 0 ≤ η) (ht : tail z (law R) r h ≤ η^2) :
    finiteDiamondNorm ((fixed R z hc hw h).map - (channel R z hc h hw).map) ≤
      ENNReal.ofReal (10*η) := by
  let C := compressed R z r h
  let j := vacant z.1 r h
  let a := vacant z r h
  have he := ControlEncoding.output C j a (compressed_pos R z hc r h)
    (compressed_le R z h hw)
  rw [channel,← he]
  exact transfer (fun _ : Fin 1 => (j,a)) (route_unitary R z hc r h)
    (success a 1) (dilution_nonneg R r) (dilution_le R hw)
    (dilution_nonneg C 1) (dilution_le C (compressed_le R z h hw)) hη
    (angle_distance R z hw ht)

end Qatlib.Papers.LindbladSim16.MainResults.Dilution
