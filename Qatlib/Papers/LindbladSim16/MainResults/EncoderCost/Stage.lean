/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Amplify
public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Amplify

@[expose] public section

/-!
# Ordinary compilation of a pair of encoding changes around each selection
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.EncoderCost

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (bypass lookup Small)
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (access records LabelPair)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)

variable {b c n k g D m q r h : ℕ} {t : ℝ}

set_option synthInstance.maxSize 4096

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (Tagged global_sign)

variable {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (d : Fin D ≃ Reg n) {e : J × A ↪ Reg b} {i : J} {w : A}

/-- Attach the dilution qubit to the selected operation with both
control changes of basis. -/
theorem batch (hc : Compiles (pair e d.toEmbedding) (encodedRow R i w) g)
    (hs : R.weight^1 ≤ 4) :
    Compiles (pair (tape e 1) d.toEmbedding) (encodedBatch R i w 1) (1*g + denseCost 1) := by
  have hu := nonnegativePrepare_unitary _ false
    (amplitude_nonneg (dilution_nonneg R 1))
    (amplitude_sq (dilution_nonneg R 1) (dilution_le R hs))
  exact (hc.series 1).fresh ((dense digit (by decide) hu).left d.toEmbedding)

/-- A single physical stage pays for three calls, two actual checks
and the global sign of the oblivious amplification formula. -/
theorem stage (he : Tagged e i w)
    (hc : Compiles (pair e d.toEmbedding) (encodedRow R i w) g)
    (hp : 0 < R.weight) (hs : R.weight^1 ≤ 4) :
    Compiles (pair (tape e 1) d.toEmbedding)
      (full (encodedBatch R i w 1) (initial i w 1) (success w 1)) (fullCost g 1) := by
  have hv := batch R d hc hs
  have hu := hv.adjoint (batch_legal R i w hp hs)
  have hi := he.initial.left d.toEmbedding
  have hm := he.success.left d.toEmbedding
  have hg := (global_sign e).left d.toEmbedding
  rw [source_signs]
  exact Compiles.increase _ (hg.mul ((((hv.mul hi).mul hu).mul hm).mul hv)) (by
    unfold fullCost
    omega)

/-- The actual encoded amplifier has the desired output after
the ancillary trace. A single program initializes every work bit
from zero and discards the work only once after all repetitions. -/
theorem power (he : Tagged e i w)
    (hc : Compiles (pair e d.toEmbedding) (encodedRow R i w) g)
    (hp : 0 < R.weight) (hs : R.weight^1 ≤ 4) (k : ℕ) :
    Realized d (k*(b+1)) ((simulated R i w hp hs).map^k)
      (k*(b+1)+k*fullCost g 1) := by
  have hu := stage R d he hc hp hs
  have hr := realize_power _ (initial i w 1) d (tape e 1) hu k
  have ht := ControlEncoding.output R i w hp hs
  unfold Completion.raw at ht
  rw [ht,space_eq,space_eq,one_mul] at hr
  exact hr

end Qatlib.Papers.LindbladSim16.MainResults.EncoderCost
