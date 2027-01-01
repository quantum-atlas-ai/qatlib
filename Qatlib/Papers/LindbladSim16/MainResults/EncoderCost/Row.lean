/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.EncoderCost.Stage
public import Qatlib.Papers.LindbladSim16.MainResults.TwoWord.Bound

@[expose] public section

/-!
# An explicit encoder obligation for the actual h-layer row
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

variable {u : ℕ} (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : ProductLists d L)

/-- The supplied price must implement E on the entire compressed
control space on this very layout, with no residual garbage. -/
def Fits (t : ℝ) (r h u : ℕ) :=
  Compiles (TwoWord.layout L t r h) (E (L.rows t) (bypass m q) r h) u

/-- A finite unconditional synthesis exists. The dense estimate
does not claim the linear encoder price printed on page 19. -/
theorem fallback (t : ℝ) (r h : ℕ) :
    Fits L t r h (denseCost (TwoWord.bits m q r h)) :=
  dense _ (by unfold TwoWord.bits; omega)
    (E_unitary (L.rows t) (bypass m q) rfl r h)

include hp

/-- The physical row performs E, the ordered h selections and E
inverse. Both visits to the same encoding are charged. -/
theorem row (he : Fits L t r h u) :
    Compiles (pair (TwoWord.layout L t r h) d.toEmbedding)
      (encoded (L.rows t) (bypass m q) r h)
      (2*u+h*TwoWord.price n m q) := by
  unfold Fits at he
  have hu := E_unitary (L.rows t) (bypass m q) rfl r h
  have h₁ := he.left d.toEmbedding
  have h₂ := (he.adjoint hu).left d.toEmbedding
  have h₃ := TwoWord.layers L t d hp r h
  exact Compiles.increase _ ((h₂.mul h₃).mul h₁) (by omega)

/-- As a call to the repeated amplifier the logical operation is
exactly the encoded row, on every input and padding label. -/
theorem input (he : Fits L t r h u) :
    let R := L.rows t
    let z := bypass m q
    let C := Truncation.compressed R z r h
    Compiles (pair (TwoWord.layout L t r h) d.toEmbedding)
      (encodedRow C (Truncation.vacant z.1 r h) (Truncation.vacant z r h))
      (2*u+h*TwoWord.price n m q) := by
  have hh := row L d hp he
  rw [encoded_network (L.rows t) (bypass m q) rfl rfl] at hh
  exact hh

end Qatlib.Papers.LindbladSim16.MainResults.EncoderCost
