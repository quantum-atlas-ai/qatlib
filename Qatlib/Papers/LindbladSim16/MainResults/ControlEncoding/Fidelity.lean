/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Encoder
public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Approximation

@[expose] public section

/-!
# Control-state guarantee for the actual encoding matrix
-/

set_option autoImplicit false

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

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- Decode the output supported on matching pairs, extending it by
zero on high-weight words. -/
def unpack (z : J × A) (r h : ℕ)
    (U : Matrix (Small z.1 r h × Small z r h) (Small z.1 r h × Small z r h) ℂ)
    (a : Fin r → J × A) :=
  if ha : count z a ≤ h then U (address ⟨a,ha⟩,⟨a,ha⟩) (seed z r h) else 0

theorem decode_E (r h : ℕ) :
    unpack z r h (E R z r h) = decoded R z h := by
  funext a
  unfold unpack decoded
  split
  · exact E_column R z _
  · rfl

/-- The amplitude vanishes on an inconsistent pair, even
when the individual low-weight registers have unused addresses. -/
theorem support (j : Small z.1 r h) (a : Small z r h) (hj : j ≠ address a) :
    E R z r h (j,a) (seed z r h) = 0 := by
  rw [E_column,off_address R z _ _ hj]

theorem prepared (hc : R.coeff z.1 z.2 = 1) (hw : 1 ≤ R.weight)
    (ht : tail z (law R) r h ≤ η^2) :
    (∑ a, ‖beforeWord R z.1 z.2 a - unpack z r h (E R z r h) a‖^2) ≤ (2*η)^2 := by
  rw [decode_E]
  exact approximation R z hc hw ht

set_option synthInstance.maxSize 4096 in
/-- State preparation before the multiplexed operations in Section 4.5
has Euclidean error at most twice the target amplitude. -/
theorem prepare_error (L : Lists D m q) (ht : 0 ≤ t)
    (hs : r*(t*L.scale) ≤ Real.log 2) (hη : 0 < η) :
    let z := bypass m q
    let R := L.rows t
    (∑ a, ‖beforeWord R z.1 z.2 a - unpack z r (cutoff η) (E R z r (cutoff η)) a‖^2) ≤
      (2*η)^2 :=
  prepared (L.rows t) (bypass m q) (identity_branch L t) (L.weight_ge ht)
    (discarded L ht hs hη)

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
