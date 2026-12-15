/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.GateVocabulary
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryDownwardTransfer

@[expose] public section

/-!
# The block order of the top downward gate

For the top gate on p. 26 of arXiv:quant-ph/0405098v2, the
listed spanning vectors put the first-phase pair before the
second-phase pair. In that order a lower-left block of
minus the adjoint reverses the phase of an actual S gate.
The clock transition of §4.3 instead applies the gate itself.
-/

set_option autoImplicit false
noncomputable section

open Matrix Complex
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.DownwardDirection

/-- The first slot in a source layout of two data rows and one round. -/
def topSlot : DownwardStep 2 1 := ⟨0, 0, by decide⟩

/-- A circuit using the library S gate at its top and identity at the two-row slot. -/
def phaseCircuit : ArrangedCircuit 2 1 where
  top := fun _ => ⟨phaseSFin, phaseSFin_unitary⟩
  adjacent := fun _ _ _ => 1

/-- A source computational coordinate whose top row carries bit one. -/
def phaseBits : CompBasis 2 := fun _ => 1

/-- On these prescribed before and after words the top downward term reads the (1,1) entry. -/
private theorem top_coeff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    DownwardStep.topTransfer topSlot.site A
      (placeBits topSlot.afterShape phaseBits) (placeBits topSlot.beforeShape phaseBits) = -A 1 1 := by
  classical
  simp only [DownwardStep.topTransfer, shape_place_bits]
  have hs := (topSlot.top_spectators_iff phaseBits phaseBits).mpr (fun _ _ => rfl)
  rw [ite_eq_left ⟨topSlot.phase_at_site.2, topSlot.phase_at_site.1, hs⟩]
  change -A ((placeBits (downShape topSlot.round.val (topSlot.row.val + 1)) phaseBits
      (topSlot.row, topSlot.round.castSucc)).bit)
      ((placeBits (downShape topSlot.round.val topSlot.row.val) phaseBits
        (topSlot.row, topSlot.round.castSucc)).bit) = _
  rw [topSlot.bit_at_column, topSlot.bit_at_column]
  rfl

/-- In the listed first-phase-then-second-phase order the printed lower-left block has entry +i.
The source forward S gate has entry −i at the very same admissible transition. -/
theorem top_order_phase_witness :
    let before := placeBits topSlot.beforeShape phaseBits
    let after := placeBits topSlot.afterShape phaseBits
    DownwardStep.topTransfer topSlot.site phaseSFinᴴ after before = I ∧
      topSlot.forwardTransfer phaseCircuit after before = -I := by
  have hS : phaseSFin 1 1 = I := rfl
  constructor
  · rw [top_coeff, Matrix.conjTranspose_apply, hS]
    simp
  · rw [DownwardStep.forwardTransfer, dite_eq_right (show ¬ 0 < topSlot.row.val by decide)]
    change DownwardStep.topTransfer topSlot.site phaseSFin _ _ = _
    rw [top_coeff, hS]

/-- The two readings are inequivalent even at the first slot, where the address is unambiguous. -/
theorem top_order_phase_ne :
    let before := placeBits topSlot.beforeShape phaseBits
    let after := placeBits topSlot.afterShape phaseBits
    DownwardStep.topTransfer topSlot.site phaseSFinᴴ after before ≠
      topSlot.forwardTransfer phaseCircuit after before := by
  dsimp only
  rw [top_order_phase_witness.1, top_order_phase_witness.2]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.DownwardDirection
