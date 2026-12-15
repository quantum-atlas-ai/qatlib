/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.CircuitExport.Programs
public import Qatlib.Concepts.Circuit.Synthesis.CircuitExport.Semantics

@[expose] public section

/-! Expose the exact prepare–select–unprepare semantics and the disjoint branch layout. -/

namespace Qatlib.Concepts.CircuitExport

open Matrix Qatlib.Foundations.PureStateMath

/-- Transporting the width of a view is equivalent to transporting the placed operator back. -/
private theorem place_cast {n width width' : Nat} (eq : width = width')
    (view : View n width) (U : Operator width') :
    (cast (congrArg (View n) eq) view).place U = view.place (cast (congrArg Operator eq.symm) U) := by
  cases eq
  rfl

/-- The selector and branch wire lists are disjoint at every target and signal width. -/
theorem lchs_selector_disjoint (target signal : Nat) (i : Fin 2) (j : Fin (target + signal)) :
    lchsSelectorView target signal i ≠ lchsBranchView target signal j := by
  intro same
  have numbers := congrArg Fin.val same
  change target + i.val = (if j.val < target then j.val else j.val + 2) at numbers
  have := i.isLt
  split at numbers <;> omega

/-- A branch operation preserves the selector value, including for arbitrary slot bindings. -/
theorem lchs_branch_preserves_selector (target signal : Nat)
    (bindings : Bindings (lchsSlots target signal)) (index : Fin 4)
    (row col : Reg (target + (2 + signal)))
    (changed : row ∘ lchsSelectorView target signal ≠ col ∘ lchsSelectorView target signal) :
    (lchsBranch target signal index).matrix bindings row col = 0 := by
  have width : (lchsSlots target signal)[lchsSlotIndex target signal index].width = target + signal := by
    simp [lchsSlotIndex, lchsSlots, Slot.width]
  let U : Operator (target + signal) := cast (congrArg Operator width) (bindings (lchsSlotIndex target signal index))
  have placed : (lchsBranch target signal index).matrix bindings = (lchsBranchView target signal).place U := by
    exact place_cast width.symm _ _
  rw [placed]
  have notSpectators : ¬ (∀ i, i ∉ Set.range (lchsBranchView target signal) → row i = col i) := by
    intro agrees
    apply changed
    funext wire
    exact agrees (lchsSelectorView target signal wire) (fun ⟨j, equal⟩ =>
      lchs_selector_disjoint target signal wire j equal.symm)
  classical
  simp only [View.place, ite_eq_right notSpectators]

/-- The generated LCHS program is exactly the coherent SELECT between PREPARE and its adjoint. -/
theorem lchs_matrix (target signal : Nat) (bindings : Bindings (lchsSlots target signal)) :
    let selector := lchsSelectorView target signal
    let prepare := (lchsPrepare (slots := lchsSlots target signal) (selector 0) (selector 1)).matrix bindings
    (lchs target signal).matrix bindings =
      prepareᴴ * (lchsSelect target signal).matrix bindings * prepare := by
  simp only [lchs, Circuit.ofList, Circuit.matrix, one_mul]

end Qatlib.Concepts.CircuitExport
