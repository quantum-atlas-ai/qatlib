/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.PortWord
public import Qatlib.Concepts.Linear.Access.Lcu.SelectProduct

@[expose] public section

/-!
# Compile a finite selection into individually controlled calls

A branch label paired with an oracle label names a controlled port.
Executing the controlled branch words in sequence implements the block
diagonal matrix, including for superpositions of labels. Under this
implementation the cost is a sum over the branches.
-/

set_option autoImplicit false
noncomputable section

open Matrix

open Qatlib.Concepts.BlockEncoding.LCU

namespace Qatlib.Concepts.ProgramKit

variable {P J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- The controlled provider for an oracle family. -/
def controlledPorts (J : Type*) [DecidableEq J] (U : P → Matrix I I ℂ) :
    J × P → Matrix (J × I) (J × I) ℂ := fun q => onLabel q.1 (U q.2)

/-- The controlled family can be bound to a unitary program. -/
theorem controlledPorts_unitary (J : Type*) [Fintype J] [DecidableEq J]
    {U : P → Matrix I I ℂ} (hU : ∀ p, U p ∈ unitaryGroup I ℂ) (q : J × P) :
    controlledPorts J U q ∈ unitaryGroup (J × I) ℂ :=
  onLabel_unitary q.1 (hU q.2)

namespace PortStep

/-- Control a gate or an oracle call on the same label. -/
def control (a : J) : PortStep P I → PortStep (J × P) (J × I)
  | .gate V hV => .gate (onLabel a V) (onLabel_unitary a hV)
  | .forward p => .forward (a,p)
  | .backward p => .backward (a,p)

/-- An inverse call controls the adjoint on the selected branch. -/
theorem matrix_control (a : J) (U : P → Matrix I I ℂ) (s : PortStep P I) :
    (s.control a).matrix (controlledPorts J U) = onLabel a (s.matrix U) := by
  cases s with
  | backward p => exact onLabel_conjTranspose a (U p)
  | _ => rfl

/-- A controlled call remembers its branch, and a fixed gate stays fixed. -/
theorem label_control (a : J) (s : PortStep P I) :
    (s.control a).label = s.label.map (Prod.mk a) := by
  cases s <;> rfl

end PortStep

namespace PortWord

/-- Control the whole word on one label, preserving the product order. -/
def control (a : J) (w : PortWord P I) : PortWord (J × P) (J × I) :=
  w.map (PortStep.control a)

/-- A controlled product acts as the identity on every other label. -/
theorem matrix_control (a : J) (U : P → Matrix I I ℂ) (w : PortWord P I) :
    matrix (controlledPorts J U) (control a w) = onLabel a (matrix U w) := by
  induction w with
  | nil => exact (onLabel_one a).symm
  | cons s w ih =>
    change (s.control a).matrix _ * matrix _ (control a w) = _
    rw [PortStep.matrix_control, ih, onLabel_mul]
    rfl

/-- Charge the branch-specific port prices to the original word. -/
theorem bill_control (price : Option (J × P) → ℕ) (a : J) (w : PortWord P I) :
    bill price (control a w) = bill (fun p => price (p.map (Prod.mk a))) w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change price (s.control a).label + bill price (control a w) = _
    rw [PortStep.label_control, ih]
    rfl

/-- Lay out controlled words in the specified order. The labels can be a subset. -/
def branches (w : J → PortWord P I) (js : List J) : PortWord (J × P) (J × I) :=
  js.flatMap (fun j => control j (w j))

/-- Each label that occurs exactly once gets its selected matrix. Omitted labels act trivially. -/
theorem matrix_branches (U : P → Matrix I I ℂ) (w : J → PortWord P I)
    (js : List J) (h : js.Nodup) :
    matrix (controlledPorts J U) (branches w js) =
      select (fun j => if j ∈ js then matrix U (w j) else 1) := by
  induction js with
  | nil => simp only [branches, List.flatMap_nil, matrix, List.not_mem_nil, ite_false, select_one]
  | cons a js ih =>
    rw [List.nodup_cons] at h
    change matrix _ (control a (w a) ++ branches w js) = _
    rw [matrix_append, matrix_control, ih h.2, onLabel, select_mul]
    congr 1
    funext j
    by_cases hj : j = a
    · simp [hj, h.1]
    simp [hj]

/-- The cost includes repeated labels if the caller supplies them. -/
theorem bill_branches (price : Option (J × P) → ℕ) (w : J → PortWord P I) (js : List J) :
    bill price (branches w js) =
      (js.map fun j => bill (fun p => price (p.map (Prod.mk j))) (w j)).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change bill price (control j (w j) ++ branches w js) = _
    rw [bill_append, bill_control, ih, List.map_cons, List.sum_cons]

/-- Implement a coherent selection by visiting all labels once. -/
def multiplex (w : J → PortWord P I) : PortWord (J × P) (J × I) :=
  branches w Finset.univ.toList

/-- Controlling and concatenating the words implements the complete SELECT matrix. -/
theorem matrix_multiplex (U : P → Matrix I I ℂ) (w : J → PortWord P I) :
    matrix (controlledPorts J U) (multiplex w) = select (fun j => matrix U (w j)) := by
  rw [multiplex, matrix_branches U w _ (Finset.nodup_toList _)]
  simp

/-- Gate counts and arbitrary weights on controlled ports add across labels. -/
theorem bill_multiplex (price : Option (J × P) → ℕ) (w : J → PortWord P I) :
    bill price (multiplex w) =
      ∑ j, bill (fun p => price (p.map (Prod.mk j))) (w j) := by
  rw [multiplex, bill_branches, Finset.sum_map_toList]

end PortWord
end Qatlib.Concepts.ProgramKit
