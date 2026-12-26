/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.PortWord

@[expose] public section

/-!
# Renaming oracle ports

A subroutine can share named oracles with its caller or enter a larger
interface with extra ports. Replacing names leaves gates and call
directions intact. It pulls the binding and each price back along the
same map, which may also identify two ports.
-/

set_option autoImplicit false
noncomputable section

open Matrix

namespace Qatlib.Concepts.ProgramKit

variable {P Q I : Type*} [Fintype I] [DecidableEq I]

/-- Change the name of each oracle call and retain its direction. -/
def PortStep.relabel (f : P → Q) : PortStep P I → PortStep Q I
  | .gate V h => .gate V h
  | .forward p => .forward (f p)
  | .backward p => .backward (f p)

/-- Renaming a step agrees with precomposing its oracle binding. -/
theorem PortStep.matrix_relabel (f : P → Q) (U : Q → Matrix I I ℂ) (s : PortStep P I) :
    (s.relabel f).matrix U = s.matrix (U ∘ f) := by
  cases s <;> rfl

/-- Fixed gates still use the gate price after a port is renamed. -/
theorem PortStep.label_relabel (f : P → Q) (s : PortStep P I) :
    (s.relabel f).label = s.label.map f := by
  cases s <;> rfl

/-- Substitute port names throughout a word without changing the order of the steps. -/
def PortWord.relabel (f : P → Q) (w : PortWord P I) : PortWord Q I :=
  w.map (PortStep.relabel f)

/-- The renamed word has exactly the matrix of the original word under the induced binding. -/
theorem PortWord.matrix_relabel (f : P → Q) (U : Q → Matrix I I ℂ) (w : PortWord P I) :
    matrix U (relabel f w) = matrix (U ∘ f) w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change (s.relabel f).matrix U * matrix U (relabel f w) = s.matrix (U ∘ f) * matrix (U ∘ f) w
    rw [PortStep.matrix_relabel, ih]

/-- Pull the price of each call back through its new name. This holds for every price policy. -/
theorem PortWord.bill_relabel (f : P → Q) (price : Option Q → ℕ) (w : PortWord P I) :
    bill price (relabel f w) = bill (price ∘ Option.map f) w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change price (s.relabel f).label + bill price (relabel f w) =
      price (s.label.map f) + bill (price ∘ Option.map f) w
    rw [PortStep.label_relabel, ih]

end Qatlib.Concepts.ProgramKit
