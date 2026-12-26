/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.PortWord

@[expose] public section

/-!
# Transport priced instructions along a register equivalence

Fixed gates change coordinates. Oracle labels and directions stay the
same. A transported word can therefore be used in an outer program whose
registers are arranged differently.
-/

set_option autoImplicit false
noncomputable section

open Matrix

namespace Qatlib.Concepts.ProgramKit

variable {P I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

namespace PortStep

/-- Changing both matrix indices by the same equivalence preserves unitarity. -/
theorem legal_reindex (e : I ≃ K) {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ) :
    Matrix.reindex e e U ∈ unitaryGroup K ℂ := by
  have hs : star (Matrix.reindex e e U) = Matrix.reindex e e (star U) := rfl
  rw [mem_unitaryGroup_iff', hs]
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  change f (star U) * f U = 1
  rw [← map_mul, mem_unitaryGroup_iff'.mp hU, map_one]

/-- Transport a gate and leave a named call unchanged. -/
def rewire (e : I ≃ K) : PortStep P I → PortStep P K
  | .gate U hU => .gate (Matrix.reindex e e U) (legal_reindex e hU)
  | .forward p => .forward p
  | .backward p => .backward p

/-- Evaluation in the new coordinates transports the resulting matrix. -/
theorem matrix_rewire (e : I ≃ K) (U : P → Matrix I I ℂ) (s : PortStep P I) :
    (s.rewire e).matrix (fun p => Matrix.reindex e e (U p)) =
      Matrix.reindex e e (s.matrix U) := by
  cases s <;> rfl

/-- Rewiring leaves the price label unchanged. -/
theorem label_rewire (e : I ≃ K) (s : PortStep P I) :
    (s.rewire e).label = s.label := by
  cases s <;> rfl

end PortStep

namespace PortWord

/-- Change the register layout of a whole word. -/
def rewire (e : I ≃ K) (w : PortWord P I) : PortWord P K := w.map (PortStep.rewire e)

/-- Evaluation commutes with a layout change, including for inverse calls. -/
theorem matrix_rewire (e : I ≃ K) (U : P → Matrix I I ℂ) (w : PortWord P I) :
    matrix (fun p => Matrix.reindex e e (U p)) (rewire e w) =
      Matrix.reindex e e (matrix U w) := by
  induction w with
  | nil => exact (map_one (Matrix.reindexAlgEquiv ℂ ℂ e)).symm
  | cons s w ih =>
    change (s.rewire e).matrix (fun p => Matrix.reindex e e (U p)) *
      matrix (fun p => Matrix.reindex e e (U p)) (rewire e w) = _
    rw [PortStep.matrix_rewire, ih]
    exact (map_mul (Matrix.reindexAlgEquiv ℂ ℂ e) (s.matrix U) (matrix U w)).symm

/-- Every price schedule is invariant under register equivalences. -/
theorem bill_rewire (e : I ≃ K) (price : Option P → ℕ) (w : PortWord P I) :
    bill price (rewire e w) = bill price w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change price (s.rewire e).label + bill price (rewire e w) = _
    rw [PortStep.label_rewire, ih]
    rfl

end PortWord
end Qatlib.Concepts.ProgramKit
