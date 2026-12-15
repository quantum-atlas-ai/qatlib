/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Instruments.RealMeasurement.KrausChannels.ChannelComposition
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Real qubit Kraus maps with a qubit reference

The map on the second factor uses the explicit real matrix I₂ ⊗ A on
flattened coordinates. Each congruence and its finite sum preserve
quadratic-form nonnegativity on the two-qubit matrix input.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open scoped BigOperators

namespace Qatlib.Concepts.RealMeasurement
namespace ChannelCompletelyPositive

open ChannelComposition
open QuantumChannelKraus
open PovmAxioms
open ProjectiveMeasurementAxioms

/-- First and second binary coordinates of a flattened `Fin 4` index. -/
def hi4 (i : Fin 4) : Fin 2 :=
  ⟨i.val / 2, by have := i.isLt; omega⟩

/-- The second binary coordinate of a flattened two-qubit index. -/
def lo4 (i : Fin 4) : Fin 2 :=
  ⟨i.val % 2, by have := i.isLt; omega⟩

/-- The explicit `I₂ ⊗ A` matrix on the flattened `Fin 4` basis. -/
noncomputable def kronIdentity (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if hi4 i = hi4 j then A (lo4 i) (lo4 j) else 0

/-- Partial action of the one-qubit matrix `A` on the second tensor factor. -/
noncomputable def idApply (A : Matrix (Fin 2) (Fin 2) ℝ)
    (ρ : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  kronIdentity A * ρ * (kronIdentity A).transpose

/-- Conjugation by an arbitrary real square matrix preserves PSD. -/
theorem conjugate_psd {n : Nat} (M : Matrix (Fin n) (Fin n) ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℝ) (hρ : IsPSD ρ) :
    IsPSD (M * ρ * M.transpose) := by
  intro x
  have h := hρ (M.transpose.mulVec x)
  have heq :
      qinner x ((M * ρ * M.transpose).mulVec x) =
        qinner (M.transpose.mulVec x)
          (ρ.mulVec (M.transpose.mulVec x)) := by
    calc
      qinner x ((M * ρ * M.transpose).mulVec x)
          = qinner x (M.mulVec ((ρ * M.transpose).mulVec x)) := by
            rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = qinner (M.transpose.mulVec x)
            ((ρ * M.transpose).mulVec x) :=
            qinner_mulVec_transpose M x ((ρ * M.transpose).mulVec x)
      _ = qinner (M.transpose.mulVec x)
            (ρ.mulVec (M.transpose.mulVec x)) := by
            rw [Matrix.mulVec_mulVec]
  rw [heq]
  exact h

/-- The partial action of any one-qubit matrix preserves PSD on the
two-qubit test space. -/
theorem idApply_psd {A : Matrix (Fin 2) (Fin 2) ℝ}
    {ρ : Matrix (Fin 4) (Fin 4) ℝ} (hρ : IsPSD ρ) :
    IsPSD (idApply A ρ) :=
  conjugate_psd (kronIdentity A) ρ hρ

/-- A finite sum of PSD matrices is PSD. -/
theorem isPSD_sum {m n : Nat} (E : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hE : ∀ i, IsPSD (E i)) : IsPSD (∑ i, E i) := by
  intro x
  rw [Matrix.sum_mulVec, qinner_sum]
  exact Finset.sum_nonneg (fun i _ => hE i x)

/-- A one-qubit Kraus channel, acting only on the second factor, preserves
PSD on the two-qubit test space.  This is the finite real `id ⊗ Φ` CP test;
Kraus completeness is not needed for this PSD statement. -/
theorem channelMap_CP_2qubit {k : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (ρ : Matrix (Fin 4) (Fin 4) ℝ) (hρ : IsPSD ρ) :
    IsPSD (∑ i, idApply (A i) ρ) := by
  apply isPSD_sum
  intro i
  exact idApply_psd hρ

end ChannelCompletelyPositive
end Qatlib.Concepts.RealMeasurement
