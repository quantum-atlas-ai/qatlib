/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.CountedBellTeleportation
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# The classical record after qubit teleportation

[NielsenChuang2010], Fig. 1.13 and Eqs. (1.29)–(1.36). Assemble all four
corrected measurement branches into a classical-quantum state while
allowing the input qubit to be entangled with a reference. The two
recorded bits factor from the recovered joint state.
-/

@[expose] public section

namespace Qatlib.Papers.NielsenChuang10

open Matrix Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open scoped Kronecker

/-- Keeping the two communicated bits as a classical register gives the
tensor product of the input-reference matrix and the uniform four-point
record, for the actual counted feed-forward circuit. -/
theorem recovered_record_factors (R : ℕ) (ρ : Matrix (Fin 2 × Fin R) (Fin 2 × Fin R) ℂ) :
    blockDiagonal (fun o : Bool × Bool => tensorLeft (teleportActualBranchMap o) ρ) =
      ρ ⊗ₖ ((1 / 4 : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) := by
  ext ⟨i, o⟩ ⟨j, p⟩
  rw [blockDiagonal_apply', kronecker_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hop : o = p
  · subst p
    rw [ite_eq_left rfl, (bell_actual_program_reference_recovery R ρ o).1, Matrix.smul_apply]
    simp [mul_comm]
  · simp [hop]

/-- Any subset of classical outcomes, including one-bit coarse grainings,
has unnormalized corrected reference state equal to its cardinality over
four times the input. -/
theorem record_event_state (R : ℕ) (ρ : Matrix (Fin 2 × Fin R) (Fin 2 × Fin R) ℂ)
    (S : Finset (Bool × Bool)) :
    ∑ o ∈ S, tensorLeft (teleportActualBranchMap o) ρ = ((S.card : ℂ) / 4) • ρ := by
  simp_rw [(bell_actual_program_reference_recovery R ρ _).1]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  ring

end Qatlib.Papers.NielsenChuang10
