/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Concepts.QuantumCircuit.ConeNoise.LatticeBounds
import Qatlib.Concepts.QuantumCircuit.ReversibleCopy.Bennett
import Qatlib.Concepts.SemidirectHSP.GroupActions.DihedralAction
import Qatlib.Concepts.SemidirectHSP.Measurement.PgmOptimality
meta import Qatlib.Concepts.QuantumCircuit.ReversibleCopy.Bennett

open Qatlib.Concepts.QuantumCircuit
open Qatlib.Concepts.SemidirectHSP
open scoped ComplexOrder

private def liftedIdentity : ℕ × ℕ × ℕ :=
  Bennett.lift (Equiv.refl (ℕ × ℕ)) (1, 2, 3)

example : liftedIdentity = (1, 2, 3) := rfl

/-- info: (1, 2, 3) -/
#guard_msgs in
#eval liftedIdentity

example (d : ℕ) : (ConeNoiseBounds.ball2 d).card ≤ (2 * d + 1) ^ 2 :=
  ConeNoiseBounds.ball2_card_le d

example (a : ZMod 2) : a = 0 ∨ a = 1 :=
  CyclicActions.zmod_two_cases a

example : Group (CyclicActions.DihedralSemidirect 5) := inferInstance

example {n : Type} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    (hS : S.PosSemidef) : Nonempty (PgmSupport.PGMRoot S) :=
  PgmOptimality.pgmRoot_exists hS
