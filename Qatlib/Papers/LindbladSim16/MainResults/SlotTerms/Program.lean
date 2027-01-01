/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotTerms.OneRow

@[expose] public section

/-!
# Charged controlled implementation of each list term
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SlotTerms

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots (Class)
open Qatlib.Papers.LindbladSim16.MainResults.SlotDevice (Input)
open Qatlib.Papers.LindbladSim16.MainResults.DyadicValue
  (weight axis axis_norm signed approximate)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

variable {D d n m b a : ℕ} {I J Ω : Type}
  (v : Fin D ≃ Reg n) (M : J → ℝ) (l : ℕ) (T : Ω → J → Input D d) (j : J)

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Native (pair)

/-- Every term can be applied conditionally using the same physical
register layout, including all input, query and work bits. -/
theorem program [Fintype I] [DecidableEq I] {e : I ↪ Reg b} {ctrl : I → Bool}
    (ht : SlotLogic.Test Ω e v ctrl a) (i : Fin (count d n l)) :
    Compiled (device v M l T)
      (fun _ => pair (SlotLogic.layout (device v M l T) e n a) v.toEmbedding)
      (fun ω => select (fun x => if ctrl x then (row v M l T j ω).gate i else 1))
      (SlotLogic.cost (device v M l T) b n a) := by
  let x := label d n l i
  exact SlotDevice.program v (format M l) T j ht x.2.2.1 x.1 x.2.1 x.2.2.2

/-- Expose the joint resource bound as a formula in the parameters,
independent of the matrix dimensions except through address width. -/
theorem gate_bound (b a : ℕ) :
    let k := a+4*(2*n+2*l+6)+(21*n+14)
    SlotLogic.cost (device v M l T) b n a =
      6*(Wires.cellPrice*k)+4*(2+(b+n)+k)+1 := by
  intro k
  rw [SlotLogic.cost,SlotLogic.budget,SlotDevice.cost]

end Qatlib.Papers.LindbladSim16.MainResults.SlotTerms
