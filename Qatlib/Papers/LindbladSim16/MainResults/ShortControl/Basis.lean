/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ShortControl.Zero

@[expose] public section

/-!
# Conjugated reflections with a separately charged encoder
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ShortControl

open Matrix
open scoped Kronecker Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Wires
  (Moves source cellPrice Visible pad)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean
  (Has constants equals)

variable {I J : Type} {b c n k g D m q r h : ℕ}

variable [Fintype I] [DecidableEq I] {e : I ↪ Reg b}
    {E : Matrix I I ℂ}

/-- A change of basis contributes both its own cost and the cost
of its inverse. No gate complexity assumption on the basis is made. -/
theorem conjugate (hu : E ∈ Matrix.unitaryGroup _ ℂ)
    (hc : Compiles e E g) {p : I → Bool}
    (hm : Compiles (clean e (b*2)) (mark p) (checkPrice b)) :
    Compiles (clean e (b*2)) (E * mark p * Eᴴ) (2*g + checkPrice b) := by
  have he : Compiles (clean e (b*2)) E g :=
    Wires.place (Wires.place hc (suffix_place _ _)) (prefix_place _ _)
  exact Compiles.increase _ ((he.mul hm).mul (he.adjoint hu)) (by omega)

/-- Both changes of basis use the same actual encoder on the
indicator and purifier. This price is conditional on that program. -/
theorem conjugated [Fintype J] [DecidableEq J]
    (a : I ↪ Reg b) (d : J ↪ Reg c) (z : I) (w : J)
    {U : Matrix (I × J) (I × J) ℂ}
    (hu : U ∈ Matrix.unitaryGroup _ ℂ) (hc : Compiles (pair a d) U g) :
    let e := clean (pair a d) ((b+c)*2)
    Compiles e (U * mark (fun x => decide (x.1=z)) * Uᴴ) (2*g + checkPrice (b+c)) ∧
    Compiles e (U * mark (fun x => decide (x=(z,w))) * Uᴴ) (2*g + checkPrice (b+c)) :=
  ⟨conjugate hu hc (both a d z w).1,conjugate hu hc (both a d z w).2⟩

end Qatlib.Papers.LindbladSim16.MainResults.ShortControl
