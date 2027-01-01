/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotDevice.Access
public import Qatlib.Papers.LindbladSim16.MainResults.DyadicValue.Reconstruction
public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Padding

@[expose] public section

/-!
# Unitary lists indexed by component, bit plane, slot class and sign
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

/-- Real and imaginary parts share the address classes and use
opposite-sign pairs within each class. -/
abbrev Index (d n l : ℕ) := Bool × Fin (l+1) × Class d n × Bool

def count (d n l : ℕ) := Fintype.card (Index d n l)

theorem count_eq (d n l : ℕ) : count d n l = 4*(l+1)*d^2*(2*n+1) := by
  have he := LocalSlots.class_card d n
  change Fintype.card (Bool × Fin (l+1) × Class d n × Bool) = _
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,he]
  simp only [Fintype.card_fin,Fintype.card_bool]
  ring

def label (d n l : ℕ) := (Fintype.equivFin (Index d n l)).symm

/-- Each labeled operator uses its known magnitude bound. -/
def format : SlotDevice.Format J l := fun j => DyadicValue.bits (M j) l

abbrev device := SlotDevice.device v (format M l) T

/-- Coefficients are independent of the oracle instance. -/
def coefficient (x : Index d n l) : ℂ :=
  (axis x.1 * weight (M j) l x.2.1) * (1/2:ℂ)

/-- Each resulting gate is a signed permutation with local oracle access. -/
def gate (ω : Ω) (x : Index d n l) :=
  SlotDevice.word v (format M l) T j x.2.2.1 x.1 x.2.1 x.2.2.2 ω

def row (ω : Ω) : Terms D (count d n l) where
  coeff i := coefficient M l j (label d n l i)
  gate i := gate v M l T j ω (label d n l i)
  unitary _ := SlotDevice.unitary _ _ _ _ _ _ _ _ _

theorem sparse (ω : Ω) (i : Fin (count d n l)) :
    SparseLists.Sparse 1 ((row v M l T j ω).gate i) := by
  let x := label d n l i
  exact ((SlotDevice.plane (format M l) T j x.1 x.2.1 ω).unitary
    (LocalSlots.ports (T ω j).slots x.2.2.1.1) v x.2.2.1.2 x.2.2.2).2

end Qatlib.Papers.LindbladSim16.MainResults.SlotTerms
