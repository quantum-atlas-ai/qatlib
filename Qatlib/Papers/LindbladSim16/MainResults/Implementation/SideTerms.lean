/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SidePlane
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideProgram
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagSpec
public import Qatlib.Papers.LindbladSim16.MainResults.SlotTerms.Recovery
public import Qatlib.Papers.LindbladSim16.MainResults.QuerySelector.Conditioned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dyadic rows with a dimension-independent coefficient mass

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
open Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
open Qatlib.Papers.LindbladSim16.MainResults.Native (sign)
open Padding
variable {D n d b l m : ℕ} {A : Operator D} {γ : ℝ}
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)
open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
open Qatlib.Papers.LindbladSim16.MainResults.SlotLogic (Access Test positions)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)
open Qatlib.Papers.LindbladSim16.MainResults.Native (pair)
variable {Ω I J : Type} {Q : Device Ω} {v : Fin D ≃ Reg n}
  {U : Ω → Ports D} {P : Ω → Plane D} {x : Ω × I → Fin (2*D)}
  {S B : Signals (Ω × I)} {g k a : ℕ}
open Qatlib.Papers.LindbladSim16.MainResults.SlotDevice (Format Input device plane)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
variable {d₀ : I ↪ Reg b} {ctrl : I → Bool}
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Papers.LindbladSim16.MainResults.DyadicValue (weight axis axis_norm)
open Qatlib.Papers.LindbladSim16.MainResults.QuerySelector (Conditioned)
variable (v : Fin D ≃ Reg n) (M : J → ℝ) (l : ℕ) (T : Ω → J → Input D d) (j : J)


namespace TwoSides

/-- One orientation works for every system width. The final bit picks the sign pair. -/
abbrev Index (d l : ℕ) := Bool × Fin (l+1) × (Fin d × Fin d) × Bool

/-- Number of different signed bit words before uniform replication. -/
def count (d l : ℕ) := Fintype.card (Index d l)

theorem size (d l : ℕ) : count d l = 4*(l+1)*d^2 := by
  simp only [count,Index,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

/-- Canonical table order, independent of all values returned by the device. -/
def label (d l : ℕ) := (Fintype.equivFin (Index d l)).symm

/-- The original device with one signed binary field per component. -/
abbrev oracle := SlotTerms.device v M l T

/-- Rotation by i on imaginary parts is charged separately in the compiler. -/
def rotated (ω : Ω) (x : Index d l) :=
  axis x.1 • gate v (SlotTerms.format M l) T j x.2.2.1 x.1 x.2.1 x.2.2.2 ω

/-- A scalar of unit norm is unchanged by phase extraction. -/
theorem axis_phase (s : Bool) : coefficientPhase (axis s) = axis s := by
  simpa only [axis_norm,Complex.ofReal_one,one_mul] using norm_mul_coefficientPhase (axis s)

theorem rotated_unitary (ω : Ω) (x : Index d l) :
    rotated v M l T j ω x ∈ Matrix.unitaryGroup _ ℂ := by
  rw [rotated,←axis_phase x.1]
  exact phaseAbsorbed_unitary (fun _ : Unit => axis x.1)
    (fun _ => gate v (SlotTerms.format M l) T j x.2.2.1 x.1 x.2.1 x.2.2.2 ω)
    (fun _ => (legal _ _ _ _).1) ()

theorem rotated_sparse (ω : Ω) (x : Index d l) :
    Sparse 1 (rotated v M l T j ω x) :=
  Padding.scalar _ (legal _ _ _ _).2

/-- Nonnegative coefficient equal to half the binary place value for one of the two signs. -/
def coefficient (x : Index d l) : ℂ := (weight (M j) l x.2.1 : ℂ) * (1/2:ℂ)

/-- The list on the enlarged data register. Only the unitaries depend on the instance. -/
def row (ω : Ω) : Terms (2*D) (count d l) where
  coeff i := coefficient M l j (label d l i)
  gate i := rotated v M l T j ω (label d l i)
  unitary _ := rotated_unitary v M l T j ω _

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
