/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideDigits
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideMass
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.EntryNorm
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Accuracy and cost of every conditional load for any ordering of the sparse slots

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

/-- The slot assignments certify the two required sparsity promises. -/
theorem from_slots (R : Slots d A) : Sparse d A := by
  constructor
  · intro i
    simpa only [Fintype.card_subtype,Fintype.card_fin] using Fintype.card_le_of_embedding (R.row i)
  · intro j
    simpa only [Fintype.card_subtype,Fintype.card_fin] using Fintype.card_le_of_embedding (R.col j)

/-- Spectral error on the whole doubled register, with zero expected on the idle sector. -/
theorem error (ω : Ω) (hp : 0 < M j)
    (hb : ∀ a b, ‖(T ω j).matrix a b‖ ≤ M j) :
    ‖(row v M l T j ω).op - sector 0 (T ω j).matrix‖ ≤ 2*d*(M j/2^l) := by
  rw [value v M l T j ω hp hb,sector_sub,sector_norm]
  exact precision hp l (from_slots (T ω j).slots)

/-- The common circuit size for one chosen word. It counts all gates, oracle calls
and inverse calls, with a the control-test size and b the control-register width. -/
def allowance (n l b a : ℕ) :=
  let k := a+4*(2*n+2*l+6)+(21*(n+1)+14)
  3*(6*(cellPrice*k)+4*(2+(b+(n+1))+k)+1)

/-- The old response width is used, even for a doubled data register. -/
theorem allowance_eq (b a : ℕ) :
    3*SlotLogic.cost (oracle v M l T) b (n+1) a = allowance n l b a := by
  rw [SlotLogic.cost,SlotLogic.budget,oracle,SlotTerms.device,SlotDevice.cost]
  rfl

/-- Each index has one circuit for the entire family of unknown input tables. -/
theorem load [Fintype I] [DecidableEq I] (ht : Test Ω d₀ (wires v) ctrl a)
    (i : Fin (count d l)) :
    Conditioned (oracle v M l T) (wires v) d₀ ctrl a (fun ω => (row v M l T j ω).gate i)
      (allowance n l b a) := by
  rw [←allowance_eq v M l T]
  exact implement v M l T j ht (label d l i)

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
