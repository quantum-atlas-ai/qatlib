/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideCopies
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact mass preservation and a physical load for every equal-weight copy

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

/-- The common weight is positive for a positive budget. -/
theorem unit_pos {M : ℝ} (hm : 0 < M) (l : ℕ) : 0 < unit M l :=
  half_pos (DyadicValue.positive hm l)

/-- Equal weights give a direct product formula for the total mass. -/
theorem equal_mass (ω : Ω) (hp : 0 < M j) :
    coefficientMass (expanded v M l T j ω).coeff = length d l * unit (M j) l := by
  simp only [coefficientMass,expanded,Complex.norm_of_nonneg (unit_pos hp l).le,
    Fin.sum_const,nsmul_eq_mul]

/-- The replicated list preserves the mass as well as the represented matrix. -/
theorem mass_preserved (ω : Ω) (hp : 0 < M j) :
    coefficientMass (expanded v M l T j ω).coeff = coefficientMass (row v M l T j ω).coeff := by
  let f := fun _ : Copy d l => ‖(unit (M j) l:ℂ)‖
  let g := fun x : Index d l => ‖coefficient M l j x‖
  change (∑ i, f ((Fintype.equivFin (Copy d l)).symm i)) = ∑ i, g (label d l i)
  rw [Equiv.sum_comp (Fintype.equivFin (Copy d l)).symm f,Equiv.sum_comp (label d l) g,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [f,g,Complex.norm_of_nonneg (unit_pos hp l).le,coefficient_norm M l j hp,
    Fin.sum_const,nsmul_eq_mul]
  rw [weight,unit]
  push_cast
  ring

/-- The exact error bound stated in terms of the equal weight γ. -/
theorem equal_error (ω : Ω) (hp : 0 < M j)
    (hb : ∀ r c, ‖(T ω j).matrix r c‖ ≤ M j) :
    ‖(expanded v M l T j ω).op - sector 0 (T ω j).matrix‖ ≤ 4*d*unit (M j) l := by
  rw [expanded_op]
  exact (error v M l T j ω hp hb).trans_eq (by rw [unit,DyadicValue.step]; ring)

/-- Replication adds no oracle field and requires no new data-dependent constants. -/
theorem equal_load [Fintype I] [DecidableEq I] (ht : Test Ω d₀ (wires v) ctrl a)
    (i : Fin (length d l)) :
    Conditioned (oracle v M l T) (wires v) d₀ ctrl a
      (fun ω => (expanded v M l T j ω).gate i) (allowance n l b a) := by
  rw [←allowance_eq v M l T]
  exact implement v M l T j ht ((Fintype.equivFin (Copy d l)).symm i).1

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
