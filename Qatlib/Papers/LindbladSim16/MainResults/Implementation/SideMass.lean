/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cost of the phase and the total mass of the nonnegative list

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

/-- A signed value contributes half its weight on each of the two unitaries. -/
theorem coefficient_norm (hp : 0 < M j) (x : Index d l) :
    ‖coefficient M l j x‖ = weight (M j) l x.2.1 / 2 := by
  have hw : 0 ≤ weight (M j) l x.2.1 :=
    mul_nonneg (DyadicValue.positive hp l).le (by positivity)
  rw [coefficient,norm_mul,Complex.norm_of_nonneg hw]
  simp [div_eq_mul_inv]

/-- The signed list has total weight independent of both support locations and n. -/
theorem mass (ω : Ω) (hp : 0 < M j) :
    coefficientMass (row v M l T j ω).coeff =
      2*(d:ℝ)^2*(∑ i : Fin (l+1), weight (M j) l i) := by
  let f := fun x : Index d l => ‖coefficient M l j x‖
  change (∑ i, f (label d l i)) = _
  rw [Equiv.sum_comp (label d l) f,Fintype.sum_prod_type]
  have he (s : Bool) (i : Fin (l+1)) (k : Fin d × Fin d) :
      (∑ r : Bool, f (s,i,k,r)) = weight (M j) l i := by
    simp only [Fintype.sum_bool,f,coefficient_norm M l j hp]
    ring
  have hs (s : Bool) : (∑ x, f (s,x)) =
      (d:ℝ)^2*(∑ i : Fin (l+1), weight (M j) l i) := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul,sq]
  rw [Fintype.sum_bool,hs,hs]
  ring

theorem mass_bound (ω : Ω) (hp : 0 < M j) :
    coefficientMass (row v M l T j ω).coeff ≤ 4*(d:ℝ)^2*M j := by
  rw [mass v M l T j ω hp]
  exact (mul_le_mul_of_nonneg_left (DyadicValue.weights hp l)
    (by positivity : 0 ≤ 2*(d:ℝ)^2)).trans_eq (by ring)

/-- The phase of the imaginary component is also implemented when the
word is used conditionally. Every summand shares the same output layout. -/
theorem implement [Fintype I] [DecidableEq I]
    (ht : Test Ω d₀ (wires v) ctrl a) (x : Index d l) :
    let Q := oracle v M l T
    Conditioned Q (wires v) d₀ ctrl a (fun ω => rotated v M l T j ω x)
      (3*SlotLogic.cost Q b (n+1) a) := by
  intro Q
  have hh : Conditioned Q (wires v) d₀ ctrl a
      (gate v (SlotTerms.format M l) T j x.2.2.1 x.1 x.2.1 x.2.2.2)
      (2*SlotLogic.cost Q b (n+1) a) :=
    program v (SlotTerms.format M l) T j ht x.2.2.1 x.1 x.2.1 x.2.2.2
  have he := hh.phased ht (axis x.1)
  rw [axis_phase] at he
  exact he.mono (by omega)

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
