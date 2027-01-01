/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideTerms
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovery of the quantized operator in the occupied block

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

/-- One digit of one component, summed over the two signs and d² pairs. -/
theorem digit (ω : Ω) (s : Bool) (i : Fin (l+1)) :
    (∑ k : Fin d × Fin d, ∑ r : Bool,
      coefficient M l j (s,i,k,r) • rotated v M l T j ω (s,i,k,r)) =
      (axis s * weight (M j) l i) •
        sector 0 (plane (SlotTerms.format M l) T j s i ω).matrix := by
  let p := plane (SlotTerms.format M l) T j s i ω
  have hz (a b : Fin D) (he : (T ω j).matrix a b = 0) : p.enabled a b = false := by
    change DyadicValue.bits (M j) l ((T ω j).matrix a b) s (some i) = false
    rw [he,DyadicValue.absent]
  rw [←recover v (T ω j).slots p hz]
  simp only [coefficient,rotated,gate,Finset.smul_sum,smul_smul]
  simp only [p,mul_comm,mul_left_comm]

/-- All bit planes reconstruct the desired entries and vanish on the unused sector. -/
theorem combine (ω : Ω) :
    (row v M l T j ω).op = sector 0
      (∑ s : Bool, ∑ i : Fin (l+1), (axis s * weight (M j) l i) •
        (plane (SlotTerms.format M l) T j s i ω).matrix) := by
  let f := fun x : Index d l => coefficient M l j x • rotated v M l T j ω x
  change (∑ i, f (label d l i)) = includeMap 0 D _
  rw [Equiv.sum_comp (label d l) f,Fintype.sum_prod_type,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,map_smul]
  exact digit v M l T j ω s i

/-- The promised bound need only cover individual entries. -/
theorem value (ω : Ω) (hp : 0 < M j)
    (hb : ∀ a b, ‖(T ω j).matrix a b‖ ≤ M j) :
    (row v M l T j ω).op = sector 0 (DyadicValue.matrix (M j) l (T ω j).matrix) := by
  rw [combine]
  congr 1
  ext a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact DyadicValue.sum_components hp (hb a b) l

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
