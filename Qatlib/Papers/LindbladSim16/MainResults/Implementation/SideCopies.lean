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
# Expanding binary digits into equal-weight copies without changing the unitary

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

/-- A place of weight 2^i contains that many equal copies of the same device word. -/
abbrev Copy (d l : ℕ) := Σ x : Index d l, Fin (2^x.2.1.val)

def length (d l : ℕ) := Fintype.card (Copy d l)

theorem digits (l : ℕ) : (∑ i : Fin l, 2^i.val : ℕ) + 1 = 2^l := by
  exact_mod_cast DyadicValue.mass l

/-- Exact number of one-sparse unitaries in the replicated list. -/
theorem length_eq (d l : ℕ) : length d l = 4*d^2*(2^(l+1)-1) := by
  change Fintype.card (Σ x : Index d l, Fin (2^x.2.1.val)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Index,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_bool,Nat.cast_id,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hd : 2^(l+1)-1 = (∑ i : Fin (l+1), 2^i.val : ℕ) := by
    have := digits (l+1)
    omega
  rw [hd]
  simp only [←Finset.mul_sum]
  ring

/-- The common coefficient of every copy. -/
def unit (M : ℝ) (l : ℕ) := DyadicValue.step M l / 2

/-- At fixed row scale, splitting each word preserves its total coefficient. -/
theorem copies (x : Index d l) :
    (∑ _ : Fin (2^x.2.1.val), (unit (M j) l:ℂ)) = coefficient M l j x := by
  rw [Fin.sum_const,nsmul_eq_mul,coefficient,weight,unit]
  push_cast
  ring

/-- The additional register indexing the copies never changes the action of a word. -/
def expanded (ω : Ω) : Terms (2*D) (length d l) where
  coeff _ := unit (M j) l
  gate i := rotated v M l T j ω ((Fintype.equivFin (Copy d l)).symm i).1
  unitary _ := rotated_unitary v M l T j ω _

/-- The original and equal-weight rows give the same operator on the entire space. -/
theorem expanded_op (ω : Ω) : (expanded v M l T j ω).op = (row v M l T j ω).op := by
  let f := fun x : Copy d l => (unit (M j) l:ℂ) • rotated v M l T j ω x.1
  let h := fun x : Index d l => coefficient M l j x • rotated v M l T j ω x
  change (∑ i, f ((Fintype.equivFin (Copy d l)).symm i)) = ∑ i, h (label d l i)
  rw [Equiv.sum_comp _ f,Equiv.sum_comp _ h,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [f,h,←Finset.sum_smul,copies]

end TwoSides

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
