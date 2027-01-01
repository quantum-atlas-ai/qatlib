/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Network

@[expose] public section

/-!
# Amount by which the low-weight encoding changes the total preparation mass
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- The uncut mass of one purifier word. -/
def original (j : Fin r → J) := ∏ i, R.mass (j i)

/-- Absolute mass retained in this row, padded over all purifier words. -/
def keptMass (h : ℕ) (j : Fin r → J) :=
  ∑ a : Small z r h, ‖component R j a.val‖

theorem split (h : ℕ) (j : Fin r → J) :
    keptMass R z h j + loss R z h j = original R j := by
  rw [keptMass,sum_small z h (fun a => ‖component R j a‖),loss,original,
    ← component_mass,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : count z a ≤ h
  · simp [ha,not_lt.mpr ha]
  · simp [ha,lt_of_not_ge ha]

theorem absent {j : Fin r → J} (hj : ¬ count z.1 j ≤ h) :
    keptMass R z h j = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  have he : labels a.val ≠ j := by
    rintro rfl
    exact hj ((fst_count _ _).trans a.property)
  simp [component,he]

theorem kept_weight (r h : ℕ) :
    (∑ j : Fin r → J, keptMass R z h j ^ 2) = (compressed R z r h).weight := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin r → J => count z.1 j ≤ h)]
  have he : (∑ j : {j : Fin r → J // ¬ count z.1 j ≤ h}, keptMass R z h j.val ^ 2) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [absent R z j.property]; norm_num
  rw [he,add_zero]
  rfl

omit [DecidableEq J] [DecidableEq A] in
theorem original_weight (r : ℕ) :
    (∑ j : Fin r → J, original R j ^ 2) = R.weight^r := by
  have he := Fintype.prod_sum (fun _ : Fin r => fun j => R.mass j^2)
  simpa only [original,Rows.weight,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow] using he.symm

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
