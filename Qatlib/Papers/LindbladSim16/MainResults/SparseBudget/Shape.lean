/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseProgram.Schedule
public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Bound

@[expose] public section

/-!
# One polynomial expression for all charges in a physical segment
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBudget

open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank lists device precision factor)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.SparseProgram (steps)
open Qatlib.Papers.LindbladSim16.MainResults.Circuit (segments segments_pos)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance iterations slots)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
  (length scale accuracy budget area letters storage rejection)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m q l b h u r s : ℕ} {S τ t ε : ℝ}

/-- Number of tests of potential Euler terms per chronological slot. -/
def tests (m q : ℕ) := (m+1)*(1+q+m*q^2)

theorem tests_eq (m q : ℕ) : Fintype.card (Meters.Letter m q) = tests m q := by
  change Fintype.card (Option (Fin m) × Decomposition.Label m q) = _
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
    Decomposition.label_count,tests]

/-- Cell budget charged for a control check, all lookup addresses,
all answer bits and the local matching logic. -/
def cells (n l a : ℕ) := a*2+4*(2*n+2*l+6)+(21*n+14)

/-- Every access, inverse and transfer for one signed swap. -/
def swap (n k w : ℕ) := 6*(Wires.cellPrice*k)+4*(2+(w+n)+k)+1

/-- Number of auxiliary bits including the final dilution bit. -/
def width (n k w : ℕ) := 2+w+(k+(2+(w+n)+k))+1

/-- Complete upper bound per segment with the original conditional
rejection routines and the new selector sharing the same record. -/
def segment (n l b h m q u : ℕ) :=
  let a := letters m q
  let k := cells n l a
  let w := area b h * storage a u
  let p := area b h * rejection a u
  let g := 2*p+p+h*(tests m q*(3*swap n k w))
  width n k w + 3*g + 100352

theorem width_bound (v : Fin D ≃ Reg n) (m d l q : ℕ) (S : ℝ) (hu : level h ≤ u) :
    let Q := device v m d S l
    let w := area b h * storage (letters m q) u
    SparseProgram.registers Q n m q b h (Detector.price m q b h)+1 ≤
      width n (cells n l (letters m q)) w := by
  intro Q w
  have hk : SlotLogic.budget Q n (Meters.size m q*2) ≤ cells n l (letters m q) := by
    rw [SlotLogic.budget,cells,show QueryLogic.price Q = 2*n+2*l+6 from SlotDevice.cost _ _ _]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Ordinary.alphabet m q)) _) _
  have hw : Meters.bits m q b h (Detector.price m q b h) ≤ w :=
    (Nat.le_succ _).trans (Ordinary.widths m q b hu)
  unfold SparseProgram.registers SparseProgram.scratch QueryPermutation.workspace width
  omega

theorem access_bound (v : Fin D ≃ Reg n) (m d l q : ℕ) (S : ℝ) (hu : level h ≤ u) :
    let Q := device v m d S l
    let w := area b h * storage (letters m q) u
    QuerySelector.one Q (Meters.bits m q b h (Detector.price m q b h)) n m q ≤
      tests m q*(3*swap n (cells n l (letters m q)) w) := by
  intro Q w
  have hk : SlotLogic.budget Q n (Meters.size m q*2) ≤ cells n l (letters m q) := by
    rw [SlotLogic.budget,cells,show QueryLogic.price Q = 2*n+2*l+6 from SlotDevice.cost _ _ _]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Ordinary.alphabet m q)) _) _
  have hw : Meters.bits m q b h (Detector.price m q b h) ≤ w :=
    (Nat.le_succ _).trans (Ordinary.widths m q b hu)
  rw [QuerySelector.one,tests_eq,SlotLogic.cost,swap]
  gcongr

end Qatlib.Papers.LindbladSim16.MainResults.SparseBudget
