/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBudget.Shape

@[expose] public section

/-!
# Polynomial upper bound on the actual hybrid program length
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

/-- All costs in a row, including the load inverses used for
rejection and the complete oracle selector. -/
theorem row (v : Fin D ≃ Reg n) (m d l q : ℕ) (S : ℝ) (hu : level h ≤ u) :
    let Q := device v m d S l
    let a := letters m q
    let k := cells n l a
    let w := area b h * storage a u
    let p := area b h * rejection a u
    SparseProgram.rowCost Q n m q b h (Detector.price m q b h) ≤
      2*p+p+h*(tests m q*(3*swap n k w)) := by
  intro Q a k w p
  rw [SparseProgram.rowCost]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Ordinary.reject hu (Ordinary.inner m q b hu)))
      (Ordinary.reject hu (Ordinary.jump m q b hu)))
    (Nat.mul_le_mul_left _ (access_bound v m d l q S hu))

private theorem full (g : ℕ) : Native.fullCost g 1 = 3*g+100352 := by
  rw [Native.fullCost,show Native.denseCost 1 = 24576 by decide]
  omega

/-- The per-segment polynomial includes dilution and all clean
initialization. There is one segment factor outside the polynomial. -/
theorem finite (v : Fin D ≃ Reg n) (m d l q s : ℕ) (S : ℝ) (hu : level h ≤ u) :
    let Q := device v m d S l
    SparseProgram.cost Q n m q b h (Detector.price m q b h) s ≤
      s*segment n l b h m q u := by
  intro Q
  rw [SparseProgram.cost,SparseProgram.workspace,←Nat.mul_add,full]
  refine Nat.mul_le_mul_left _ ?_
  have hr := row (b:=b) v m d l q S hu
  have hw := width_bound (b:=b) v m d l q S hu
  unfold segment
  dsimp only
  rw [←Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add hw (Nat.mul_le_mul_left _ hr)) _

theorem monotone {N L B H M Q U : ℕ} (hn : n ≤ N) (hl : l ≤ L) (hb : b ≤ B)
    (hh : h ≤ H) (hm : m ≤ M) (hq : q ≤ Q) (hu : u ≤ U) :
    segment n l b h m q u ≤ segment N L B H M Q U := by
  have ha : letters m q ≤ letters M Q := by unfold letters; gcongr
  have hs : storage (letters m q) u ≤ storage (letters M Q) U := by
    unfold storage Ordinary.logic Ordinary.network
    gcongr
  have hp : rejection (letters m q) u ≤ rejection (letters M Q) U := by
    unfold rejection Ordinary.relabel Ordinary.logic Ordinary.network
      Ordinary.load Ordinary.table Ordinary.count
    gcongr
  have hw : area b h ≤ area B H := by unfold area; gcongr
  have hk : cells n l (letters m q) ≤ cells N L (letters M Q) := by unfold cells; gcongr
  have ht : tests m q ≤ tests M Q := by unfold tests; gcongr
  unfold segment
  dsimp only
  unfold width swap
  gcongr

end Qatlib.Papers.LindbladSim16.MainResults.SparseBudget
