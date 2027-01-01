/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalPlan
public import Qatlib.Papers.LindbladSim16.MainResults.SparseBudget.Finite
public import Qatlib.Papers.LindbladSim16.MainResults.SparseBudget.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transferring a finite one-segment price to the one-flag selector

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.SlotDevice (Input)
open Padding
variable {Ω I J : Type} {D n d m q l b a k h g : ℕ} {t ε S : ℝ}


namespace LocalSimulation

variable {M : Option (Fin m) → ℝ} {T : Family Ω D m d}
variable (v : Fin D ≃ Reg n) (l : ℕ) (P : Bound M T) (ω : Ω)
open Qatlib.Papers.LindbladSim16.MainResults.Implementation.TwoSides (wires count oracle)
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Realized Plan Legal gates calls output)
open Qatlib.Papers.LindbladSim16.MainResults.SparseBudget
  (inflation horizon segment radius segmentCap)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary (scale)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance slots)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
set_option synthInstance.maxSize 4096

/-- Passing to the two-sector selector requires seven instead of three
controlled traversals. Only the total query width enters the comparison. -/
theorem compare {Λ : Type} {Q : Device Ω} {U : Device Λ} (n m q b h k s : ℕ)
    (hp : QueryLogic.price Q ≤ QueryLogic.price U) :
    price Q n m q b h k s ≤ 3*SparseProgram.cost U n m q b h k s := by
  have hk : SlotLogic.budget Q n (Meters.size m q*2) ≤
      SlotLogic.budget U n (Meters.size m q*2) := by
    unfold SlotLogic.budget
    gcongr
  have hw : SparseProgram.workspace Q n m q b h k s ≤
      SparseProgram.workspace U n m q b h k s := by
    unfold SparseProgram.workspace SparseProgram.registers SparseProgram.scratch
      QueryPermutation.workspace
    gcongr
  let w := Meters.bits m q b h k
  have hm : SlotLogic.cost Q w n (Meters.size m q*2) ≤
      SlotLogic.cost U w n (Meters.size m q*2) := by
    unfold SlotLogic.cost
    gcongr
  have hf : h*selection Q w n m q ≤ 3*(h*QuerySelector.one U w n m q) := by
    rw [selection,QuerySelector.one]
    calc
      _ ≤ h*(Fintype.card (Meters.Letter m q) *
          (9*SlotLogic.cost U w n (Meters.size m q*2))) := by gcongr; norm_num
      _ = _ := by ring
  have hr : rowPrice Q n m q b h k ≤ 3*SparseProgram.rowCost U n m q b h k := by
    rw [rowPrice,SparseProgram.rowCost]
    unfold w at hf
    omega
  have hx : Native.fullCost (rowPrice Q n m q b h k) 1 ≤
      3*Native.fullCost (SparseProgram.rowCost U n m q b h k) 1 := by
    rw [Native.fullCost,Native.fullCost]
    omega
  rw [price,SparseProgram.cost,mul_add,mul_left_comm 3 s]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hx)

/-- One factor for the number of segments, with the remaining charge
bounded by a polynomial in the declared widths. -/
theorem finite (M : Option (Fin m) → ℝ) (T : Family Ω D m d) (q b h s : ℕ) :
    let Q := oracle v M l T
    price Q (n+1) m q b h (Detector.price m q b h) s ≤
      3*(s*segment (n+1) l b h m q (level h)) := by
  intro Q
  let U := SparseData.device (wires v) m d 1 l
  have hp : QueryLogic.price Q ≤ QueryLogic.price U := by
    rw [show QueryLogic.price Q = 2*n+2*l+6 from SlotDevice.cost _ _ _,
      show QueryLogic.price U = 2*(n+1)+2*l+6 from SlotDevice.cost _ _ _]
    omega
  exact (compare _ _ _ _ _ _ _ hp).trans (Nat.mul_le_mul_left _
    (SparseBudget.finite (wires v) m d l q s 1 (le_refl (level h))))

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
