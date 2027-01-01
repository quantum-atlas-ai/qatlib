/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.BathPreparation
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Binary-angle synthesis of the bath rotation

The charged alphabet contains `Ry(π/2^j)` for positive bit positions `j`
up to the stated precision. These are ideal rotation primitives. A cost
for synthesizing such gates over another alphabet would be additional.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Preparation

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.QuantumGibbs.SamplingCost
open Qatlib.Concepts.UnitaryApprox.RotationGates
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-- Amplitude angle of one binary instruction. -/
def digit (j : ℕ) : ℝ := (Real.pi / 2) / 2 ^ j

/-- Total amplitude angle of a word of binary instructions. -/
def total (w : List ℕ) := (w.map digit).sum

private theorem total_shift (w : List ℕ) : total (w.map Nat.succ) = total w / 2 := by
  induction w with
  | nil => simp [total]
  | cons j w ih =>
    have h : digit (j+1) = digit j / 2 := by
      unfold digit
      rw [pow_succ]
      ring
    change digit (j+1) + total (w.map Nat.succ) = (digit j + total w) / 2
    rw [ih,h]
    ring

/-- At most one rotation is required per bit of precision. -/
theorem binary (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ Real.pi / 2) :
    ∃ w : List ℕ, w.length ≤ k ∧ (∀ j ∈ w, 1 ≤ j ∧ j ≤ k) ∧
      |x - total w| ≤ Real.pi / 2 / 2 ^ k := by
  induction k generalizing x with
  | zero =>
    exact ⟨[],le_rfl,by simp,by simpa [total,abs_of_nonneg hx] using hx'⟩
  | succ k ih =>
    by_cases h : x ≤ Real.pi / 4
    · obtain ⟨w,hl,hb,he⟩ := ih (2*x) (by positivity) (by linarith)
      refine ⟨w.map Nat.succ, by simpa using hl.trans (Nat.le_succ k),?_,?_⟩
      · intro j hj
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
        exact ⟨Nat.succ_pos _,Nat.succ_le_succ (hb _ hi).2⟩
      · rw [total_shift, show x - total w / 2 = (2*x - total w) / 2 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_succ, div_mul_eq_div_div]
        exact div_le_div_of_nonneg_right he (by norm_num)
    · obtain ⟨w,hl,hb,he⟩ := ih (2*(x-Real.pi/4)) (by linarith) (by linarith)
      refine ⟨1 :: w.map Nat.succ, by simpa using hl,?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨le_rfl,Nat.succ_pos _⟩
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
          exact ⟨Nat.succ_pos _,Nat.succ_le_succ (hb _ hi).2⟩
      · change |x - (digit 1 + total (w.map Nat.succ))| ≤ _
        rw [total_shift, show digit 1 = Real.pi / 4 by unfold digit; norm_num; ring,
          show x - (Real.pi/4 + total w/2) = (2*(x-Real.pi/4)-total w)/2 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_succ, div_mul_eq_div_div]
        exact div_le_div_of_nonneg_right he (by norm_num)

/-- Product of the actual one-qubit rotations. -/
def rotations (w : List ℕ) : Matrix Bool Bool ℂ :=
  (w.map (fun j => ry (Real.pi / 2 ^ j))).prod

theorem rotations_eq (w : List ℕ) : rotations w = ry (2 * total w) := by
  induction w with
  | nil => simp [rotations,total,ry,qubitEulerRotation_zero]
  | cons i w ih =>
    change ry (Real.pi / 2 ^ i) * rotations w = ry (2 * (digit i + total w))
    rw [ih,ry,ry,ry,qubitEulerRotation_mul]
    congr 1
    unfold digit
    ring

/-- Actual preparation word. Its one entangling gate follows the rotations. -/
def program (w : List ℕ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  CNOT * (rotations w ⊗ₖ (1 : Matrix Bool Bool ℂ))

theorem program_eq (w : List ℕ) : program w = gate (total w) := by
  rw [program, rotations_eq, gate]

theorem program_unitary (w : List ℕ) : program w ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [program_eq]
  exact gate_unitary _

end Qatlib.Papers.RepeatedLind23.MainResults.Preparation
