/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Tables

@[expose] public section

/-!
# Binary coordinates for a controlled spin
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound (Table)

variable {n k d : ℕ}

/-- Little-endian address of a Boolean basis state. -/
def index (x : Reg n) := ∑ i, (2:ℕ)^i.val*(x i).toNat

theorem index_head (x : Reg (n+1)) :
    index x = (x 0).toNat + 2*index (fun i : Fin n => x i.succ) := by
  rw [index,Fin.sum_univ_succ,index,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc]

theorem index_lt (x : Reg n) : index x < 2^n := by
  induction n with
  | zero => simp [index]
  | succ n ih =>
    have h := ih (fun i : Fin n => x i.succ)
    rw [index_head,pow_succ]
    cases x 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem index_injective (n : ℕ) : Function.Injective (@index n) := by
  induction n with
  | zero => exact fun x y _ => Subsingleton.elim _ _
  | succ n ih =>
    intro x y h
    rw [index_head,index_head] at h
    have head : x 0 = y 0 := by
      cases hx : x 0 <;> cases hy : y 0 <;> rw [hx,hy] at h <;>
        simp only [Bool.toNat_false,Bool.toNat_true] at h <;> omega
    have tail : (fun i : Fin n => x i.succ) = fun i => y i.succ := by
      rw [head] at h
      apply ih
      omega
    funext i
    exact Fin.cases head (congrFun tail) i

end Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency
