/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Input

@[expose] public section

/-!
# Reading the affine longitudinal coupling on an active address
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinPauli

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.GateBound (dim basis probe Sites Table)
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (data)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)

variable {W : Type} [Fintype W] [DecidableEq W]
  {n k D q : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency (base stride index interval)
open Qatlib.Papers.LindbladSim16.MainResults.SpinResponse (tilt)
open Real

/-- Unconditional contribution before the address bits are added. -/
def constant (k n : ℕ) : ℝ := 2*π*base k*(1+(stride n:ℝ))

/-- Contribution of a single address bit to the diagonal. -/
def contribution (k : ℕ) (x : Reg n) (i : Fin n) : ℝ :=
  (2*π*base k*stride n) * ((2^i.val*(x i).toNat:ℕ):ℝ)

theorem constant_action (k : ℕ) (x : Reg n) (b : Bool) :
    piece k none * active x b =
      ((constant k n:ℂ) * polarity b) • active x b +
        (tilt k:ℂ) • active x (!b) := by
  rw [piece,Fintype.sum_bool,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    controlled_action,controlled_action,tap_none,tap_none,add_comm (_ : Operator (dim (Wires n))) _]
  simp only [rotate,Option.isNone_none,Bool.true_and,coefficient,constant,changeSpin,
    spinSign,ite_true,Bool.false_eq_true,ite_false,mul_one,smul_smul]

theorem bit_action (k : ℕ) (i : Fin n) (x : Reg n) (b : Bool) :
    piece k (some i) * active x b =
      ((contribution k x i:ℂ) * polarity b) • active x b := by
  rw [piece,Fintype.sum_bool,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    controlled_action,controlled_action,tap_true,tap_false]
  simp only [rotate,Option.isNone_some,Bool.false_and,changeSpin,spinSign,
    coefficient,Bool.false_eq_true,ite_false,contribution,bitWeight]
  rw [smul_smul,smul_smul,←add_smul]
  congr 1
  cases x i <;> cases b <;> simp [polarity] <;> ring

theorem sum_diagonal (k : ℕ) (x : Reg n) :
    constant k n + (∑ i, contribution k x i) = SpinResponse.diagonal k (interval x) := by
  rw [constant,SpinResponse.diagonal,interval,index,Nat.cast_add,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  simp only [contribution,←Finset.mul_sum]
  ring

/-- The active block matches the real symmetric two-level
Hamiltonian used in the spin frequency estimate. -/
theorem active_action (k : ℕ) (x : Reg n) (b : Bool) :
    (input n k).spec.ham * active x b =
      ((SpinResponse.diagonal k (interval x):ℂ) * polarity b) • active x b +
        (tilt k:ℂ) • active x (!b) := by
  rw [energy,Fintype.sum_option,Matrix.add_mul,constant_action,Matrix.sum_mul]
  simp only [bit_action,←Finset.sum_smul,←Finset.sum_mul,←Complex.ofReal_sum]
  rw [←sum_diagonal,Complex.ofReal_add,add_mul,add_smul,add_right_comm]

end Qatlib.Papers.LindbladSim16.MainResults.SpinPauli
