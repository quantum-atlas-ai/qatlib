/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.OddPowers
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two work bits and the physical initial tensor gate

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
variable {I : Type} [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}
variable {ε r f : ℝ} {q n j : ℕ}


namespace Directed

/-- A real one-qubit preparation reflecting about a tilted axis. -/
def tilt (r : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if b then
    (if a then -(Real.sqrt (1-r) : ℂ) else (Real.sqrt r : ℂ))
  else coin r a

/-- This is the original Hadamard gate at the default weight. -/
theorem half_tilt : tilt (1/2) = Hadamard := by
  have e : (1:ℝ) - 1/2 = 1/2 := by norm_num
  ext a b
  cases a <;> cases b <;>
    simp only [tilt, Hadamard, coin, e, Matrix.of_apply] <;> simp

/-- Unitarity includes deterministic coin preparations. -/
theorem tilt_unitary (hr : r ∈ Set.Icc (0:ℝ) 1) :
    tilt r ∈ Matrix.unitaryGroup Bool ℂ := by
  have h : (Real.sqrt r : ℂ)^2 + (Real.sqrt (1-r) : ℂ)^2 = 1 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Real.sq_sqrt hr.1,
      Real.sq_sqrt (sub_nonneg.mpr hr.2)]
    push_cast
    ring
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply,tilt,coin]
  all_goals first | ring1 | linear_combination h

/-- The zero input prepares the required ancilla amplitudes. -/
theorem tilt_input (r : ℝ) : ApplyGate (tilt r) (Ket false) = coin r := by
  funext b
  simp [ApplyGate, mulVec_apply_eq_sum,Ket,tilt]

/-- Initial operation on the flag, the data input and the untouched answer bit. -/
def preparation (r : ℝ) (U : Matrix I I ℂ) := LiftGate (TensorGate (tilt r) U)

/-- The full preparation is unitary whenever the data preparation is. -/
theorem prep_unitary {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    preparation r U ∈ unitaryGroup ((Bool × I) × Bool) ℂ :=
  liftGate_unitary (tensorGate_unitary (tilt_unitary hr) hu)

/-- The three input factors are in the same order as in the circuit. -/
theorem prepare (r : ℝ) (U : Matrix I I ℂ) (i : I) :
    ApplyGate (preparation r U) (Ket ((false,i),false)) =
      blank (joint (coin r) (ApplyGate U (Ket i))) := by
  rw [preparation,← tensorState_ket_ket,← tensorState_ket_ket,applyGate_liftGate,
    applyGate_tensorGate,tilt_input]
  funext x
  rcases x with ⟨⟨b,j⟩,c⟩
  cases c <;> simp [blank,joint,TensorState,Ket]

/-- The measured version uses four ancillary basis states regardless of depth. -/
theorem ancillary_dimension : Fintype.card (Bool × Bool) = 4 := by decide

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
