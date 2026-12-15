/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# Coherent flag and outcome branches of directed search

[Tulsi et al., Sections 2–3](https://arxiv.org/pdf/quant-ph/0505007v1)
flip the second ancilla on the joint target, then measure that
ancilla. The two unnormalized branches are the complementary
coordinate projections of the actual permutation oracle.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Matrix
open scoped BigOperators

namespace Qatlib.Papers.FixedPntSrch05.MainResults

/-- Flip the second ancilla exactly on the source joint target. -/
def directedFlagToggle {I : Type} [DecidableEq I] (tag : I) : I × Bool → I × Bool :=
  fun x => (x.1, if x.1 = tag then !x.2 else x.2)

/-- The actual target-controlled flag is its own inverse. -/
theorem directed_flag_toggle_involutive {I : Type} [DecidableEq I] (tag : I) :
    Function.Involutive (directedFlagToggle tag) := by
  rintro ⟨i,b⟩
  by_cases hi : i = tag <;> simp [directedFlagToggle,hi]

/-- The unitary matrix of the flag oracle on the joint register and second ancillary bit. -/
noncomputable def directedFlagOracle {I : Type} [DecidableEq I] (tag : I) :
    Matrix (I × Bool) (I × Bool) ℂ := permMatrix (directedFlagToggle tag)

/-- Unnormalized register with its second ancilla initialized at zero. -/
def directedFlagInput {I : Type} (ψ : QState I) : QState (I × Bool) :=
  fun x => if x.2 then 0 else ψ x.1

/-- Both flag amplitudes are the complementary coordinate projections. -/
theorem directed_flag_output {I : Type} [Fintype I] [DecidableEq I] (tag i : I)
    (ψ : QState I) :
    ApplyGate (directedFlagOracle tag) (directedFlagInput ψ) (i,false) =
      (if i = tag then 0 else ψ i) ∧
    ApplyGate (directedFlagOracle tag) (directedFlagInput ψ) (i,true) =
      (if i = tag then ψ i else 0) := by
  unfold directedFlagOracle
  rw [applyGate_permMatrix (directed_flag_toggle_involutive tag),
    applyGate_permMatrix (directed_flag_toggle_involutive tag)]
  by_cases hi : i = tag <;> simp [directedFlagInput,directedFlagToggle,hi]

/-- The Born mass of the flag-one branch equals the squared target amplitude. -/
theorem directed_flag_stop_mass {I : Type} [Fintype I] [DecidableEq I] (tag : I)
    (ψ : QState I) :
    (∑ i, Complex.normSq
      (ApplyGate (directedFlagOracle tag) (directedFlagInput ψ) (i,true))) =
      Complex.normSq (ψ tag) := by
  simp_rw [(directed_flag_output tag _ ψ).2]
  simp only [apply_ite, Complex.normSq_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Qatlib.Papers.FixedPntSrch05.MainResults
