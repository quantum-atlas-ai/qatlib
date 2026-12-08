/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ZhangExpShad21.PauliPair

/-!
# Independent consumers of the optical-shadow purity kernel
-/

@[expose] public noncomputable section
namespace QatlibTests.ZhangExpShad21

open Qatlib.Papers.ZhangExpShad21.PauliPair
open Qatlib.Papers.ZhangExpShad21.PurityInsertion
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.StateHSP24.MainResults

set_option autoImplicit false

/-- Consume the full independent-record purity interface. -/
theorem use_purity : PairedPurity := paired_purity

/-- The corrected formula and the printed kernel differ on a trace-one qubit state. -/
theorem mixed_qubit_boundary :
    (TensorGate mixed mixed).trace = 1 ∧
      (swapOp 2 * TensorGate mixed mixed).trace = (1 / 2 : ℂ) :=
  mixed_counterexample

end QatlibTests.ZhangExpShad21
