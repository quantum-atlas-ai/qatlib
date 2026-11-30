/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SymmetryAdv10.MainResults.AlignedTrace
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! # Full original trace contract and a nonzero normalized complex instance -/

set_option autoImplicit false
noncomputable section
namespace QatlibTests.Papers.SymmetryAdv10.TraceRows
open Qatlib.Papers.SymmetryAdv10.MainResults.AlignedTrace

/-- The complete original dimension and coefficient domain is retained. -/
theorem wholeTarget {d m : ℕ} (hd : (d : ℂ)≠0) (α β₁ β₂ : Fin (m+1) → ℂ) :
    (PiIso d m*PiMu d α*PiIso d m*PiTrans d β₁ β₂).trace=
      (1/(d : ℂ))*(PiIso d m*PiMu d α).trace*(PiIso d m*PiTrans d β₁ β₂).trace :=
  wholeOriginal hd α β₁ β₂

/-- A dimension-two, multiplicity-one normalized phase transporter has actual trace two i. -/
theorem phaseTrace :
    (PiIso 2 0*PiMu 2 (fun _ => 1)*PiIso 2 0*
      PiTrans 2 (fun _ => Complex.I) (fun _ => 1)).trace=2*Complex.I := by
  simp only [isoLift,muLift,transLift,liftMul]
  rw [liftTrace,select,Matrix.smul_mul,Matrix.trace_smul,selectedTrace]
  norm_num [outer]

end QatlibTests.Papers.SymmetryAdv10.TraceRows
