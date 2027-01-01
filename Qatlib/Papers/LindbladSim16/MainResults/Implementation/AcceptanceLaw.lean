/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.AcceptedGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Initial and amplified probabilities from the actual indicator column

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
variable {U P : Matrix H H ℂ} {V Y Z : Matrix H I ℂ} {c : ℝ} {n : ℕ}


namespace Indication

/-- Success probability computed from a subnormalized output column.
X may be any input of trace one for the algebraic identity. -/
def readout (Y : Matrix H I ℂ) (X : Matrix I I ℂ) : ℝ := (Y * X * Yᴴ).trace.re

omit [DecidableEq H] in
/-- A scalar effect yields the same probability on every density matrix. -/
theorem scalar_readout (h : Yᴴ * Y = (c : ℂ) • (1 : Matrix I I ℂ))
    (X : Matrix I I ℂ) (hx : X.trace = 1) : readout Y X = c := by
  rw [readout,Matrix.trace_mul_comm,← Matrix.mul_assoc,h,Matrix.smul_mul,
    Matrix.one_mul,Matrix.trace_smul,hx,smul_eq_mul,mul_one,Complex.ofReal_re]

omit [DecidableEq H] [Fintype I] in
/-- Scaling a target column by a real number scales the Gram by its square. -/
theorem scalar_gram {Z : Matrix H I ℂ} (h : Zᴴ * Z = (c : ℂ) • (1 : Matrix I I ℂ)) (b : ℝ) :
    ((b : ℂ) • Z)ᴴ * ((b : ℂ) • Z) = ((↑(b^2*c) : ℂ)) • (1 : Matrix I I ℂ) := by
  rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,h,smul_smul,smul_smul,Complex.ofReal_mul,Complex.ofReal_pow,sq]

/-- The realized acceptance need not equal the scalar coefficient parameter. -/
theorem before (h : Prepared U V Z P) (hg : Zᴴ * Z = (c : ℂ) • (1 : Matrix I I ℂ))
    (X : Matrix I I ℂ) (hx : X.trace = 1) :
    readout (P * (U * V)) X = c/4 := by
  rw [h.half,show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
    scalar_readout (scalar_gram hg (1/2)) X hx]
  ring

/-- Acceptance after the complete two-reflection circuit. -/
theorem after (h : Prepared U V Z P) (hg : Zᴴ * Z = (c : ℂ) • (1 : Matrix I I ℂ))
    (X : Matrix I I ℂ) (hx : X.trace = 1) :
    readout (picked U V P) X = c*(3-c)^2/4 := by
  rw [picked_scalar h hg,show (3-(c : ℂ))/2 = (((3-c)/2 : ℝ) : ℂ) by push_cast; rfl,
    scalar_readout (scalar_gram hg ((3-c)/2)) X hx]
  ring

/-- The exact miss probability is quadratic in the scalar Gram defect. -/
theorem missing (h : Prepared U V Z P) (hg : Zᴴ * Z = (c : ℂ) • (1 : Matrix I I ℂ))
    (X : Matrix I I ℂ) (hx : X.trace = 1) :
    1 - readout (picked U V P) X = (c-1)^2 * (4-c)/4 := by
  rw [after h hg X hx]
  ring

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
