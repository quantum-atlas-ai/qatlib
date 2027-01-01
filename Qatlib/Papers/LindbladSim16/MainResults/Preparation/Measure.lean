/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Preparation.Gap
public import Qatlib.Papers.LindbladSim16.MainResults.LocalBound.Test

@[expose] public section

/-!
# Reading any fixed injective encoding of the low-weight register

The relevant measurement sums the basis probabilities of all retained
one-jump words at one chosen address. Its value is stable under a
trace-norm error on the actual prepared state.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Preparation

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {r h : ℕ}

/-- Low-weight codes for the whole set of joint control labels. -/
abbrev Encoding (n r h : ℕ) (W : Type) [Fintype W] :=
  Small (bypass (width n) 1) r h ↪ Fin (dim W)

variable (hh : 1 ≤ h) (e : Encoding n r h W) (s : SignCube (Fin n))

/-- Distinct possible positions of the same active jump label. -/
def positions := Finset.univ.map ((retained hh s).trans e)

/-- Projection on the selected basis positions. -/
def projection : Operator (dim W) :=
  Matrix.diagonal (fun i => if i ∈ positions hh e s then 1 else 0)

theorem projection_norm : ‖projection hh e s‖ ≤ 1 := by
  rw [projection,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  split <;> simp

/-- Born probability of the one-jump address test. -/
def observe (X : Operator (dim W)) := ((projection hh e s * X).trace).re

theorem observe_eq (X : Operator (dim W)) :
    observe hh e s X =
      ∑ k : Fin r, (X (e (retained hh s k)) (e (retained hh s k))).re := by
  rw [observe,Matrix.trace,Complex.re_sum]
  simp only [projection,Matrix.diag_apply,Matrix.diagonal_mul,ite_mul,one_mul,zero_mul,
    apply_ite Complex.re,Complex.zero_re]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,positions,
    Finset.sum_map]
  rfl

theorem observe_error (X Y : Operator (dim W)) :
    |observe hh e s X - observe hh e s Y| ≤ (X-Y).traceNorm := by
  have hb := (Matrix.abs_trace_le_traceNorm (projection hh e s * (X-Y))).trans
    ((Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans
      (mul_le_of_le_one_left (Matrix.traceNorm_nonneg _) (projection_norm hh e s)))
  rw [Matrix.mul_sub,Matrix.trace_sub] at hb
  exact (Complex.abs_re_le_norm _).trans hb

/-- An encoded target has the original probabilities on the retained
labels. Any tail mass can be placed outside those labels. -/
def Preserves (e : Encoding n r h W) (f : Table n) (Y : Operator (dim W)) :=
  ∀ a, (Y (e a) (e a)).re =
    ‖beforeWord ((data f).rows (step r)) none (zeroLabel (width n) 1) a.val‖^2

theorem observe_preserves {f : Table n} {Y : Operator (dim W)} (hy : Preserves e f Y) :
    observe hh e s Y = expected f s r := by
  rw [observe_eq,expected]
  exact Finset.sum_congr rfl fun k _ => hy (retained hh s k)


/-- A full-diamond perturbation also perturbs the specified event when
the circuit starts on the all-zero basis state. -/
theorem observe_close (U V : Module.End ℂ (Operator (dim W))) {δ : ℝ} (hd : 0 ≤ δ)
    (hu : finiteDiamondNorm (U-V) ≤ ENNReal.ofReal δ) :
    |observe hh e s (U (probe ∅)) - observe hh e s (V (probe ∅))| ≤ δ := by
  have hx := Reset.test hd hu (probe ∅)
  rw [LocalBound.vacuum_norm,mul_one,LinearMap.sub_apply] at hx
  exact (observe_error hh e s _ _).trans hx

end Qatlib.Papers.LindbladSim16.MainResults.Preparation
