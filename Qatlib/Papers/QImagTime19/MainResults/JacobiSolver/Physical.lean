/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiSolver.Scale
public import Qatlib.Papers.QImagTime19.MainResults.ClusterProgram.Solver
public import Qatlib.Papers.QImagTime19.MainResults.Resource.SiteOrder

@[expose] public section

/-!
# Apply the numerical solver on the exact pulse coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiSolver

open Matrix Finset
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy (error entry)
open Qatlib.Papers.QImagTime19.MainResults.JacobiIteration (Frame Represents)
open Qatlib.Papers.QImagTime19.MainResults.PulseTolerance (Near)

variable {I : Type} [Fintype I] [DecidableEq I]
  {i j : I} {X Y : Matrix I I ℂ} {F : Frame I} {η : ℝ}

open Qatlib.Papers.QImagTime19.MainResults.JacobiIteration
  (batches execute execution_cost execution_basis precision)
open Qatlib.Papers.QImagTime19.MainResults.JacobiScore
  (finish finish_work finish_score)

variable {q l : ℕ}

open Qatlib.Foundations.PureStateMath (bitVecEquiv)
open Qatlib.Papers.QImagTime19.MainResults.ClusterProgram (Solver Accurate Charge)

variable {N : ℕ}

/-- Use the ordered physical sites for binary coordinates. The all-zero
address seeds every scan, including a domain with only one basis state. -/
def localSolve : Solver N := fun T X l =>
  solve ((SiteOrder.compact T).trans (bitVecEquiv T.card)) (fun _ => false) l X

theorem accurate : Accurate (localSolve (N:=N)) := by
  intro T X l hx
  exact accuracy ((SiteOrder.compact T).trans (bitVecEquiv T.card)) _ l hx

theorem charged (q l : ℕ) : Charge (localSolve (N:=N)) q l (charge q l) := by
  intro T ht X
  exact (amount ((SiteOrder.compact T).trans (bitVecEquiv T.card)) _ l X).trans (mono ht l)

end Qatlib.Papers.QImagTime19.MainResults.JacobiSolver
