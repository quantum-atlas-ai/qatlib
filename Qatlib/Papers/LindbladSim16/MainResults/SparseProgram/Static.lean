/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseData.Accuracy
public import Qatlib.Papers.LindbladSim16.MainResults.Meters.Power

@[expose] public section

/-!
# The reference input fixes every non-selector load
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseProgram

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m b a l : ℕ} {S t ε τ : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank lists device)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (jumps indicators uniform)
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Native (pair Compiles)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (zeroLabel)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped Classical

variable {h k r q u g : ℕ} {v : Fin D ≃ Reg n}
set_option synthInstance.maxSize 4096

variable (v : Fin D ≃ Reg n) (l : ℕ) (hS : 0 < S) (ω : Instance D m d S) (t : ℝ)

/-- Jump probabilities depend only on the known l₁ masses of
coefficients. The reference is the zero sparse input. -/
theorem jump_table :
    Draw.jumpTable (lists v l hS ω) t = Draw.jumpTable (lists v l hS (blank D m d hS)) t := by
  funext j
  cases j <;> rfl

theorem background :
    Mass.background (lists v l hS ω) t =
      Mass.background (lists v l hS (blank D m d hS)) t := rfl

theorem outer (W : Matrix (Fin r) (Fin r) ℂ) (o : Fin r) (h : ℕ) :
    jumps (lists v l hS ω) t W o h = jumps (lists v l hS (blank D m d hS)) t W o h := by
  have hv : (lists v l hS ω).v = (lists v l hS (blank D m d hS)).v := rfl
  simp only [jumps,Rejection.jumpLoad,Draw.jumpPrior,jump_table v l hS ω t,
    background v l hS ω t,hv]

theorem drift_table :
    Conditional.driftTable (lists v l hS ω) t =
      Conditional.driftTable (lists v l hS (blank D m d hS)) t := by
  funext x
  rw [Conditional.driftTable,Conditional.driftTable,SparseData.coefficients v l hS ω t]

theorem marks :
    Conditional.coefficients (lists v l hS ω) t =
      Conditional.coefficients (lists v l hS (blank D m d hS)) t := by
  funext j x
  rw [Conditional.coefficients,Conditional.coefficients,SparseData.coefficients v l hS ω t]

/-- Conditional drift and mark preparation use the same ordinary
unitaries even for unreachable branches. -/
theorem inner (W : Matrix (Fin r) (Fin r) ℂ) (o : Fin r) (h : ℕ) :
    indicators (h:=h) (lists v l hS ω) t W o =
      indicators (lists v l hS (blank D m d hS)) t W o := by
  funext p
  simp only [indicators,Rejection.conditional,Rejection.driftLoad,Rejection.markLoad,
    Conditional.driftPrior,drift_table v l hS ω t,background v l hS ω t,marks v l hS ω t]

end Qatlib.Papers.LindbladSim16.MainResults.SparseProgram
