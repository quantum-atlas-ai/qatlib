/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiScore.Finish
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A finite real-arithmetic local solver with a dyadic objective certificate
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

/-- The initial basis element is used only to seed the pivot search.
All data-dependent choices are numerical comparisons. -/
def solve (e : I ≃ Fin (2^q)) (x : I) (l : ℕ) (X : Matrix I I ℂ) :=
  (execute e x X (batches q l)).bind finish

/-- Work in real additions, multiplications, divisions, comparisons and
nonnegative square roots. Integer wire indexing is separate. -/
def charge (q l : ℕ) :=
  batches q l * (320*(2^q)^4) + (2^q*8 + ((2^q)^2 + 16*(2^q)^3))

theorem amount (e : I ≃ Fin (2^q)) (x : I) (l : ℕ) (X : Matrix I I ℂ) :
    (solve e x l X).work ≤ charge q l := by
  have he := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hw := finish_work (execute e x X (batches q l)).value
  rw [he] at hw
  exact Nat.add_le_add (execution_cost _ _ _ _) hw

theorem accuracy (e : I ≃ Fin (2^q)) (x : I) (l : ℕ) {X : Matrix I I ℂ}
    (hx : X.traceNorm ≤ 4) : Near X (solve e x l X).value (1 / 2^l) := by
  simp only [solve,Run.bind]
  exact finish_score (execution_basis e x X (batches q l)) (precision q l e x hx)

theorem mono {q' : ℕ} (h : q ≤ q') (l : ℕ) : charge q l ≤ charge q' l := by
  unfold charge batches
  gcongr

end Qatlib.Papers.QImagTime19.MainResults.JacobiSolver
