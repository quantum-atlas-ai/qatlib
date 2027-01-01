/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterTaylor.Evaluate
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Finite polynomial preparation of every original filter block
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterTaylor

open Matrix Finset
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource.AssembleFit (product product_work product_value)
open Qatlib.Papers.QImagTime19.MainResults.FilterScale (filterOp)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {X H : Matrix I I ℂ} {τ : ℝ} {b : ℕ}

open Qatlib.Papers.QImagTime19.MainResults.CutContraction (Filters filterTable)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space)
variable {N m n k r q l : ℕ} {F : Fin m → Finset (Fin N)} {A : Filters F}

/-- One time-step sign change and one real scaling per entry before
the Taylor recurrence. -/
def build (H : Matrix I I ℂ) (τ : ℝ) (b : ℕ) : Run (Matrix I I ℂ) :=
  (⟨(-τ) • H,1+2*(Fintype.card I)^2⟩ : Run (Matrix I I ℂ)).bind fun X =>
    (evaluate X (b+1)).bind fun M => ⟨M.2,0⟩

/-- Uniform scalar cost per original term. -/
def termCost (D b : ℕ) := 1 + 2*D^2 + (b+1)*(8*D^3 + 1 + 4*D^2)

omit [Nonempty I] in
theorem build_work (H : Matrix I I ℂ) (τ : ℝ) (b : ℕ) :
    (build H τ b).work = termCost (Fintype.card I) b := by
  simp only [build,Run.bind,evaluate_work,Nat.add_zero,termCost]

theorem build_error (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (b : ℕ) :
    ‖filterOp H τ - (build H τ b).value‖ ≤ |τ|/2^b := by
  simp only [build,Run.bind,evaluate_value]
  exact filter hH ht b

/-- Evaluate one matrix for each supplied term, independently of the
prefix length and of the cluster labels used later. -/
def table (A : Filters F) (τ : ℝ) (b : ℕ) : Run (Filters F) :=
  ⟨fun i => (build (A i) τ b).value,∑ i, (build (A i) τ b).work⟩

theorem table_error (hA : ∀ i, ‖A i‖ ≤ 1) (ht : |τ| ≤ 1/2) (b : ℕ) (i : Fin m) :
    ‖filterTable A τ i - (table A τ b).value i‖ ≤ |τ|/2^b :=
  build_error (hA i) ht b

theorem table_work (hf : ∀ i, (F i).card ≤ k) (A : Filters F) (τ : ℝ) (b : ℕ) :
    (table A τ b).work ≤ m*termCost (2^k) b := by
  change (∑ i, (build (A i) τ b).work) ≤ _
  calc
    _ ≤ ∑ _i : Fin m, termCost (2^k) b := by
      refine sum_le_sum fun i _ => ?_
      rw [build_work,show Fintype.card (F i → Bool) = _ from WindowWork.count (F i)]
      unfold termCost
      have h := hf i
      gcongr
    _ = _ := by simp

end Qatlib.Papers.QImagTime19.MainResults.FilterTaylor
