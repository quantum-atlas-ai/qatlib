/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PulseTolerance.Step
public import Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth.Curve
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Interface for selecting one pulse on the active qubits
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterProgram

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space transition)
open Qatlib.Papers.QImagTime19.MainResults.WindowProgram (rightStar scalarCost)
open Qatlib.Papers.QImagTime19.MainResults.ClusterData (acquire cost)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone (gates)
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.PulseTolerance (Near)

variable {N d m n k r q l L : ℕ} {S T : Finset (Fin N)}
    {F : Fin m → Finset (Fin N)} {p : Fin N ↪ (Fin d → ℤ)}
    {a : Fin N → State Bool} {A : Filters F} {τ β C v ε : ℝ}

/-- One local solve with a supplied dyadic precision index. -/
abbrev Solver (N : ℕ) :=
  ∀ T : Finset (Fin N), Matrix (Space T) (Space T) ℂ → ℕ →
    Run (Matrix.unitaryGroup (Space T) ℂ)

/-- An additive deficit in the unnormalized real trace objective is enough. -/
def Accurate (s : Solver N) : Prop :=
  ∀ (T : Finset (Fin N)) (X : Matrix (Space T) (Space T) ℂ) (l : ℕ), X.traceNorm ≤ 4 → Near X (s T X l).value (1/2^l)

/-- A uniform cost bound at the requested domain size and precision. -/
def Charge (s : Solver N) (q l h : ℕ) : Prop :=
  ∀ T : Finset (Fin N), T.card ≤ q → ∀ X, (s T X l).work ≤ h

/-- The exact primitive consumes one SVD. The work explicitly charged
here is the transpose and product of the two singular-vector matrices. -/
def svd : Solver N := fun _ X _ =>
  let h := Matrix.exists_svd_sqrt_eigenvalues X
  ⟨h.choose_spec.choose * star h.choose,(WindowProgram.solve X).work⟩

theorem svd_accurate : Accurate (svd (N:=N)) := by
  intro T X l _
  have h := PulseTolerance.optimal 0 X 0 (by positivity : (0:ℝ) ≤ 1/2^l)
  have he : LocalSolver.cross 0 0 X = X := by
    simp [LocalSolver.cross,FilterScale.filterOp]
  rw [←he]
  exact h

theorem svd_charge (q l : ℕ) : Charge (svd (N:=N)) q l (scalarCost (2^q)) := by
  intro T ht X
  change (WindowProgram.solve X).work ≤ _
  rw [WindowProgram.solve_work,WindowWork.count]
  exact Nat.add_le_add
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) ht) _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) ht) _))

end Qatlib.Papers.QImagTime19.MainResults.ClusterProgram
