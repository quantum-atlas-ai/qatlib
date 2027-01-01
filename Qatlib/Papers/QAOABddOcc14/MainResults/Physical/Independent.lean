/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.Cone

@[expose] public section

/-!
# Independence of two scores read from a single physical output
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Physical



open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Matrix
open Qatlib.Papers.QAOACSP16.TypicalQaoa
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V J : Type} [DecidableEq V] [Fintype V] [Fintype J] [DecidableEq J]
  (C : Clauses V J)

open Sampling

/-- Measurement law of the one-layer program at unrestricted real angles. -/
def draw (β γ : ℝ) := law C (p := 1) (fun _ => β) (fun _ => γ)

omit [DecidableEq J] in
/-- General diagonal readout in the initial product state. -/
theorem read (β γ : ℝ) (f : (V → Bool) → ℝ) :
    ((draw C β γ).expect f : ℂ) =
      Graph.vacuum (pull (step β γ C.cost) (driver f)) := by
  unfold draw law FinDist.expect
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  rw [← expectation_born,heisenberg,circuit,circuit,Matrix.one_mul]
  rfl

omit [DecidableEq J] in
/-- A single shot reads the joint product, with no fresh preparation. -/
theorem joint (i j : J) (β γ : ℝ) :
    ((draw C β γ).expect (fun x => C.score i x * C.score j x) : ℂ) =
      Graph.vacuum (pull (step β γ C.cost) (driver (C.score i)) *
        pull (step β γ C.cost) (driver (C.score j))) := by
  have h : driver (fun x => C.score i x * C.score j x) =
      driver (C.score i) * driver (C.score j) := by
    rw [driver,driver,driver,Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    exact Complex.ofReal_mul _ _
  have hu : step β γ C.cost * (step β γ C.cost)ᴴ = 1 := (step_unitary _ _ _).2
  rw [read,h]
  unfold pull
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (step β γ C.cost) (step β γ C.cost)ᴴ,hu,Matrix.one_mul]

/-- Disjoint zones imply zero measurement covariance at arbitrary angles. -/
theorem separate (i j : J) (β γ : ℝ) (h : Disjoint (zone C i) (zone C j)) :
    scoreCovariance (draw C β γ) (C.score i) (C.score j) = 0 := by
  apply sub_eq_zero.mpr
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,joint,read,read]
  exact Graph.vacuum_factor (local_pull C i β γ) (local_pull C j β γ) h

end Qatlib.Papers.QAOABddOcc14.MainResults.Physical
