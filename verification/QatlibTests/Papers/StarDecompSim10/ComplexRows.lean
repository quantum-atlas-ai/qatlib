/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarDecompSim10.MainResults.GalaxySimulation.SourceGalaxySimulation
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! # The old complex star action omits conjugation on the reverse edge

This is a concrete defect of the old Kpure model. It is not a counterexample
to the paper's Hermitian Hamiltonian or to its quantum evolution theorem.
-/

set_option autoImplicit false
noncomputable section
namespace QatlibTests.Papers.StarDecompSim10.ComplexRows
open Qatlib.Papers.StarDecompSim10.MainResults.GalaxySimulation

/-- A genuine two-vertex one-edge record with imaginary weight. -/
def imagStar : StarDesc 2 1 where
  center := 0
  nbr := fun _ => some 1
  wt := fun _ => Complex.I

/-- The old forward action carries coefficient i. -/
theorem forward : Kpure (0,some imagStar) (1,some imagStar)=Complex.I := by
  simp [Kpure,imagStar]

/-- The old reverse action also carries i, instead of its complex conjugate. -/
theorem backward : Kpure (1,some imagStar) (0,some imagStar)=Complex.I := by
  simp [Kpure,imagStar,leafWt]

/-- The actual old matrix coefficients fail the Hermitian conjugate-symmetry condition. -/
theorem notHermitian : Kpure (0,some imagStar) (1,some imagStar) ≠
    star (Kpure (1,some imagStar) (0,some imagStar)) := by
  rw [forward,backward]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

end QatlibTests.Papers.StarDecompSim10.ComplexRows
