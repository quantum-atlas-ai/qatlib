/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QAOAScaling23.QuantumPrep.SourcePreparation

/-! Strict ordinary-module consumer for the LABS preparation. -/

open Qatlib.Papers.QAOAScaling23
open Qatlib.Foundations.PureStateMath
open scoped Matrix Classical

set_option warningAsError true in
example (N : ℕ) (angles : List (ℝ × ℝ)) :
    preparation N angles ∈ Matrix.unitaryGroup (Reg N) ℂ :=
  preparation_unitary N angles

set_option warningAsError true in
example (N : ℕ) (angles : List (ℝ × ℝ)) :
    optimalMass N angles = MeasureProb
      (preparation N angles *ᵥ Ket (ZeroStr N))
      (Finset.univ.filter fun x => ∀ y : Reg N,
        Qatlib.Papers.QAOAScaling23.LABSDefs.energy x ≤ Qatlib.Papers.QAOAScaling23.LABSDefs.energy y) := by
  classical
  exact optimalMass_eq_measureProb N angles
