/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.QiteWarmSign

@[expose] public section

/-! A consumer of the exact printed warm-start energy counterexample. -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.GroundDBrakQiteWarm

open Qatlib.Papers.GroundDBrak24.MainResults.QiteWarmSign

/-- The printed matrix exponential step heats the unitary warm start at every positive step
below pi squared. -/
theorem printed_energy_increases (s : ℝ) (hs : 0 < s) (hsmall : s < Real.pi^2) :
    energy warm < energy (printed hamiltonian reference warm (Real.sqrt s)) :=
  printed_small_steps_heat s hs hsmall

open Matrix
open Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion (outer)
open scoped Matrix

/-- The reflections at an actual identity-rooted preparation differ at the operator level
even after multiplication by a global scalar. -/
theorem reached_reflections_inequivalent (z : ℂ) :
    let t := Complex.I * ((Real.pi / 2 : ℝ) : ℂ)
    reachedStandaloneᴴ * NormedSpace.exp (t • outer standaloneInitial) * reachedStandalone ≠
      z • (reachedStandalone * NormedSpace.exp (t • outer standaloneInitial) * reachedStandaloneᴴ) :=
  reachable_reflections_differ z

end QatlibTests.GroundDBrakQiteWarm
