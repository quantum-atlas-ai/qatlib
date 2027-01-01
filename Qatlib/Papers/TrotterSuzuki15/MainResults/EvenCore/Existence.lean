/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Approximants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Existence of the actual unitary dynamics for even powers
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}


/-- The bounded groups have a strong Cauchy limit on every
input of the physical Hilbert space. -/
theorem cauchy_group (d : ℕ) (t : ℝ) (z : Hilbert 1) :
    CauchySeq (fun n => (approximation d n).act t z) := by
  refine cauchy_dense (Coupled.Schrodinger.dense 1) (fun v u => ?_) t z
  exact cauchy_at _ _ (compatible d (inclusion 1 v)) (velocity_limit d v).cauchySeq u

/-- A physical target exists for each positive even potential
power. It is obtained from a sequence of bounded groups, with
the stated derivative on the original Schwartz domain. -/
theorem existence (d : ℕ) :
    ∃ U, Solves (generators (2*d)).sum U ∧
      ∀ t v, Tendsto (fun n => (approximation d n).act t v) atTop (𝓝 (U t v)) := by
  obtain ⟨W,hw,hz,ha⟩ := group_limit (cauchy_group d)
  refine ⟨W,⟨hz,ha,fun v => ?_⟩,hw⟩
  exact limit_derivative (compatible d (inclusion 1 v)) (velocity_limit d v)
    (fun t => hw t (inclusion 1 v)) (hz _)

/-- The constructed target is strongly continuous on all
inputs, including those outside the domain of its generator. -/
theorem unitary_target (d : ℕ) :
    ∃ U, Solves (generators (2*d)).sum U ∧ ∀ v, Continuous fun t => U t v := by
  obtain ⟨U,hU,_⟩ := existence d
  exact ⟨U,hU,hU.continuous⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
