/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Uniform
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Cost
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.PrintedOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two reported complexity scales for the exact signed word
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}
open EvenCore.Population
open scoped Real
open Trajectory
variable {p : ℕ}

/-- The post-(15) scale with the printed coefficient one. -/
def post (m : ℕ) (t ε : ℝ) : ℝ := t * Real.exp (Real.sqrt (Real.log ((m:ℝ)*t/ε)))

/-- The same physical exact list meets both printed scales
whenever the respective scale is at least one. This is the
existence statement for signed words, independent of the choice
of the recursive formula or of its order. -/
theorem count (p m : ℕ) (t ε : ℝ) :
    Solution (generators 2) t (exactList t) ∧
      ((exactList t).length:ℝ) ≤ 6 * max 1 (Fock.shape p m t ε) ∧
      ((exactList t).length:ℝ) ≤ 6 * max 1 (post m t ε) := by
  have hh : ((exactList t).length:ℝ) ≤ 6 := by exact_mod_cast exact_length t
  have aux (x : ℝ) : ((exactList t).length:ℝ) ≤ 6 * max 1 x :=
    hh.trans (le_mul_of_one_le_right (by norm_num) (le_max_left _ _))
  exact ⟨(uniform t).1,aux _,aux _⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
