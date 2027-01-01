/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Idle
public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All-precision completion of the one-mode recursive count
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

/-- At positive order a single prescription works for all
nonnegative times, positive accuracies and normalized low inputs.
At the vacuum the cutoff can be zero as well. -/
theorem all_precision (hp : 0 < p) (ht : 0 ≤ t) (he : 0 < ε) {v : Fock.State}
    (hv : Fock.Low (m+1) v) (hn : ‖v‖ ≤ 1) :
    ‖Fock.target t v - Fock.run (addressed p m t ε) v‖ ≤ ε := by
  unfold addressed
  split_ifs with h
  · have hp' : 0 < t := by
      rcases ht.eq_or_lt with rfl|h'
      · simp only [mul_zero] at h
        exact (he.not_ge h).elim
      exact h'
    exact Fock.physical_accuracy hp m hp' he h hv hn
  change ‖Fock.target t v - v‖ ≤ ε
  exact (idle ht hv hn).trans ((mul_le_mul_of_nonneg_right (by linarith :
    (m:ℝ)+1/2 ≤ m+3) ht).trans (le_of_not_ge h))

/-- The stated fixed-order count with one block of rounding
overhead now covers arbitrary precisions at every positive
cutoff. The same list meets the low-subspace specification. -/
theorem all_count (hp : 0 < p) (hm : 0 < m) (ht : 0 ≤ t) (he : 0 < ε) :
    let w := addressed p m t ε
    ((w.length):ℝ) ≤ 640*Fock.shape p m t ε + sourceMacroCount 2 p ∧
    ∀ v : Fock.State, Fock.Low (m+1) v → ‖v‖ ≤ 1 → ‖Fock.target t v - Fock.run w v‖ ≤ ε := by
  refine ⟨?_,fun _ hv hn => all_precision hp ht he hv hn⟩
  unfold addressed
  split_ifs with h
  · have hp' : 0 < t := by
      rcases ht.eq_or_lt with rfl|h'
      · simp only [mul_zero] at h
        exact (he.not_ge h).elim
      exact h'
    exact (Fock.eq_fifteen hp hm hp' he h).1
  rw [List.length_nil,Nat.cast_zero]
  unfold Fock.shape sourceMacroCount
  positivity

/-- The fixed-parameter recursive asymptotics do not depend on
the added zero-block branch. -/
theorem same_eventually (ht : 0 < t) (ε : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ p : ℕ, addressed p m t ε = Fock.physical p m t ε := by
  filter_upwards [Fock.eventual_regime (ε := ε) ht] with m hm p
  exact ite_eq_left hm.2

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
