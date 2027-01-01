/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Bounded
public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The bounded groups commute with every approximating generator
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


/-- Unitary groups used to construct the target. They enter
only the existence proof. Simulation uses the original pair. -/
def approximation (d n : ℕ) : Flow (Hilbert 1) := boundedFlow (speed_skew d n)

/-- The residual commutes with each of its real partial sums. -/
theorem commute_sum (d n : ℕ) : Commute (residual d) (partialSum d n) := by
  induction n with
  | zero => rw [partialSum]; exact Commute.zero_right _
  | succ n ih =>
    rw [partialSum]
    exact ih.add_right ((Commute.refl _).pow_right _)

/-- Each bounded unitary approximation commutes with the
residual, by absolute convergence of its operator exponential. -/
theorem approximation_residual (d n : ℕ) (t : ℝ) (v : Hilbert 1) :
    residual d ((approximation d n).act t v) =
      (approximation d n).act t (residual d v) := by
  have hs : Commute (residual d) (speed d n) :=
    (commute_sum d n).smul_right (-Complex.I/2)
  have ht : Commute (residual d) (t • speed d n) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [mul_apply_eq_comp,mul_apply_eq_comp,smul_apply,smul_apply,
      show residual d (t • speed d n w) = t • residual d (speed d n w)
        from map_smul ((residual d).restrictScalars ℝ) _ _]
    exact congrArg (t • ·) (DFunLike.congr_fun hs.eq w)
  exact DFunLike.congr_fun ht.exp_right.eq v

/-- Commutation with the residual implies commutation with
every bounded approximating generator. -/
theorem speed_commutes {G : Gate (Hilbert 1)}
    (h : ∀ v, residual d (G v) = G (residual d v)) (n : ℕ) (v : Hilbert 1) :
    (approximation d n).gen (G v) = G ((approximation d n).gen v) := by
  have hp (j : ℕ) : (residual d ^ j) (G v) = G ((residual d ^ j) v) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,h]
  have hs (j : ℕ) : partialSum d j (G v) = G (partialSum d j v) := by
    induction j with
    | zero => simp [partialSum]
    | succ j ih =>
      rw [partialSum,add_apply,add_apply,ih,hp,map_add]
  change (-Complex.I/2) • partialSum d n (G v) = G ((-Complex.I/2) • partialSum d n v)
  rw [map_smul,hs]

/-- The bounded flows are compatible in the precise sense
needed to compare their velocities. -/
theorem compatible (d : ℕ) (v : Hilbert 1) (n m : ℕ) (t : ℝ) :
    (approximation d m).gen ((approximation d n).act t v) =
      (approximation d n).act t ((approximation d m).gen v) :=
  speed_commutes (approximation_residual d n t) m v

/-- Strong convergence of the generator approximations on
the test domain, with the physical coefficient restored. -/
theorem velocity_limit (d : ℕ) (v : Wave 1) :
    Tendsto (fun n => (approximation d n).gen (inclusion 1 v)) atTop
      (𝓝 (inclusion 1 ((generators (2*d)).sum v))) :=
  speed_limit d v

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
