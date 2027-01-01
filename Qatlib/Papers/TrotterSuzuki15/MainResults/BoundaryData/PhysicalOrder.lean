/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Subpower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The optimizing recursion order in the physical parameters
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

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


namespace Order
variable {c : ℕ → ℝ} {a b X Y : ℝ}


/-- The dimensionless ratio that is raised to the inverse
product order in the charge. -/
def ratio (q m : ℕ) (t ε : ℝ) := t*width m^(2*q)/ε

/-- The physical time scale multiplying the order-dependent
root of the ratio. -/
def duration (q m : ℕ) (t : ℝ) := t*width m^(q-2)

/-- The ratio is exactly t m^(q/2)/ε. -/
theorem ratio_eq (q m : ℕ) (t ε : ℝ) :
    ratio q m t ε = t*(m:ℝ)^((q:ℝ)/2)/ε := by
  rw [ratio,width_power (by positivity)]
  push_cast
  rw [show 2*(q:ℝ)/4 = q/2 by ring]

/-- The prefactor is exactly t m^(q/4−1/2). -/
theorem duration_eq (hq : 2 ≤ q) (m : ℕ) (t : ℝ) :
    duration q m t = t*(m:ℝ)^((q:ℝ)/4-1/2) := by
  rw [duration,width_power (by positivity),Nat.cast_sub hq]
  push_cast
  rw [show ((q:ℝ)-2)/4 = q/4-1/2 by ring]

/-- The physical order selection based on the full integer
list lengths. -/
def chosen (c : ℕ → ℝ) (q m : ℕ) (t ε : ℝ) :=
  winner c (ratio q m t ε) (duration q m t)

/-- The real-time pulse list selected by this finite search. -/
def schedule (c : ℕ → ℝ) (q m : ℕ) (t ε : ℝ) :=
  scheme q (chosen c q m t ε) m (c (chosen c q m t ε)) t ε

/-- The transformed segment count is the physical count. -/
theorem blocks_eq (c : ℕ → ℝ) (q m : ℕ) (t ε : ℝ) (k : ℕ) :
    blocks c (ratio q m t ε) (duration q m t) k =
      subdivisions q k (c k) (width m) t ε := by
  rw [blocks,subdivisions,demand,ratio,duration,
    show 2*(c k+1)*(t*width m^(2*q)/ε) = 2*(c k+1)*t*width m^(2*q)/ε by ring]

/-- The quantity minimized is exactly the length of the
physical recursive product at that order. -/
theorem cost_eq (c : ℕ → ℝ) (q m : ℕ) (t ε : ℝ) (k : ℕ) :
    cost c (ratio q m t ε) (duration q m t) k =
      (scheme q k m (c k) t ε).length := by
  rw [cost,blocks_eq,scheme,word_length]

/-- The actual schedule realizes the minimum including the
integer rounding cost of each candidate. -/
theorem schedule_length (c : ℕ → ℝ) (q m : ℕ) (t ε : ℝ) :
    (schedule c q m t ε).length = minimum c (ratio q m t ε) (duration q m t) :=
  (cost_eq c q m t ε _).symm

/-- Global order optimality within this particular family of
certified schedules. No competing simulation model is included. -/
theorem schedule_minimal (c : ℕ → ℝ) (q m : ℕ) (t ε : ℝ) (k : ℕ) :
    (schedule c q m t ε).length ≤ (scheme q k m (c k) t ε).length := by
  rw [schedule_length,← cost_eq]
  exact minimal _ _ _ _

end Order

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
