/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Coupling
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit search time

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}


/-- Physical evolution time for the calibrated Hamiltonian. -/
def stopping (H : Matrix V V ℂ) (z : EuclideanSpace ℂ V) (ε : ℝ) :=
  Real.pi/(2*ε*amplitude H z)

/-- The time is positive and realizes the desired relative phase. -/
theorem Prepared.clock (h : Prepared H s w z c ε) :
    0 < stopping H z ε ∧ ε*amplitude H z * stopping H z ε = Real.pi/2 := by
  have hp := h.small.1
  have ha := h.amp_pos
  unfold stopping
  exact ⟨by positivity,by field_simp⟩

/-- Explicit constants for the inverse-overlap time scale. -/
theorem Prepared.duration (h : Prepared H s w z c ε) :
    Real.pi/2 ≤ ε*stopping H z ε ∧ ε*stopping H z ε ≤ Real.pi/(1-c) := by
  have hp := h.small.1
  have ht := h.clock.1
  have ha : amplitude H z * (ε*stopping H z ε) = Real.pi/2 := by
    rw [← mul_assoc,mul_comm (amplitude H z),h.clock.2]
  constructor
  · exact ha.ge.trans (mul_le_of_le_one_left (by positivity) h.amp_le)
  rw [le_div_iff₀ (sub_pos.mpr h.gap.bounds.2)]
  linarith [mul_le_mul_of_nonneg_right h.amp_lower (mul_pos hp ht).le]

/-- The loss coefficient in the bound on the norm of the final state. -/
def waveCost (c : ℝ) := (4+12*(Real.pi/(1-c)))/(1-c)

/-- Probability loss coefficient, uniform over the dimension and the target. -/
def readCost (c : ℝ) := 1+2*waveCost c

/-- Integrated residual plus the error in the initial condition. -/
theorem Prepared.cost (h : Prepared H s w z c ε) :
    4*ε/(1-c) + 2*stopping H z ε*(6*ε^2/(1-c)) ≤ waveCost c*ε := by
  have hn := sub_pos.mpr h.gap.bounds.2
  have hp := h.small.1
  calc
    _ = (4+12*(ε*stopping H z ε))/(1-c)*ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [h.duration.2]) hn.le) hp.le

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
