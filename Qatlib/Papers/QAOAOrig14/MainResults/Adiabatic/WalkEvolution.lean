/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.WalkPath
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Interval

@[expose] public section

/-!
# Physical solution of the two-stage independent-set path

The first segment starts in the exact empty ket. Its output satisfies
the vanishing-residual hypothesis for the second segment.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

namespace LegalWalk

open Independent
open Qatlib.Papers.SwitchAdiab12.MainResults.Evolution (U)

variable {V : Type} [Fintype V] (G : SimpleGraph V)

open Qatlib.Papers.SwitchAdiab12.MainResults.Evolution (initial)

/-- The legal empty-string ket in the Hilbert register. -/
def vacuum := (EuclideanSpace.single (Independent.empty G) (1 : ℂ))

/-- The empty string maximizes the initial signed score. -/
theorem vacuum_top :
    Adiabatic.energy (op (-driver G)) (vacuum G) = peak (op (-driver G)) := by
  rw [negative_driver, vacuum, basis_energy]
  exact (table_peak (fun i => -cost G i) (M := -cost G (Independent.empty G))
    (fun j => neg_le_neg (by
      rw [(cost_zero_iff G _).mpr rfl];exact (cost_range G j).1)) rfl).symm

/-- Exact product of the two consecutive segment propagators. -/
def joined (τ : ℝ) :=
  U (line (op (mixer G)) (op (driver G))) τ 1 *
  U (line (op (-driver G)) (op (mixer G))) τ 1

/-- This product is exactly the physical-time propagation under the
piecewise-linear Hamiltonian of (46) and (47), for total duration 2τ. -/
theorem joined_physical {τ : ℝ} (hτ : 0 < τ) :
    U (fun t => op (path G (2*τ) t)) 1 (2*τ) = joined G τ := by
  let H := fun t => op (path G (2*τ) t)
  have hc : Continuous H := (toEuclideanCLM (𝕜 := ℂ) (n := Legal G)).toAlgEquiv.toLinearMap
    |>.continuous_of_finiteDimensional |>.comp (path_continuous G (by positivity))
  have h₁ := subinterval hc (smooth_line _ _).continuous
    (line_self (initial_self G) (self_op (mixer_hermitian G))) (a := 0) (τ := τ)
    (fun s hs => by rw [zero_add];exact (path_halves G hτ hs).1)
  have h₂ := subinterval hc (smooth_line _ _).continuous
    (line_self (self_op (mixer_hermitian G)) (self_op (driver_hermitian G))) (a := τ) (τ := τ)
    (fun s hs => by rw [show τ + s*τ = (1+s)*τ by ring];exact (path_halves G hτ hs).2)
  rw [initial hc,mul_one,zero_add] at h₁
  rw [← two_mul,h₁] at h₂
  exact h₂

/-- In the long-time limit the actual joined evolution has the largest
possible independent-set energy. No uniqueness is required at the end. -/
theorem joined_limit :
    Tendsto (fun τ => Adiabatic.energy (op (driver G)) (joined G τ (vacuum G))) atTop
      (𝓝 (peak (op (driver G)))) := by
  have hm := self_op (mixer_hermitian G)
  have hs := tracks_constant (initial_self G) (by simp [vacuum]) (vacuum_top G)
  have hi := hs.full (initial_self G) hm (first_simple G)
  exact hi.final_energy hm (self_op (driver_hermitian G)) (second_simple G)

end LegalWalk

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
