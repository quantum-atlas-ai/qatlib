/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Readout
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Mesh
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Endpoints

@[expose] public section

/-!
# The variational limit of the Boolean algorithm, Equation (10)

First pass to large depth for each fixed runtime using the explicit
angle vectors. Then pass to large runtime on the continuous path.
Neither step uses an assumption on the limiting objective.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open Optimization
open Qatlib.Papers.SwitchAdiab12.MainResults.Evolution (U)

variable (C : Clauses V I)

/-- The time-dependent state at the end of a linear run, starting
from the positive uniform ket. -/
def annealed (τ : ℝ) :=
  U (line (op (mixer V)) (op (driver C.cost))) τ 1 (uniform V)

/-- The exact annealing schedule reaches classical optimal energy in
the long-time limit even in the presence of multiple optimal strings. -/
theorem annealing_limit :
    Tendsto (fun τ => energy (op (driver C.cost)) (annealed C τ)) atTop (𝓝 (best C)) := by
  rw [← driver_peak]
  exact adiabatic_maximum (self_op mixer_hermitian) (self_op (driver_hermitian _))
    (cube_simple C.cost) uniform_norm uniform_top

/-- The original alternating algorithm, evaluated at the explicit
angles, approaches the exact final energy for each fixed runtime. -/
theorem mesh_limit (τ : ℝ) :
    Tendsto (fun p : ℕ => objective C (angles τ p)) atTop
      (𝓝 (energy (op (driver C.cost)) (annealed C τ))) := by
  have ht := pulse_energy (self_op (mixer_hermitian (V := V)))
    (self_op (driver_hermitian C.cost)) τ (uniform V)
  simp only [objective,angles,← circuit_mean,mesh_program]
  exact ht

/-- A fixed positive runtime eventually gives admissible angles. -/
theorem eventually_feasible {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ᶠ p : ℕ in atTop, angles τ p ∈ box p := by
  have hi : Tendsto (fun p : ℕ => (p : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := hi.const_mul τ
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds Real.pi_pos)] with p hp
  exact angles_in_box hτ hp.le

/-- The limit of depth optima is at least the mean of every continuous run. -/
theorem annealed_le {τ : ℝ} (hτ : 0 ≤ τ) :
    energy (op (driver C.cost)) (annealed C τ) ≤ ⨆ p, maximum C p :=
  le_of_tendsto_of_tendsto (mesh_limit C τ) (depth_limit C).1
    ((eventually_feasible hτ).mono fun _ hp => le_maximum C hp)

/-- Equation (10) for arbitrary finite Boolean clauses, with the physical
circuit, the requested angle constraints, and an attained optimum at each depth. -/
theorem equation10 :
    Tendsto (maximum C) atTop (𝓝 (best C)) := by
  have he : best C = ⨆ p, maximum C p :=
    le_antisymm (le_of_tendsto (annealing_limit C)
      ((eventually_ge_atTop 0).mono fun _ hτ => annealed_le C hτ)) (depth_limit C).2
  rw [he]
  exact (depth_limit C).1

/-- Every positive target error can be met by the displayed sequence of
angles at all sufficiently large depths for a suitable positive runtime. -/
theorem near_optimal {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ p : ℕ in atTop,
      angles τ p ∈ box p ∧ best C - ε < objective C (angles τ p) := by
  obtain ⟨τ,hτ,h⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((annealing_limit C).eventually (lt_mem_nhds (sub_lt_self (best C) hε)))).exists
  exact ⟨τ,hτ,(eventually_feasible hτ.le).and
    ((mesh_limit C τ).eventually (lt_mem_nhds h))⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
