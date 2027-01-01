/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniqueness of the physical even-power target on L²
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


/-- Every candidate group with the stated derivative on the
Schwartz domain is approximated there by the same bounded
flows. No domain invariance is imposed on the candidate. -/
theorem candidate_limit (h : Solves (generators (2*d)).sum U) (t : ℝ) (v : Wave 1) :
    Tendsto (fun n => (approximation d n).act t (inclusion 1 v)) atTop
      (𝓝 (U t (inclusion 1 v))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.mp (velocity_limit d v)
  have h₂ := h₁.const_mul |t|
  rw [mul_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun _ => dist_nonneg) (fun n => ?_)
  rw [dist_comm,norm_sub_rev]
  exact flow_distance (approximation d n) U (inclusion 1 v) _ (h.1 _)
    (target_velocity h v) (fun u => target_commutes h n u _) t

/-- Two strongly generated unitary groups for the same even
power agree on the dense domain, and hence on all of L². -/
theorem agree {V : ℝ → Gate (Hilbert 1)}
    (hU : Solves (generators (2*d)).sum U) (hV : Solves (generators (2*d)).sum V) :
    U = V := by
  funext t
  apply LinearIsometryEquiv.ext
  intro z
  exact (Coupled.Schrodinger.dense 1).induction_on (p := fun w => U t w = V t w) z
    (isClosed_eq (U t).continuous (V t).continuous)
    (fun v => tendsto_nhds_unique (candidate_limit hU t v) (candidate_limit hV t v))

/-- The positive even-power oscillator has a unique physical
unitary group on L² with the prescribed generator on Schwartz
space. Its strong continuity and every finite graph-core
condition follow from this generator relation. -/
theorem unique_target (d : ℕ) : ∃! U, Solves (generators (2*d)).sum U := by
  obtain ⟨W,hW,_⟩ := existence d
  exact ⟨W,hW,fun _ h => agree h hW⟩

/-- The unique physical evolution, defined independently of
the chosen simulation parameters. -/
def evolution (d : ℕ) := (unique_target d).exists.choose

/-- The evolution solves the stated infinitesimal equation,
including its sign and physical coefficient. -/
theorem solves (d : ℕ) : Solves (generators (2*d)).sum (evolution d) :=
  (unique_target d).exists.choose_spec

/-- No additional regularity premise is needed to use the
single-input cutoff theorem for positive even powers. -/
theorem regular (d n : ℕ) : RegularTarget d n (evolution d) :=
  Or.inl (graph_core (solves d) n)

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
