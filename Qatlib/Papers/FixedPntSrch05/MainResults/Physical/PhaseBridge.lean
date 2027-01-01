/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Database
public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.ClockWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Linking the recursive π/3 word to the controlled measurement algorithm

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open Qatlib.Papers.QuantumSearch05.MainResults
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
variable [Fintype I] [DecidableEq I] {U P : Matrix I I ℂ} {ψ : QState I}

namespace Phase

/-- Boolean marking predicate as the finite set used by the phase algorithm. -/
def marked (M : I → Bool) := Finset.univ.filter (fun x => M x = true)

omit [DecidableEq I] in
/-- Both pointwise Born conventions describe the same event. -/
theorem same_event (M : I → Bool) (v : QState I) :
    MeasureProb v (marked M) = mass M true v := by
  rw [MeasureProb,marked,Finset.sum_filter,mass_sum]

/-- The physical projector has the coordinate restriction used by the flag oracle. -/
theorem mark_action (M : I → Bool) (v : QState I) :
    Projector (marked M) *ᵥ v = keep M true v := by
  funext i
  simp [Projector,mulVec_diagonal,marked,keep]

/-- Initial and final probabilities can also be expressed as projective masses. -/
theorem same_projection (M : I → Bool) (v : QState I) :
    ProjectiveBranchMass (Projector (marked M)) true v = mass M true v :=
  (projectiveBranchMass_projector _ _).trans (same_event M v)

/-- Direct comparison with the existing recursive iterate at its exact
number of target queries. -/
theorem same_failure (M : I → Bool) (hu : U ∈ unitaryGroup I ℂ) (s : I) (k : ℕ) :
    mass M false (iterate U (Projector (marked M)) s k *ᵥ Ket s) =
      experiment M (1/2) U s (queries k) false := by
  have hp := projector_isOrthogonalProjector (marked M)
  have h := normalized_applyGate hu (normalized_ket s)
  have hn := normalized_applyGate (iterate_unitary _ _ s hu hp k) (normalized_ket s)
  unfold ApplyGate at hn
  rw [missed M hn,← same_projection,iterate_failure _ _ _ hu hp,same_projection,
    (figure_two M hu s _).1,missed M h,three_pow_eq_two_mul_queries]
  rfl

/-- The equality is for the actual prepared word with forward and adjoint calls. -/
theorem matched_word (M : I → Bool) (hu : U ∈ unitaryGroup I ℂ) (s : I) (k : ℕ) :
    let w := fixedPointTargetWord s k
    let V := evaluatePrepared (sourcePhaseShift (Projector (marked M))) U w
    preparedDataQueries w = queries k ∧ preparedInputQueries w = 2*queries k+1 ∧
      preparedFixedGates w = queries k ∧
      mass M false (V *ᵥ Ket s) = experiment M (1/2) U s (preparedDataQueries w) false := by
  obtain ⟨ha,hb,hc⟩ := fixed_point_target_word_counts s k
  refine ⟨ha,hb,hc,?_⟩
  rw [ha,fixed_point_target_word_evaluate,same_failure M hu]

end Phase

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
