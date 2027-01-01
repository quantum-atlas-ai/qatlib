/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.PhaseAvoidance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A six-state modular clock for both phase recursions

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

open Recovery

/-- Actual readout ignoring the auxiliary six-dimensional system after a
prepared query word. -/
def modular (M : I → Bool) (V : Matrix I I ℂ) (s : I) (w : List (PreparedStep I)) :=
  let v := evaluatePrepared (sixOracle (marked M)) (beside V) (w.map extendStep) *ᵥ loaded (Ket s)
  ∑ x ∈ marked M, ∑ a, BornProb v (x,a)

/-- The clock separates at every readout. Both forward and inverse calls
are accounted for by the same prepared-word semantics. -/
theorem read_clock (M : I → Bool) (V : Matrix I I ℂ) (s : I) (w : List (PreparedStep I)) :
    modular M V s w =
      mass M true (evaluatePrepared (sourcePhaseShift (Projector (marked M))) V w *ᵥ Ket s) := by
  rw [modular,extend_execution,← same_event]
  simp only [loaded_mass,MeasureProb]

/-- The original modular phase word and the measured algorithm at its
maximum budget have precisely the same terminal success. -/
theorem positive (M : I → Bool) (hu : U ∈ unitaryGroup I ℂ) (s : I) (k : ℕ) :
    let w := fixedPointTargetWord s k
    preparedDataQueries (w.map extendStep) = queries k ∧
      modular M U s w = experiment M (1/2) U s (queries k) true := by
  refine ⟨(clock_counts s k).1,?_⟩
  rw [read_clock,fixed_point_target_word_evaluate]
  have hp := projector_isOrthogonalProjector (marked M)
  have hn := normalized_applyGate (iterate_unitary _ _ s hu hp k) (normalized_ket s)
  unfold ApplyGate at hn
  rw [complement M hn,same_failure M hu,(figure_two M hu s _).1,(figure_two M hu s _).2]

/-- With either opposite sign choice the same modular hardware produces
the original-target avoidance probability. -/
theorem negative (b : Bool) (M : I → Bool) (hu : U ∈ unitaryGroup I ℂ) (s : I) (k : ℕ) :
    let w := reversed b s k
    preparedDataQueries (w.map extendStep) = queries k ∧
      modular M U s w = avoided M (ApplyGate U (Ket s)) (queries k) := by
  have he := (counts b s k).1
  refine ⟨(extend_counts _).1.trans he,?_⟩
  rw [read_clock,← he]
  exact same_avoidance b M hu s k

/-- Ancillary dimensions of the specific measured, modular, and recursively
allocated binary registers. No lower bound over other oracle models is used. -/
theorem dimensions (n : ℕ) :
    Fintype.card (Bool × Bool) = 4 ∧ Fintype.card (Fin 6) = 6 ∧
    Fintype.card (Fin n → Bool) = 2^n := by
  exact ⟨ancillary_dimension,Fintype.card_fin _,card_reg _⟩

end Phase

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
