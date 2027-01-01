/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Recurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Attraction of the recursive readout versus repeated powers of one unitary

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open scoped Kronecker
open Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I] {U : Matrix I I ℂ}

/-- For a single repeated unitary, convergence of the measured event probability
already implies that every finite-time probability equals the limit. -/
theorem repeated_born (hu : U ∈ unitaryGroup I ℂ) (s : I) (M : Finset I) {a : ℝ}
    (h : Tendsto (fun j : ℕ => MeasureProb (U^j *ᵥ Ket s) M) atTop (𝓝 a)) (r : ℕ) :
    MeasureProb (U^r *ᵥ Ket s) M = a := by
  refine repeated_statistic hu (fun V => MeasureProb (V *ᵥ Ket s) M) ?_ h r
  have he (V : Matrix I I ℂ) (i) : (V *ᵥ Ket s) i = V i s :=
    applyGate_eq_mulVec_ket _ _ _
  simp only [MeasureProb,BornProb,he]
  fun_prop

/-- A nonconstant sequence of powers cannot accumulate probability one in
an event whose single-step probability is strictly less than one. -/
theorem not_power (hu : U ∈ unitaryGroup I ℂ) (s : I) (M : Finset I)
    (hs : MeasureProb (U *ᵥ Ket s) M < 1) :
    ¬Tendsto (fun j : ℕ => MeasureProb (U^j *ᵥ Ket s) M) atTop (𝓝 1) := by
  intro h
  have hh := repeated_born hu s M h 1
  rw [pow_one] at hh
  exact hs.ne hh

/-- Section 4.1 concerns a changing recursive word. For every positive
initial success its actual marked probability tends to one. -/
theorem recursive_limit (hu : U ∈ unitaryGroup I ℂ) (s : I) (M : Finset I)
    (hs : 0 < MeasureProb (U *ᵥ Ket s) M) :
    Tendsto (fun j => MeasureProb (iterate U (Projector M) s j *ᵥ Ket s) M)
      atTop (𝓝 1) := by
  have hx : MeasureProb (U *ᵥ Ket s) M ≤ 1 :=
    measureProb_le_one (normalized_applyGate hu (normalized_ket s)) _
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hx)
    (by linarith only [hs] : 1-MeasureProb (U *ᵥ Ket s) M < 1)
  have ha := (he.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 3))).const_sub 1
  rw [sub_zero] at ha
  refine ha.congr' (Eventually.of_forall fun j => ?_)
  have h := iterate_failure _ _ s hu (projector_isOrthogonalProjector M) j
  rw [projectiveBranchMass_projector,projectiveBranchMass_projector] at h
  simp only [Function.comp_apply,← h,sub_sub_cancel]

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
