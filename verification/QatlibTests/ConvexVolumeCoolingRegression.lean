/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ConvexVolEst19.GibbsCooling.PartitionBounds
import Qatlib.Papers.ConvexVolEst19.PhaseAccuracy.CountedDetection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Concrete Gibbs and phase-reflection consumers

The Gibbs examples use exponential densities on the positive real half-line at distinct
temperatures. The phase examples use the two eigenspaces of the Pauli Z gate and test
the reflection on a superposition with both coefficients nonzero.
-/

open MeasureTheory
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.ConvexVolEst19.GibbsCooling
open Qatlib.Papers.ConvexVolEst19.PhaseAccuracy

namespace QatlibTests.ConvexVolumeCoolingRegression

noncomputable section

/-- The reference measure for the exponential densities on the positive half-line. -/
private def positiveVolume : Measure ℝ := volume.restrict (Set.Ioi 0)

/-- The half-line partition integral is the reciprocal of the positive inverse temperature. -/
private theorem half_line_partition (a : ℝ) (ha : 0 < a) :
    partition positiveVolume id a = 1 / a := by
  simpa [positiveVolume, partition, one_div] using
    (integral_exp_mul_Ioi (a := -a) (by linarith) 0)

example :
    (∫ x, Real.sqrt (gibbsDensity positiveVolume id 2 x) *
      Real.sqrt (gibbsDensity positiveVolume id 3 x) ∂positiveVolume) =
      (2 / 5) / (Real.sqrt (1 / 2) * Real.sqrt (1 / 3)) := by
  have ha : 0 < partition positiveVolume id 2 := by rw [half_line_partition]; all_goals norm_num
  have hb : 0 < partition positiveVolume id 3 := by rw [half_line_partition]; all_goals norm_num
  rw [gibbs_overlap_eq positiveVolume id 2 3 ha hb,
    half_line_partition, half_line_partition, half_line_partition] <;> norm_num

example : (∫ x, gibbsDensity positiveVolume id 3 x ^ 2 /
    gibbsDensity positiveVolume id 2 x ∂positiveVolume) = 9 / 8 := by
  have ha : 0 < partition positiveVolume id 2 := by rw [half_line_partition]; all_goals norm_num
  have hb : 0 < partition positiveVolume id 3 := by rw [half_line_partition]; all_goals norm_num
  rw [gibbs_ratio_second_moment_eq positiveVolume id 2 3 ha hb, half_line_partition, half_line_partition,
    half_line_partition] <;> norm_num

example :
    (∫ x, gibbsDensity positiveVolume id (2 * (1 - 1 / Real.sqrt 16)) x ^ 2 /
      gibbsDensity positiveVolume id 2 x ∂positiveVolume) ≤ Real.exp 3 := by
  apply cooling_ratio_second_moment_le positiveVolume id 1 16 (by decide) (by decide)
  · intro a ha
    rw [half_line_partition a ha]
    positivity
  · refine (concaveOn_const (c := (0 : ℝ)) (convex_Ioi (0 : ℝ))).congr ?_
    intro a ha
    change 0 = Real.log (a ^ 1 * partition positiveVolume id a)
    rw [pow_one, half_line_partition a ha, mul_one_div_cancel (ne_of_gt ha), Real.log_one]
  · norm_num

/-- The phases of the Pauli Z eigenvectors indexed by the computational basis. -/
private def pauliPhase (j : Bool) : ℝ := if j then 1 / 2 else 0

/-- A computational basis vector is a Pauli Z eigenvector with the specified phase. -/
private theorem pauli_phase_eigen (j : Bool) :
    ApplyGate PauliZ (Ket j) = Complex.exp (2 * Real.pi * Complex.I * pauliPhase j) • Ket j := by
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (2 : ℂ)⁻¹) = -1 := by
    rw [show (2 * Real.pi * Complex.I * (2 : ℂ)⁻¹) = Real.pi * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  funext i
  cases i <;> cases j <;>
    simp [PauliZ, applyGate_diagonal, Ket, pauliPhase, hexp]

/-- The nonzero Pauli Z phase has circular distance one half from zero. -/
private theorem pauli_phase_gap (j : Bool) (hj : j ≠ false) :
    (1 / 2 : ℝ) ≤ phaseDistance (pauliPhase j) 0 := by
  cases j
  · exact (hj rfl).elim
  · norm_num [phaseDistance, pauliPhase]

example :
    let detect := evaluate (parallelOracle (controlOracle PauliZ)) (phaseDetectionWord 2 2)
    adjointQueryCount (phaseDetectionWord (I := Bool) 2 2) = 2 ∧
      ‖ApplyGate detect (phaseReflectionEmbed 2 2 (Ket true))
        (phaseZeroIndex 2 2 (by decide), false, true)‖ ≤ 1 / 4 := by
  have h := counted_detection_accuracy 1 2 (1 / 2) (by norm_num) (by norm_num) PauliZ
  refine ⟨h.1, ?_⟩
  have hsound := h.2.2 (pauliPhase true) (Ket true) (pauli_phase_eigen true)
    (pauli_phase_gap true (by decide)) true
  norm_num [Ket] at hsound
  exact hsound

example :
    let ψ : QState Bool := Ket false + Ket true
    ‖toEuclidean_fromVec (phaseReflectionState PauliZ 2 2 ψ -
      phaseReflectionEmbed 2 2 (ApplyGate (ReflectionAbout (outerProduct (Ket false))) ψ))‖ ≤
      1 / 2 * ‖toEuclidean_fromVec ψ‖ := by
  have h := (counted_reflection_accuracy false Ket pauliPhase PauliZ 1 2 (by decide)
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) pauliZ_unitary
    inner_ket_ket pauli_phase_eigen (by simp [pauliPhase]) pauli_phase_gap).2 (fun _ => 1)
  simpa [Fintype.sum_bool, add_comm] using h

#print axioms gibbs_overlap_eq
#print axioms gibbs_ratio_second_moment_eq
#print axioms cooling_ratio_second_moment_le
#print axioms counted_detection_accuracy
#print axioms counted_reflection_accuracy

end

end QatlibTests.ConvexVolumeCoolingRegression
