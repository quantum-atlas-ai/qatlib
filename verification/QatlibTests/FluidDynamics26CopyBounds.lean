/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.FluidDynamics26.MainResults.PureStateCopyBounds

/-!
# Pure-state copy bounds consumer

A computational basis state and a distinct, nonorthogonal qubit state with amplitudes
`3/5` and `4/5` exercise the overlap and trace-distance formulas, the two-copy estimate,
and the lower bounds for an identity channel with exact target outputs.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.FluidDynamics26CopyBounds

open Qatlib.Papers.FluidDynamics26.MainResults
open Qatlib.Papers.FluidDynamics26.MainResults
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.AdaptiveCP.BranchTrace (QuantumChannel)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

/-- The first computational basis state of a qubit. -/
private noncomputable def u : QState (Fin 2) := Ket 0

/-- A normalized qubit with nonzero components along both basis vectors. -/
private noncomputable def v : QState (Fin 2) :=
  fun i => if i = 0 then ((3 / 5 : ℝ) : ℂ) else ((4 / 5 : ℝ) : ℂ)

/-- The computational basis state is normalized. -/
private theorem hu : Normalized u := normalized_ket 0

/-- The squares of the two real amplitudes sum to one. -/
private theorem hv : Normalized v := by
  norm_num [Normalized, Fin.sum_univ_two, v]

/-- The single-copy overlap is strictly between zero and one. -/
private theorem huv : Inner u v = ((3 / 5 : ℝ) : ℂ) := by
  norm_num [inner_apply, Fin.sum_univ_two, u, v, Qatlib.Foundations.PureStateMath.Ket]

/-- The true single-copy trace distance is four fifths. -/
private theorem trace_distance_uv : traceDistance (outerProduct u) (outerProduct v) = 4 / 5 := by
  change traceDistanceG _ _ = _
  rw [pure_trace_distance_eq u v hu hv, huv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5), Real.sqrt_eq_iff_eq_sq] <;> norm_num

example : pureDistance u v / Real.sqrt 2 ≤ 4 / 5 ∧ 4 / 5 ≤ pureDistance u v := by
  simpa only [show traceDistanceG (outerProduct u) (outerProduct v) = 4 / 5
    from trace_distance_uv] using pure_distance_comparison u v hu hv

example : Inner (tensorCopies 2 u) (tensorCopies 2 v) = (((3 / 5 : ℝ) : ℂ)) ^ 2 := by
  rw [inner_tensor_copies, huv]

example : traceDistance (outerProduct (tensorCopies 2 u)) (outerProduct (tensorCopies 2 v)) ≤
    Real.sqrt 2 * (4 / 5) := by
  simpa only [trace_distance_uv, Nat.cast_ofNat] using tensor_copies_trace_distance_le 2 u v hu hv

/-- The first exact channel output in the one-copy basis. -/
private noncomputable def ρ := outerProduct (tensorCopies 1 u)

/-- The second exact channel output in the one-copy basis. -/
private noncomputable def σ := outerProduct (tensorCopies 1 v)

/-- Reindexing a single copy preserves the trace distance of the two targets. -/
private theorem target_distance : traceDistance ρ σ = 4 / 5 := by
  have hu' : Normalized (tensorCopies 1 u) := by
    rw [normalized_iff_inner_self, inner_tensor_copies, pow_one, (normalized_iff_inner_self u).mp hu]
  have hv' : Normalized (tensorCopies 1 v) := by
    rw [normalized_iff_inner_self, inner_tensor_copies, pow_one, (normalized_iff_inner_self v).mp hv]
  change traceDistanceG (outerProduct (tensorCopies 1 u)) (outerProduct (tensorCopies 1 v)) = _
  rw [pure_trace_distance_eq _ _ hu' hv', inner_tensor_copies, pow_one,
    ← pure_trace_distance_eq u v hu hv]
  exact trace_distance_uv

/-- The identity channel has zero error on each exact target. -/
private theorem identity_error (R : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) :
    traceDistance ((QuantumChannel.id (2 ^ 1)).map R) R = 0 := by
  change traceDistance R R = 0
  simp [traceDistance]

example : ((traceDistance ρ σ - 2 * 0) / traceDistance (outerProduct u) (outerProduct v)) ^ 2 ≤
    ((1 : ℕ) : ℝ) := by
  exact channel_copy_lower_bound 1 (QuantumChannel.id (2 ^ 1)) hu hv ρ σ
    (by rw [trace_distance_uv]; norm_num) (by rw [target_distance]; norm_num)
    (identity_error ρ).le (identity_error σ).le

example : ∃ c : ℝ, 0 < c ∧ c * ((1 : ℝ) / (1 / 2)) ^ 2 ≤ ((1 : ℕ) : ℝ) := by
  obtain ⟨c, ε, hc, hε, h⟩ := uniform_copy_lower_bound_of_separation
    (a := 2) (b := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨c, hc, ?_⟩
  exact h 1 (QuantumChannel.id (2 ^ 1)) hu hv ρ σ (inputScale := 1 / 2) (targetScale := 1) (δ := 0)
    (by norm_num) (by norm_num) (by rw [trace_distance_uv]; norm_num)
    (by rw [trace_distance_uv]; norm_num) (by rw [target_distance]; norm_num)
    (by simpa using hε.le) (identity_error ρ).le (identity_error σ).le

#print axioms pure_trace_distance_eq
#print axioms pure_distance_comparison
#print axioms inner_tensor_copies
#print axioms tensor_copies_trace_distance_le
#print axioms channel_copy_lower_bound
#print axioms uniform_copy_lower_bound_of_separation

end QatlibTests.FluidDynamics26CopyBounds
