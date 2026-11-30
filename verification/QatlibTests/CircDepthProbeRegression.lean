/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CircDepthShen26.DepthLowerBound.ProbeEstimates
import Qatlib.Papers.CircDepthShen26.DepthLowerBound.PropagationTails
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Euclidean consumer examples for the geometric depth lower bound

The vacuum, sender, and receiver are distinct basis states. An ideal
permutation transports the sender while the identity simulator leaves it
in place. Two normalized probe states give different receiver probabilities.
The hopping Hamiltonians move the sender towards the receiver with opposite signs.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open InnerProductSpace
open Qatlib.Papers.CircDepthShen26.DepthLowerBound
open Qatlib.Papers.CircDepthShen26.DepthLowerBound (expTail)

namespace QatlibTests.CircDepthProbeRegression

private abbrev State := EuclideanSpace ℂ (Fin 3)
private abbrev basis := EuclideanSpace.basisFun (Fin 3) ℂ
private def e (i : Fin 3) : State := basis i

private def receiver : State →L[ℂ] State := rankOne ℂ (e 2) (e 2)

private def permutation : State →L[ℂ] State :=
  rankOne ℂ (e 0) (e 0) + rankOne ℂ (e 1) (e 2) + rankOne ℂ (e 2) (e 1)

private def hopping : State →L[ℂ] State :=
  rankOne ℂ (e 2) (e 1) + rankOne ℂ (e 1) (e 2)

/-- Every basis vector has unit Euclidean norm. -/
private theorem norm_e (i : Fin 3) : ‖e i‖ = 1 := basis.orthonormal.norm_eq_one i

/-- The basis Gram matrix is the identity. -/
private theorem inner_e (i j : Fin 3) :
    inner ℂ (e i) (e j) = if i = j then 1 else 0 :=
  (orthonormal_iff_ite.mp basis.orthonormal) i j

/-- The receiver is the unit-norm projection onto the third basis state. -/
private theorem norm_receiver : ‖receiver‖ = 1 := by
  rw [receiver, norm_rankOne, norm_e, mul_one]

/-- The opposite-direction hopping terms each have unit operator norm. -/
private theorem norm_hopping_le : ‖hopping‖ ≤ 2 := by
  unfold hopping
  refine (norm_add_le _ _).trans ?_
  rw [norm_rankOne, norm_rankOne, norm_e (1 : Fin 3), norm_e (2 : Fin 3)]
  norm_num

example : ‖receiver (hopping (e 1))‖ = 1 := by
  simp [hopping, receiver, inner_e, norm_e]

example : 1 ≤ 2 * ‖ContinuousLinearMap.id ℂ State - permutation‖ := by
  have h := receiver_probability_le_of_causal_agreement permutation
    (ContinuousLinearMap.id ℂ State) receiver (e 0) (e 1) (norm_e _) (norm_e _)
    (by simp [permutation, inner_e, norm_e]) norm_receiver.le
    (by simp [permutation, receiver, inner_e]) (by simp [receiver, inner_e]) le_rfl
  simpa [permutation, receiver, inner_e, norm_e] using h

example : ‖receiver (e 2)‖ ^ 2 - ‖receiver (e 0)‖ ^ 2 ≤ 2 * ‖e 2 - e 0‖ :=
  receiver_probability_sub_le receiver norm_receiver.le _ _ (norm_e _).le (norm_e _).le

private def probeState (a b : ℝ) : State := (a : ℂ) • e 0 + (b : ℂ) • e 2

/-- The two coordinates lie on orthogonal basis vectors. -/
private theorem probeState_norm_sq (a b : ℝ) : ‖probeState a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hz : inner ℂ ((a : ℂ) • e 0) ((b : ℂ) • e 2) = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_e]
    norm_num
  rw [probeState, norm_add_sq (𝕜 := ℂ), hz]
  simp only [norm_smul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    RCLike.zero_re, mul_zero, add_zero]

/-- Receiver probability is the square of the second amplitude. -/
private theorem probeState_probability (a b : ℝ) :
    ‖receiver (probeState a b)‖ ^ 2 = b ^ 2 := by
  have hproj : receiver (probeState a b) = (b : ℂ) • e 2 := by
    unfold receiver probeState
    simp only [rankOne_apply, inner_add_right, inner_smul_right, inner_e]
    norm_num
  rw [hproj, norm_smul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

example : (1 / 8 : ℝ) * min 1 ((2 : ℝ) * (1 / 4)) ≤ 1 / 3 := by
  let ψ (k : ℕ) := if k = 1 then probeState (4 / 5) (3 / 5)
    else probeState (3 / 5) (4 / 5)
  have h := separated_probe_error_lower_bound 2 (by norm_num) (p := 1 / 4) (η := 0) (ε := 1 / 3)
    (by norm_num) le_rfl (by norm_num) (fun _ => receiver) ψ ψ
  exact h (by
    intro k hk hk₂
    have hk' : k = 1 ∨ k = 2 := by omega
    have hfirst : ‖ψ 1‖ ≤ 1 := by
      dsimp [ψ]
      nlinarith [probeState_norm_sq (4 / 5) (3 / 5)]
    have hsecond : ‖ψ 2‖ ≤ 1 := by
      dsimp [ψ]
      nlinarith [probeState_norm_sq (3 / 5) (4 / 5)]
    rcases hk' with rfl | rfl
    · exact ⟨norm_receiver.le, hfirst, hfirst, by simp,
        by norm_num [ψ, probeState_probability], by norm_num [ψ, probeState_probability]⟩
    · exact ⟨norm_receiver.le, hsecond, hsecond, by simp,
        by norm_num [ψ, probeState_probability], by norm_num [ψ, probeState_probability]⟩)

example :
    ‖receiver (NormedSpace.exp ((-(↑(1 : ℝ) : ℂ) * Complex.I) • hopping) (e 1))‖
      ≤ expTail 1 (2 * |(1 : ℝ)|) := by
  exact projected_evolution_norm_le_exp_tail hopping receiver (e 1) (norm_e _) 1
    norm_hopping_le norm_receiver.le 1 (by
      intro j hj
      obtain rfl : j = 0 := by omega
      simp [receiver, inner_e])

example :
    ‖NormedSpace.exp ((-(↑(1 : ℝ) : ℂ) * Complex.I) • hopping) (e 1) -
      NormedSpace.exp ((-(↑(1 : ℝ) : ℂ) * Complex.I) • (-hopping)) (e 1)‖
      ≤ 2 * expTail 1 (2 * |(1 : ℝ)|) := by
  exact evolution_sub_norm_le_exp_tail_of_pow_agreement hopping (-hopping) (e 1)
    (norm_e _) 1 norm_hopping_le (by simpa using norm_hopping_le) 1 (by
      intro j hj
      obtain rfl : j = 0 := by omega
      simp)

#print axioms receiver_probability_le_of_causal_agreement
#print axioms receiver_probability_sub_le
#print axioms separated_probe_error_lower_bound
#print axioms projected_evolution_norm_le_exp_tail
#print axioms evolution_sub_norm_le_exp_tail_of_pow_agreement

end QatlibTests.CircDepthProbeRegression
