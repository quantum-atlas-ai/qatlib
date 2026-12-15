/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WalkSearch06.ReverseWalk.TimeReversal
public import Qatlib.Concepts.Search.Walks.WalkSearch.MnrsAmplify.Proposition3

@[expose] public section

/-!
# Quantitative gap for a minorized nonreversible walk

The discriminant of [MagniezNayakRolandSantha2011] uses the time-reversed
transition matrix. If every transition dominates `alpha` times the stationary
law, the actual discriminant contracts its nonstationary sector by `1 - alpha`.
This gives a positive singular-mode angle for the walk construction without a
detailed-balance assumption.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

noncomputable section

namespace Qatlib.Papers.WalkSearch06.ReverseWalk

open Matrix
open scoped BigOperators
open Qatlib.Papers.WalkSearch06.ReverseWalk.TimeReversal
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.WalkSearch.MnrsAmplify.search_via_quantum_walk_proposition3

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The complex embedding of the walk's actual time-reversed discriminant. -/
def sourceDiscriminant (P : Matrix X X ℝ) (π : X → ℝ) : Matrix X X ℂ :=
  (discriminant P π).map Complex.ofReal

omit [Fintype X] [DecidableEq X] in
/-- The time-reversed discriminant is the stationary similarity of the original
transition, including for nonsymmetric matrices. -/
theorem sourceDiscriminant_eq (P : Matrix X X ℝ) (π : X → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 < π x) :
    sourceDiscriminant P π = mnrsDiscriminant P π := by
  ext i j
  simp [sourceDiscriminant, mnrsDiscriminant, discriminant_eq_similarity P π hP hπ]

/-- The source's two probability lifts give contraction for every stochastic
transition with a positive stationary law. -/
private theorem discriminant_contraction (P : Matrix X X ℝ) (π : X → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 < π x)
    (hrow : ∀ x, ∑ y, P x y = 1)
    (hstat : ∀ y, ∑ x, π x * P x y = π y) (w : EuclideanSpace ℂ X) :
    ‖Matrix.toEuclideanLin (mnrsDiscriminant P π) w‖ ≤ ‖w‖ := by
  let v := Matrix.toEuclideanLin (mnrsDiscriminant P π) w
  change ‖v‖ ≤ ‖w‖
  have h := norm_inner_le_norm (𝕜 := ℂ) (leftLift P v) (rightLift P π w)
  rw [lift_inner hP, leftLift_norm hP hrow, rightLift_norm hP hπ hstat] at h
  change ‖inner ℂ v v‖ ≤ ‖v‖ * ‖w‖ at h
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg v)] at h
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    exact norm_nonneg _
  have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  by_contra! hlt
  nlinarith [mul_pos hpos (sub_pos.mpr hlt)]

/-- Removing the stationary refresh part of a minorized transition leaves a
stochastic residual transition with the same stationary law. -/
def residualTransition (P : Matrix X X ℝ) (π : X → ℝ) (alpha : ℝ) : Matrix X X ℝ :=
  fun x y => (P x y - alpha * π y) / (1 - alpha)

omit [DecidableEq X] in
/-- The residual has nonnegative entries, row sum one, and stationary weights
`π`. -/
theorem residual_transition_laws (P : Matrix X X ℝ) (π : X → ℝ) (alpha : ℝ)
    (ha : alpha < 1) (hnorm : ∑ x, π x = 1)
    (hrow : ∀ x, ∑ y, P x y = 1)
    (hstat : ∀ y, ∑ x, π x * P x y = π y)
    (hminor : ∀ x y, alpha * π y ≤ P x y) :
    (∀ x y, 0 ≤ residualTransition P π alpha x y) ∧
      (∀ x, ∑ y, residualTransition P π alpha x y = 1) ∧
      (∀ y, ∑ x, π x * residualTransition P π alpha x y = π y) := by
  have hden : 0 < 1 - alpha := sub_pos.mpr ha
  refine ⟨fun x y => div_nonneg (sub_nonneg.mpr (hminor x y)) hden.le, ?_, ?_⟩
  · intro x
    unfold residualTransition
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, hnorm, mul_one]
    exact div_self hden.ne'
  · intro y
    change (∑ x, π x * ((P x y - alpha * π y) / (1 - alpha))) = π y
    have hmul : (∑ x, π x * (alpha * π y)) = alpha * π y := by
      rw [← Finset.sum_mul, hnorm, one_mul]
    simp_rw [← mul_div_assoc, mul_sub]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hstat, hmul]
    apply (div_eq_iff hden.ne').mpr
    ring

/-- Minorization bounds the source discriminant on the orthogonal complement
of the stationary square-root vector. It applies to nonreversible chains. -/
theorem discriminant_minorization (P : Matrix X X ℝ) (π : X → ℝ) (alpha : ℝ)
    (ha : 0 ≤ alpha) (ha1 : alpha < 1) (hπ : ∀ x, 0 < π x)
    (hnorm : ∑ x, π x = 1) (hrow : ∀ x, ∑ y, P x y = 1)
    (hstat : ∀ y, ∑ x, π x * P x y = π y)
    (hminor : ∀ x y, alpha * π y ≤ P x y)
    (w : EuclideanSpace ℂ X) (horth : inner ℂ (stationaryVector π) w = 0) :
    ‖Matrix.toEuclideanLin (sourceDiscriminant P π) w‖ ≤ (1 - alpha) * ‖w‖ := by
  have hP : ∀ x y, 0 ≤ P x y := fun x y => (mul_nonneg ha (hπ y).le).trans (hminor x y)
  let R := residualTransition P π alpha
  obtain ⟨hR, hRrow, hRstat⟩ := residual_transition_laws P π alpha ha1 hnorm hrow hstat hminor
  have hden := (sub_pos.mpr ha1).ne'
  have hentry (x y : X) : mnrsDiscriminant P π x y =
      (alpha : ℂ) * (Real.sqrt (π x) : ℂ) * (Real.sqrt (π y) : ℂ) +
        ((1 - alpha : ℝ) : ℂ) * mnrsDiscriminant R π x y := by
    simp only [mnrsDiscriminant, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    have hsqrt : Real.sqrt (π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
    have hs : Real.sqrt (π y) * Real.sqrt (π y) = π y := Real.mul_self_sqrt (hπ y).le
    unfold R residualTransition
    field_simp [hsqrt, hden]
    linear_combination -(alpha * Real.sqrt (π x)) * hs
  have hsum : (∑ y, (Real.sqrt (π y) : ℂ) * w y) = 0 := by
    simpa [stationaryVector, PiLp.inner_apply, RCLike.inner_apply', Complex.conj_ofReal,
      mul_comm] using horth
  have heq : Matrix.toEuclideanLin (mnrsDiscriminant P π) w =
      (1 - alpha : ℝ) • Matrix.toEuclideanLin (mnrsDiscriminant R π) w := by
    ext x
    change (∑ y, mnrsDiscriminant P π x y * w y) =
      ((1 - alpha : ℝ) : ℂ) * ∑ y, mnrsDiscriminant R π x y * w y
    simp_rw [hentry, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    simp
  rw [sourceDiscriminant_eq P π hP hπ, heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha1.le)]
  exact mul_le_mul_of_nonneg_left (discriminant_contraction R π hR hπ hRrow hRstat w)
    (sub_nonneg.mpr ha1.le)

/-- A normalized nonstationary singular mode satisfies the corresponding
quantitative phase inequality for the source angle `2 arccos sigma`. -/
theorem minorized_walk_mode_phase (P : Matrix X X ℝ) (π : X → ℝ) (alpha : ℝ)
    (ha : 0 ≤ alpha) (ha1 : alpha < 1) (hπ : ∀ x, 0 < π x)
    (hnorm : ∑ x, π x = 1) (hrow : ∀ x, ∑ y, P x y = 1)
    (hstat : ∀ y, ∑ x, π x * P x y = π y)
    (hminor : ∀ x y, alpha * π y ≤ P x y)
    (w : EuclideanSpace ℂ X) (horth : inner ℂ (stationaryVector π) w = 0)
    (hw : ‖w‖ = 1) (sigma : ℝ)
    (hσ : ‖Matrix.toEuclideanLin (sourceDiscriminant P π) w‖ = sigma) :
    sigma ≤ 1 - alpha ∧ 2 * Real.arccos (1 - alpha) ≤ 2 * Real.arccos sigma := by
  have h := discriminant_minorization P π alpha ha ha1 hπ hnorm hrow hstat hminor w horth
  rw [hσ, hw, mul_one] at h
  exact ⟨h, mul_le_mul_of_nonneg_left (Real.arccos_le_arccos h) (by norm_num)⟩

/-- Every non-unit singular mode of the source discriminant has the stated
phase bound. Orthogonality to the stationary vector follows from the actual
adjoint-discriminant eigenvalue equation. -/
theorem minorized_singular_mode_phase (P : Matrix X X ℝ) (π : X → ℝ) (alpha : ℝ)
    (ha : 0 ≤ alpha) (ha1 : alpha < 1) (hπ : ∀ x, 0 < π x)
    (hnorm : ∑ x, π x = 1) (hrow : ∀ x, ∑ y, P x y = 1)
    (hstat : ∀ y, ∑ x, π x * P x y = π y)
    (hminor : ∀ x y, alpha * π y ≤ P x y)
    (w : EuclideanSpace ℂ X) (hw : ‖w‖ = 1)
    (sigma : ℝ) (hσ0 : 0 ≤ sigma) (hσ1 : sigma ≠ 1)
    (hσ : let T := Matrix.toEuclideanLin (sourceDiscriminant P π)
      T.adjoint (T w) = (sigma : ℂ) ^ 2 • w) :
    sigma ≤ 1 - alpha ∧ 2 * Real.arccos (1 - alpha) ≤ 2 * Real.arccos sigma := by
  have hP : ∀ x y, 0 ≤ P x y := fun x y => (mul_nonneg ha (hπ y).le).trans (hminor x y)
  let T := Matrix.toEuclideanLin (sourceDiscriminant P π)
  let p := stationaryVector π
  have hTp : T p = p := by
    dsimp only [T, p]
    rw [sourceDiscriminant_eq P π hP hπ]
    exact discriminant_stationaryVector hrow hπ
  have hTap : T.adjoint p = p := by
    dsimp only [T, p]
    rw [sourceDiscriminant_eq P π hP hπ]
    exact adjoint_stationaryVector hπ hstat
  have hσc : (sigma : ℂ) ^ 2 ≠ 1 := by
    intro he
    have hr : sigma ^ 2 = 1 := by exact_mod_cast he
    rcases sq_eq_one_iff.mp hr with h | h
    · exact hσ1 h
    · linarith
  have hleft := T.adjoint_inner_left w p
  rw [hTap] at hleft
  have hright := T.adjoint_inner_right p (T w)
  change T.adjoint (T w) = (sigma : ℂ) ^ 2 • w at hσ
  rw [hσ, hTp, ← hleft, inner_smul_right] at hright
  have horth : inner ℂ p w = 0 := by
    have he : ((sigma : ℂ) ^ 2 - 1) * inner ℂ p w = 0 := by
      rw [sub_mul, hright, one_mul, sub_self]
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hσc)
  have hnormeq : ‖T w‖ = sigma := by
    have hh := T.adjoint_inner_right w (T w)
    rw [hσ, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      hw] at hh
    have hr : sigma ^ 2 = ‖T w‖ ^ 2 := by exact_mod_cast (show (sigma : ℂ) ^ 2 =
      (‖T w‖ : ℂ) ^ 2 by simpa using hh)
    nlinarith [norm_nonneg (T w)]
  exact minorized_walk_mode_phase P π alpha ha ha1 hπ hnorm hrow hstat hminor w horth hw
    sigma hnormeq

end Qatlib.Papers.WalkSearch06.ReverseWalk
