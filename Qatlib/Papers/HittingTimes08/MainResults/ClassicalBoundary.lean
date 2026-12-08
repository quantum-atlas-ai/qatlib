/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HittingTimes08.MainResults.HittingInteger
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FinCases

/-! # A two-state counterexample to the classical hitting-time comparison

The second inequality in [Magniez et al., Theorem 2.2][MagniezEtAl2008]
compares the spectral quantile to half the integer hitting time. With a positive
symmetric two-state transition matrix and uniform stationary start, the
spectral quantile at tolerance `12/25` is greater than one, while the integer
hitting time at tolerance `4/25` is two. The absorbing complement is one state,
so its sole eigenvalue is the diagonal transition entry.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.HittingTimes08.MainResults

open Qatlib.Papers.HittingTimes08.MainResults

/-- The positive symmetric transition probabilities of the two-state chain. -/
def twoStateTransition (i j : Fin 2) : ℝ :=
  if i = j then 11 / 20 else 9 / 20

/-- The stationary start, assigning equal mass to the two states. -/
def twoStateStationary (_i : Fin 2) : ℝ := 1 / 2

/-- Every transition, including staying in either state, has positive probability. -/
theorem two_state_transition_pos (i j : Fin 2) : 0 < twoStateTransition i j := by
  by_cases h : i = j <;> norm_num [twoStateTransition, h]

/-- The chain is stochastic and in detailed balance with the uniform start. -/
theorem two_state_stochastic_reversible :
    (∀ i : Fin 2, ∑ j : Fin 2, twoStateTransition i j = 1) ∧
      (∑ i : Fin 2, twoStateStationary i) = 1 ∧
      ∀ i j : Fin 2,
        twoStateStationary i * twoStateTransition i j =
          twoStateStationary j * twoStateTransition j i := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two, twoStateTransition]
  · norm_num [Fin.sum_univ_two, twoStateStationary]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [twoStateStationary, twoStateTransition]

/-- The uniform start is stationary for the transition matrix. -/
theorem two_state_stationary (j : Fin 2) :
    ∑ i : Fin 2, twoStateStationary i * twoStateTransition i j = twoStateStationary j := by
  have ⟨hrows, _, hbalance⟩ := two_state_stochastic_reversible
  calc
    (∑ i : Fin 2, twoStateStationary i * twoStateTransition i j) =
        ∑ i : Fin 2, twoStateStationary j * twoStateTransition j i :=
      Finset.sum_congr rfl (fun i _ => hbalance i j)
    _ = twoStateStationary j := by rw [← Finset.mul_sum, hrows, mul_one]

/-- The symmetric transition matrix has a strictly positive quadratic form. -/
theorem two_state_transition_quadratic_pos (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    0 < ∑ i : Fin 2, v i * ∑ j : Fin 2, twoStateTransition i j * v j := by
  have hn : v 0 + v 1 ≠ 0 ∨ v 0 - v 1 ≠ 0 := by
    by_contra! h
    apply hv
    funext i
    fin_cases i
    · change v 0 = 0
      linarith [h.1, h.2]
    · change v 1 = 0
      linarith [h.1, h.2]
  have hform :
      (∑ i : Fin 2, v i * ∑ j : Fin 2, twoStateTransition i j * v j) =
        (v 0 + v 1) ^ 2 / 2 + (v 0 - v 1) ^ 2 / 20 := by
    norm_num [Fin.sum_univ_two, twoStateTransition]
    ring
  rw [hform]
  rcases hn with h | h
  · linarith [sq_pos_of_ne_zero h, sq_nonneg (v 0 - v 1)]
  · linarith [sq_nonneg (v 0 + v 1), sq_pos_of_ne_zero h]

/-- The phase of the complement after the first state is marked. -/
def twoStateAngle : ℝ :=
  Real.arccos (twoStateTransition 1 1)

/-- The complement has positive phase because its sole eigenvalue is less than one. -/
theorem two_state_angle_pos : 0 < twoStateAngle :=
  Real.arccos_pos.mpr (by norm_num [twoStateTransition])

/-- The single spectral atom of the marked chain comes from its one-state complement. -/
def twoStateHittingLaw : HittingLaw (Fin 1) where
  val := fun _ => (1 / twoStateAngle) ^ 2
  mass := fun _ => twoStateStationary 1
  val_pos := fun _ => sq_pos_of_pos (one_div_pos.mpr two_state_angle_pos)
  mass_nonneg := fun _ => by norm_num [twoStateStationary]

/-- The spectral phase in the hitting law agrees with the complement phase. -/
private theorem two_state_theta (j : Fin 1) : twoStateHittingLaw.theta j = twoStateAngle := by
  change 1 / Real.sqrt ((1 / twoStateAngle) ^ 2) = _
  rw [Real.sqrt_sq_eq_abs, abs_of_pos (one_div_pos.mpr two_state_angle_pos)]
  simp

/-- The spectral atom is in the phase range of the paper. -/
theorem two_state_theta_le (j : Fin 1) : twoStateHittingLaw.theta j ≤ Real.pi / 2 := by
  rw [two_state_theta]
  exact (Real.arccos_lt_pi_div_two.mpr (two_state_transition_pos 1 1)).le

/-- The complement survival is its stationary mass times its transition power. -/
theorem two_state_survival (k : ℕ) :
    twoStateHittingLaw.survival k =
      twoStateStationary 1 * twoStateTransition 1 1 ^ k := by
  have hcos : Real.cos twoStateAngle = twoStateTransition 1 1 :=
    Real.cos_arccos (by norm_num [twoStateTransition]) (by norm_num [twoStateTransition])
  rw [HittingLaw.survival, Fin.sum_univ_one, two_state_theta, hcos]
  rfl

/-- At tolerance `4/25` the least successful integer time is two. -/
theorem two_state_integer_hitting :
    twoStateHittingLaw.hittingInt two_state_theta_le (by norm_num : (0 : ℝ) < 4 / 25) = 2 := by
  have h2 : twoStateHittingLaw.survival 2 ≤ (4 : ℝ) / 25 := by
    norm_num [two_state_survival, twoStateStationary, twoStateTransition]
  refine le_antisymm (twoStateHittingLaw.hittingInt_min two_state_theta_le (by norm_num) h2) ?_
  by_contra! h
  have hm := twoStateHittingLaw.survival_antitone two_state_theta_le (k' := 1)
    (show twoStateHittingLaw.hittingInt two_state_theta_le
        (by norm_num : (0 : ℝ) < 4 / 25) ≤ 1 from by omega)
  have hs := twoStateHittingLaw.hittingInt_spec two_state_theta_le
    (by norm_num : (0 : ℝ) < 4 / 25)
  have h1 := hm.trans hs
  norm_num [two_state_survival, twoStateStationary, twoStateTransition] at h1

/-- The single spectral atom lies above one, since its phase is below one radian. -/
private theorem two_state_atom_gt_one (j : Fin 1) : 1 < twoStateHittingLaw.val j := by
  have hs : (23 : ℝ) / 48 < Real.sin (1 / 2) := by
    have h := Real.sin_gt_sub_cube (x := (1 : ℝ) / 2) (by norm_num)
    norm_num at h
    linarith
  have hsq : ((23 : ℝ) / 48) ^ 2 ≤ Real.sin (1 / 2) ^ 2 := by
    nlinarith [sq_nonneg (Real.sin (1 / 2) - (23 : ℝ) / 48)]
  have hc : Real.cos 1 < (11 : ℝ) / 20 := by
    nlinarith [HittingLaw.two_mul_sin_sq 1]
  have hangle : twoStateAngle < 1 := by
    change Real.arccos (twoStateTransition 1 1) < 1
    have hcosAngle : Real.arccos (Real.cos 1) = 1 :=
      Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])
    rw [← hcosAngle]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos 1) (by simpa [twoStateTransition] using hc)
      (by norm_num [twoStateTransition])
  have hi : (1 : ℝ) < 1 / twoStateAngle := by
    rwa [lt_div_iff₀ two_state_angle_pos, one_mul]
  change (1 : ℝ) < (1 / twoStateAngle) ^ 2
  nlinarith [sq_nonneg (1 / twoStateAngle - 1)]

/-- The spectral quantile at tolerance `12/25` is above one. -/
theorem two_state_spectral_quantile_gt_one :
    1 < twoStateHittingLaw.quantile (12 / 25) := by
  by_contra! h
  have htail := twoStateHittingLaw.tail_quantile_le (by norm_num : (0 : ℝ) ≤ 12 / 25)
  have hfilter : (Finset.univ.filter
      (fun j => twoStateHittingLaw.quantile (12 / 25) < twoStateHittingLaw.val j)) =
      (Finset.univ : Finset (Fin 1)) := by
    ext j
    simp [(h.trans_lt (two_state_atom_gt_one j))]
  rw [HittingLaw.tail, hfilter, Fin.sum_univ_one] at htail
  norm_num [twoStateHittingLaw, twoStateStationary] at htail

/-- The printed one-half bound of [Magniez et al., Theorem 2.2][MagniezEtAl2008] fails for
this positive, reversible two-state chain at tolerance `12/25`. -/
theorem classical_half_bound_counterexample :
    (1 / 2 : ℝ) *
        (twoStateHittingLaw.hittingInt two_state_theta_le
          (by norm_num : (0 : ℝ) < 4 / 25) : ℝ) <
      twoStateHittingLaw.quantile (12 / 25) := by
  rw [two_state_integer_hitting]
  norm_num
  exact two_state_spectral_quantile_gt_one

end Qatlib.Papers.HittingTimes08.MainResults
