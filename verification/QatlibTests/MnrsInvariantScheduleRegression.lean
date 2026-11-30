/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.WalkSearch.MnrsAmplify.TolerantReadout

/-!
# Consumer of invariant-workspace MNRS amplification

The marked and unmarked basis vectors span a complex Euclidean plane. From initial
marked mass one quarter, the first ideal reflection step reaches the marked basis
vector. A second initial state lies entirely in the unmarked space of the same plane.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.WalkSearch.MnrsAmplify
open Qatlib.Concepts.WalkSearch.MnrsAmplify
open scoped Real BigOperators

namespace QatlibTests.MnrsInvariantScheduleRegression

noncomputable section

abbrev Plane := EuclideanSpace ℂ (Fin 2)

def good : Plane := EuclideanSpace.single 0 1
def bad : Plane := EuclideanSpace.single 1 1
def marked : Submodule ℂ Plane := Submodule.span ℂ {good}
def initial : Plane := (Real.sin (π / 6) : ℂ) • good + (Real.cos (π / 6) : ℂ) • bad
def exactLayer (x : Plane) (_ : ℕ) : Plane ≃ₗᵢ[ℂ] Plane :=
  (Submodule.span ℂ {x}).reflection

/-- The marked basis vector is normalized in the Euclidean norm. -/
theorem good_norm : ‖good‖ = 1 := by simp [good]

/-- The unmarked basis vector is normalized in the Euclidean norm. -/
theorem bad_norm : ‖bad‖ = 1 := by simp [bad]

/-- The two basis vectors are orthogonal. -/
theorem good_inner_bad : inner ℂ good bad = 0 := by
  rw [good, EuclideanSpace.inner_single_left]
  simp [bad]

/-- The first coordinate vector lies in the marked space. -/
theorem good_mem : good ∈ marked := Submodule.subset_span rfl

/-- The second coordinate vector is orthogonal to the marked space. -/
theorem bad_mem_orthogonal : bad ∈ markedᗮ := by
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr good_inner_bad

/-- The initial superposition has unit norm. -/
theorem initial_norm : ‖initial‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have ho : inner ℂ ((Real.sin (π / 6) : ℂ) • good) ((Real.cos (π / 6) : ℂ) • bad) = 0 := by
    simp [good_inner_bad]
  unfold initial
  rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, ← pow_two, ← pow_two]
  simpa only [norm_smul, good_norm, bad_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, one_pow] using Real.sin_sq_add_cos_sq (π / 6)

/-- The marked projection of the initial superposition has squared norm one quarter. -/
theorem initial_mass : markedMass marked initial = 1 / 4 := by
  unfold markedMass initial
  rw [mnrs_mark_projection_eq, map_add, map_smul, map_smul,
    Submodule.starProjection_eq_self_iff.mpr good_mem,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr bad_mem_orthogonal,
    smul_zero, add_zero, norm_smul, good_norm, mul_one, Real.sin_pi_div_six,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- A nonzero marked subspace can have zero initial marked mass. -/
theorem bad_mass : markedMass marked bad = 0 := by
  simp [markedMass, mnrs_mark_projection_eq,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr bad_mem_orthogonal]

/-- One angle-tripling step reaches the first window for marked mass one quarter. -/
theorem quarter_window : FirstWindow (1 / 4) 1 := by
  have hroot : Real.sqrt (1 / 4) = (1 : ℝ) / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hangle : Real.arcsin (1 / 2) = π / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  unfold FirstWindow
  rw [hroot, hangle]
  constructor
  · constructor <;> norm_num <;> linarith [Real.pi_pos]
  · intro j hj hmem
    have hj₀ : j = 0 := by omega
    subst j
    have hl := hmem.1
    norm_num at hl
    linarith [Real.pi_pos]

/-- On the full plane, the exact first line reflection meets the operator-norm schedule. -/
theorem exact_schedule (x : Plane) :
    InvariantSchedule marked ⊤ x (exactLayer x) (1 / 72) 1 := by
  refine ⟨by simp, by simp, by simp, ?_, ?_⟩
  · intro i hi hn
    have : i = 1 := by omega
    subst i
    change (Submodule.span ℂ {x}).reflection x = x
    exact Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span rfl)
  · intro i hi hn
    have : i = 1 := by omega
    subst i
    change ‖reflectionResidual (⊤ : Submodule ℂ Plane) x
      ((Submodule.span ℂ {x}).reflection)‖ ≤ betaAt (1 / 72) 1
    have hβ : 0 ≤ betaAt (1 / 72) 1 := by unfold betaAt; positivity
    refine reflection_residual_le_of_orthogonal _ _ _ (by simp) ?_ hβ ?_
    · exact Submodule.reflection_mem_subspace_eq_self (Submodule.subset_span rfl)
    · intro z _ hz
      rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hz,
        neg_add_cancel, norm_zero]
      exact mul_nonneg hβ (norm_nonneg z)

def reflectedCost (i : ℕ) : ℝ := Real.log (1 / betaAt (1 / 72) i)

/-- The ordinary-module consumer obtains the approximate amplitude and recursive cost bounds
for the first step from marked mass one quarter. -/
theorem approximate_quarter :
    1 / Real.sqrt 2 - 1 / 72 ≤
      ‖markProj marked (raaState (markedFlip marked) (exactLayer initial) initial 1)‖ ∧
    raaCost reflectedCost 1 1 ≤ 3 ^ (1 : ℕ) * (1 * (Real.log (1 / (1 / 72)) + 3) + 1) := by
  have hwin : FirstWindow (markedMass marked initial) 1 := by
    rw [initial_mass]
    exact quarter_window
  exact approximate_raa marked ⊤ initial initial_norm (exactLayer initial)
    (by norm_num) (by norm_num) 1 (exact_schedule initial) reflectedCost 1 1 1
    (by norm_num) (by norm_num) (fun _ _ _ => by simp [reflectedCost]) le_rfl
    hwin.1 hwin.2

/-- The concrete iterate reaches the marked basis vector, so its failure branch vanishes. -/
theorem quarter_failure_zero :
    failureBranch marked (raaUnitary (markedFlip marked) (exactLayer initial)) initial 1 = 0 := by
  have h := mnrs_triple_angle_step good bad good_norm bad_norm good_inner_bad (markedFlip marked)
    (marked_flip_apply_of_mem marked good_mem)
    (marked_flip_apply_of_mem_orthogonal marked bad_mem_orthogonal) (π / 6) initial_norm
  change (2 : ℂ) • lineProj initial (markedFlip marked initial) - markedFlip marked initial = _ at h
  have hrun : raaUnitary (markedFlip marked) (exactLayer initial) 1 initial = good := by
    change (Submodule.span ℂ {initial}).reflection (markedFlip marked initial) = good
    rw [Submodule.reflection_apply, ← mnrs_line_projection_eq]
    simp only [two_smul] at h ⊢
    rw [h, show 3 * (π / 6) = π / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  change unmarkedPart marked
    (raaUnitary (markedFlip marked) (exactLayer initial) 1 initial) = 0
  rw [hrun]
  change good - markProj marked good = 0
  rw [mnrs_mark_projection_eq, Submodule.starProjection_eq_self_iff.mpr good_mem, sub_self]

/-- The fresh quantum attempt succeeds with certainty after the initial draw fails. -/
theorem quarter_born_success :
    bornSuccess marked (raaUnitary (markedFlip marked) (exactLayer initial)) initial 1 = 1 := by
  simp [bornSuccess, quarter_failure_zero]

/-- Tolerant amplification yields its Born probability bound given a certified lower bound
on the mass and the corresponding cutoff. -/
theorem tolerant_quarter :
    1 / 12 - 3 * (1 / 72) ≤
      bornSuccess marked (raaUnitary (markedFlip marked) (exactLayer initial)) initial 1 := by
  have h := tolerant_raa marked ⊤ initial initial_norm (exactLayer initial)
    (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    (fun _ => initial_mass.symm.le) 1 quarter_window (exact_schedule initial)
    reflectedCost 1 1 1 (by norm_num) (by norm_num)
    (fun _ _ _ => by simp [reflectedCost]) le_rfl
  exact h.1 (by rw [initial_mass]; norm_num)

/-- The search interface certifies the nonzero-mass and zero-mass branches for the same
two-dimensional marked subspace, with one attempted amplification level. -/
theorem search_quarter_and_zero :
    1 / 24 ≤ bornSuccess marked (raaUnitary (markedFlip marked) (exactLayer initial)) initial 1 ∧
      bornSuccess marked (raaUnitary (markedFlip marked) (exactLayer bad)) bad 1 = 0 := by
  have hSearch (x : Plane) (hx : ‖x‖ = 1) (hMass : markedMass marked x ≠ 0 →
      (1 : ℝ) / 4 ≤ markedMass marked x) :=
    abstract_search marked ⊤ x hx (exactLayer x) (by norm_num) (by norm_num)
      hMass 1 quarter_window (exact_schedule x) reflectedCost 1 1 1
      (by norm_num) (by norm_num) (fun _ _ _ => by simp [reflectedCost]) le_rfl
  exact And.intro
    ((hSearch initial initial_norm (fun _ => initial_mass.symm.le)).2.1
      (by rw [initial_mass]; norm_num))
    ((hSearch bad bad_norm (fun h => (h bad_mass).elim)).1 bad_mass)

#print axioms reflection_error_le
#print axioms reflection_residual_le_of_orthogonal
#print axioms raa_succ_conjugated
#print axioms approximate_raa
#print axioms failure_branch_norm_sq
#print axioms exists_first_window
#print axioms tolerant_raa
#print axioms abstract_search
#print axioms quarter_failure_zero
#print axioms search_quarter_and_zero

end
end QatlibTests.MnrsInvariantScheduleRegression
