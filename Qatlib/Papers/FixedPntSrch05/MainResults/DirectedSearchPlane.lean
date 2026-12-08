/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.DirectedSearchReflection
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real coordinates of the directed-search measurement plane

[Tulsi et al., Section 3](https://arxiv.org/pdf/quant-ph/0505007v1)
decompose the assembled register into the flagged target and the
orthogonal remainder of the normalized source state. The actual
outcome-zero projection followed by source reflection intertwines
with the two-coordinate continued operation.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.FixedPntSrch05.MainResults

/-- The real postmeasurement reflection in the assembled search register. -/
noncomputable def registerContinue {I : Type} [Fintype I] [DecidableEq I]
    (ψ : I → ℝ) (tag : I) (v : I → ℝ) : I → ℝ :=
  let reject (i : I) := if i = tag then 0 else v i
  fun i => 2 * ψ i * (∑ j, ψ j * reject j) - reject i

/-- Lift a flagged and unflagged amplitude to the physical source register. -/
noncomputable def searchPlaneLift {I : Type} [DecidableEq I]
    (ψ : I → ℝ) (tag : I) (b : ℝ) (x : Fin 2 → ℝ) : I → ℝ :=
  fun i => if i = tag then x 0 else x 1 * ψ i / b

/-- The normalized source register lies in the original continued plane. -/
theorem search_plane_initial {I : Type} [DecidableEq I]
    (ψ : I → ℝ) (tag : I) (b : ℝ) (hb : b ≠ 0) :
    searchPlaneLift ψ tag b ![ψ tag,b] = ψ := by
  funext i
  by_cases hi : i = tag
  · subst i
    simp [searchPlaneLift]
  · simp [searchPlaneLift, hi, mul_div_cancel_left₀, hb]

/-- The actual flagged-target projection and diffusion restrict to the
source two-amplitude map, using only normalization of the physical source. -/
theorem register_continue_plane {I : Type} [Fintype I] [DecidableEq I]
    (ψ : I → ℝ) (tag : I) (b : ℝ) (x : Fin 2 → ℝ) (hb : b ≠ 0)
    (hunit : ∑ i, ψ i ^ 2 = 1) (hrem : b^2 = 1 - (ψ tag)^2) :
    registerContinue ψ tag (searchPlaneLift ψ tag b x) =
      searchPlaneLift ψ tag b (continueSearch (ψ tag) b x) := by
  have hoff : (∑ i, if i = tag then 0 else ψ i ^ 2) = b^2 := by
    calc
      (∑ i, if i = tag then 0 else ψ i ^ 2) =
          ∑ i, (ψ i ^ 2 - if i = tag then ψ i ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = tag <;> simp [h]
      _ = b^2 := by
        rw [Finset.sum_sub_distrib, hunit, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hrem]
  have hinner : (∑ j, ψ j * (if j = tag then 0 else searchPlaneLift ψ tag b x j)) = x 1*b := by
    calc
      _ = (x 1/b) * (∑ i, if i = tag then 0 else ψ i ^2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = tag
        · simp [h]
        · simp [h, searchPlaneLift]
          ring
      _ = x 1*b := by rw [hoff]; field_simp
  funext i
  rw [continued_branch_amplitudes]
  change 2 * ψ i * (∑ j, ψ j * (if j = tag then 0 else searchPlaneLift ψ tag b x j)) -
      (if i = tag then 0 else searchPlaneLift ψ tag b x i) = _
  rw [hinner]
  by_cases hi : i = tag
  · subst i
    simp [searchPlaneLift]
    ring
  · simp [searchPlaneLift, hi]
    field_simp

/-- The outcome-zero branch remains in the source plane throughout all
physical projections and diffusions, including the initial state. -/
theorem register_continue_iterate {I : Type} [Fintype I] [DecidableEq I]
    (ψ : I → ℝ) (tag : I) (b : ℝ) (q : ℕ) (hb : b ≠ 0)
    (hunit : ∑ i, ψ i ^ 2 = 1) (hrem : b^2 = 1 - (ψ tag)^2) :
    ((registerContinue ψ tag)^[q]) ψ =
      searchPlaneLift ψ tag b (((continueSearch (ψ tag) b)^[q]) ![ψ tag,b]) := by
  induction q with
  | zero => exact (search_plane_initial ψ tag b hb).symm
  | succ q ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact register_continue_plane ψ tag b _ hb hunit hrem

/-- The final unmarked probability of the physically assembled register
is obtained on the full outcome-zero branch, without renormalizing
away the probability of the earlier flag outcomes. -/
theorem register_unmarked_failure {I : Type} [Fintype I] [DecidableEq I]
    (ψ : I → ℝ) (tag : I) (unmarked : Finset I) (b ε : ℝ) (q : ℕ)
    (htag : tag ∉ unmarked) (hb : b ≠ 0)
    (hunit : ∑ i, ψ i ^ 2 = 1) (hrem : b^2 = 1 - (ψ tag)^2)
    (hε : 0 ≤ ε) (hmass : ∑ i ∈ unmarked, (ψ i)^2 = ε)
    (hbias : b^2 = (1+ε)/2) :
    (∑ i ∈ unmarked, (((registerContinue ψ tag)^[q]) ψ i)^2) = ε^(2*q+1) := by
  rw [register_continue_iterate ψ tag b q hb hunit hrem]
  let y := (((continueSearch (ψ tag) b)^[q]) ![ψ tag,b]) 1
  calc
    _ = (y^2 / b^2) * ∑ i ∈ unmarked, (ψ i)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hit : i ≠ tag := fun he => htag (he ▸ hi)
      simp [searchPlaneLift, hit, y, div_pow, mul_pow]
      ring
    _ = (ε/b^2) * y^2 := by rw [hmass]; ring
    _ = _ := directed_search_failure_from_projection (ψ tag) b ε q hε hbias

end Qatlib.Papers.FixedPntSrch05.MainResults
