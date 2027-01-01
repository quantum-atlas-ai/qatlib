/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Representatives
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The triangular iteration in Section 6

Pair the asymmetric words in the exponent itself. The representative
form and the version with a half factor are proved separately.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.SK

open Definitions Message

variable {p : ℕ}


variable (β γ : Fin p → ℝ) (m : ℕ) (u : Edges p)

theorem half_sum :
    (1/2:ℂ) * ∑ v ∈ asymmetric p, R β γ m v * delta γ v u =
      ∑ v ∈ representatives p, R β γ m v * delta γ v u := by
  rw [sum_pairs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [R_bar β γ m ((represents v).mp hv).1,delta_bar]
  ring

private theorem paired_sum :
    -(1/2:ℂ) * ∑ v ∈ asymmetric p, R β γ m v * (phase γ u v : ℂ)^2 =
      ∑ v ∈ representatives p, R β γ m v * delta γ v u := by
  rw [sum_pairs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [R_bar β γ m ((represents v).mp hv).1,delta]
  ring

theorem split :
    -(1/2:ℂ) * ∑ v, R β γ m v * (phase γ u v : ℂ)^2 =
      -(1/2:ℂ) * ∑ v with level v = 0, Q β v * (phase γ u v : ℂ)^2 +
        ∑ v ∈ representatives p, R β γ m v * delta γ v u := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun v => level v = 0),mul_add]
  refine congrArg₂ (· + ·) ?_ (paired_sum β γ m u)
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [R_symmetric β γ m (Finset.mem_filter.mp hv).2]

theorem paired_step :
    R β γ (m+1) u = X β γ u *
      Complex.exp (∑ v ∈ representatives p, R β γ m v * delta γ v u) := by
  rw [iterate,split,Complex.exp_add,X,mul_assoc]

/-- Eq. (6.23) in the original asymmetric indexing. -/
theorem half_step :
    R β γ (m+1) u = X β γ u * Complex.exp ((1/2:ℂ) *
      ∑ v ∈ asymmetric p, R β γ m v * delta γ v u) := by
  rw [half_sum,paired_step]

/-- Only lower levels of the table need to be read. -/
theorem triangular_fixed :
    R β γ p u = X β γ u * Complex.exp
      (∑ v ∈ representatives p with level v < level u, R β γ p v * delta γ v u) := by
  have h : ∑ v ∈ representatives p with level v < level u, R β γ p v * delta γ v u =
      ∑ v ∈ representatives p, R β γ p v * delta γ v u := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hn => ?_
    have ht : level u ≤ level v :=
      le_of_not_gt fun hl => hn (Finset.mem_filter.mpr ⟨hv,hl⟩)
    rw [delta_zero γ ht,mul_zero]
  rw [h,← paired_step,iterate,← fixed]

end Qatlib.Papers.QAOADepthCut22.MainResults.SK
