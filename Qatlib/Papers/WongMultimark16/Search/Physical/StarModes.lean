/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Marked eigenvectors of the three- and four-coordinate leading blocks

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

/-- Unnormalized vector of Appendix A.3 in the order a,b,i. -/
def ray3 (w t : ℝ) : Fin 3 → ℝ := ![-w/(t+1),1,-w/t]

/-- Unnormalized vector of Appendix A.4 in the order a,b,i,j. -/
def ray4 (w t : ℝ) : Fin 4 → ℝ := ![-w/(t+1),1,-w/t,-w/t]

/-- The cubic enforces precisely the remaining middle row equation. -/
theorem middle (ht : t < -1) (he : cubic d g (w^2) t = 0) :
    -w*(-w/(t+1)) + -g + (d-2)*(-w*(-w/t)) = t := by
  have hn : t ≠ 0 := by linarith
  have hp : t+1 ≠ 0 := by linarith
  unfold cubic at he
  field_simp
  linear_combination -he

/-- Verifying the three-row eigenvector without presupposing a root formula. -/
theorem triple_mode (ht : t < -1) (he : cubic 3 g (w^2) t = 0) :
    ray3 w t ≠ 0 ∧ triple g w *ᵥ ray3 w t = t • ray3 w t := by
  have hn : t ≠ 0 := by linarith
  have hp : t+1 ≠ 0 := by linarith
  have h := middle ht he
  refine ⟨fun h => one_ne_zero (congrFun h 1 : (1:ℝ) = 0),?_⟩
  funext i
  fin_cases i <;> simp [triple,ray3,mulVec,dotProduct,Fin.sum_univ_succ]
  · field_simp; ring
  · linarith
  · field_simp

/-- The two equal components give a genuine eigenvector of the quartic block. -/
theorem four_mode (ht : t < -1) (he : cubic 4 g (w^2) t = 0) :
    ray4 w t ≠ 0 ∧ four g w *ᵥ ray4 w t = t • ray4 w t := by
  have hn : t ≠ 0 := by linarith
  have hp : t+1 ≠ 0 := by linarith
  have h := middle ht he
  refine ⟨fun h => one_ne_zero (congrFun h 1 : (1:ℝ) = 0),?_⟩
  funext i
  fin_cases i <;> simp [four,ray4,mulVec,dotProduct,Fin.sum_univ_succ]
  · field_simp; ring
  · linarith
  · field_simp
  · field_simp

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
