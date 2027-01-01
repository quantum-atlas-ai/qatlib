/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Tetrahedral
public import Qatlib.Papers.JohnsonWalk16.ReducedDefs
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Mark independence and an explicit test of the printed ratio

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Layers

variable {n k : ℕ} {v w : JohnsonVertex n k} {i j : Fin (k+1)}

/-- The multiplicities of all layers are independent of the chosen subset. -/
theorem same_sizes (u w : JohnsonVertex n k) : size u = size w := by
  funext i
  rw [multiplicity,multiplicity]

/-- Any two marks have exactly the same success probability, without
taking a limit in the number of ground points. -/
theorem any_mark (hn : 2*k ≤ n) (u w : JohnsonVertex n k) (γ t : ℝ) :
    hit u γ t = hit w γ t := by
  rw [measured hn,measured hn]
  simp only [generator,reduced,coeff,input,same_sizes u w]

/-- Correct normalized coefficient: row population over column population. -/
theorem ratio (hn : 2*k ≤ n) (w : JohnsonVertex n k) (i j : Fin (k+1)) :
    coeff w i j = entries n k i j * Real.sqrt (size w i / size w j) := by
  rw [Real.sqrt_div (positive hn w i).le,coeff,mul_div_assoc]

/-- At n=6 the actual layer sizes give a value of three while the
reversed ratio fails. This tests both counts against the same graph. -/
theorem printed_ratio (w : JohnsonVertex 6 3) :
    entries 6 3 2 3 = 1 ∧ size w 2 = 9 ∧ size w 3 = 1 ∧ coeff w 2 3 = 3 ∧
      entries 6 3 2 3 * Real.sqrt (size w 3 / size w 2) ≠ coeff w 2 3 := by
  have h : entries 6 3 2 3 = 1 := by norm_num [entries]
  have h₂ : size w 2 = 9 := by
    rw [multiplicity]
    norm_num
  have h₃ : size w 3 = 1 := by
    rw [multiplicity]
    norm_num
  have he := four_entries (by decide) w 2 3
  norm_num at he
  refine ⟨h,h₂,h₃,?_,?_⟩
  · rw [ratio (by decide),h,h₂,h₃]
    norm_num
  rw [h,h₂,h₃,he]
  exact Qatlib.Papers.JohnsonWalk16.ReducedDefs.reported_normalization_ratio_failure

end Layers

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
