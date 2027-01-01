/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Strict
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Energy
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A polynomial identity on the full adjacency space

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

variable {n : ℕ} {v w : JohnsonVertex n 3} {γ x y a b : ℝ} {ψ φ : Vec n 3}

/-- A single spectral factor applied to a radial function. -/
theorem residual (w v : JohnsonVertex n 3) (f : ℕ → ℝ) (x : ℝ) :
    op (shifted (links n 3) x) (profile w f) v =
      ((radial v w f - x * f (exchangeDistance v w) : ℝ) : ℂ) := by
  rw [shifted_eval,PiLp.sub_apply,act,PiLp.smul_apply,Complex.ofReal_sub,Complex.ofReal_mul]
  rfl

/-- First two nonconstant profiles in the three successive factors. -/
def oneStep (i : ℕ) : ℝ := if i = 0 then 3 else if i = 1 then 1 else 0

/-- Second profile with support at distances at most two. -/
def twoSteps (i : ℕ) : ℝ := if i = 0 then 12 else if i = 1 then 8 else if i = 2 then 4 else 0

/-- The first factor adds three copies of the central ket. -/
theorem first_factor (w : JohnsonVertex n 3) :
    op (shifted (links n 3) (-3)) (ket w) = profile w oneStep := by
  ext v
  rw [shifted_eval,PiLp.sub_apply,PiLp.smul_apply,ket_row,ket_at]
  change _ = (oneStep (exchangeDistance v w) : ℂ)
  simp only [← zero_iff]
  have hd : exchangeDistance v w ≤ 3 := distance_le _ _
  generalize exchangeDistance v w = i at hd ⊢
  interval_cases i <;> norm_num [oneStep]

/-- The intermediate factor removes the eigenvalue n minus seven. -/
theorem second_factor (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    op (shifted (links n 3) (n-7)) (profile w oneStep) = profile w twoSteps := by
  ext v
  rw [residual,row hn]
  change _ = (twoSteps (exchangeDistance v w) : ℂ)
  congr 1
  have hd : exchangeDistance v w ≤ 3 := distance_le _ _
  generalize exchangeDistance v w = i at hd ⊢
  interval_cases i <;> norm_num [oneStep,twoSteps] <;> ring

/-- Applying the product to every column gives the very same constant
vector. This also controls modes outside the marked distance layers. -/
theorem product (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    op (shifted (links n 3) (2*n-9))
      (op (shifted (links n 3) (n-7)) (op (shifted (links n 3) (-3)) (ket w))) =
        WithLp.toLp 2 (fun _ => (36:ℂ)) := by
  rw [first_factor,second_factor hn]
  ext v
  rw [residual,row hn]
  have hd : exchangeDistance v w ≤ 3 := distance_le _ _
  generalize exchangeDistance v w = i at hd ⊢
  change _ = (36:ℂ)
  interval_cases i <;> norm_num [twoSteps] <;> ring

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
