/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact exclusion of all right-hand minima at 0.4341
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

/-- A positive sum of squares and nonnegative Bernstein terms
excludes all right-hand competitors at the selected parameter. -/
theorem right_exclude (hu : u ∈ Set.Icc (1/2:ℝ) (1)) :
    target < V 3 (4341/10000) u := by
  have h₀ : 0 ≤ u-1/2 := sub_nonneg.mpr hu.1
  have h₁ : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  have h₂ : u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  apply (certify (s := 4341/10000) (by constructor <;> norm_num) (by norm_num [target]) h₂).1
  have he : test (4341/10000) u =
      (u-(7/10)+(-1216753489/312500000000))^2/2 +
      (17550436228256326879/195312500000000000000000) +
      (u-(7/10))^2*(
        (18110007917/156250000)*(u-1/2)^4 +
        (20548201428/48828125)*(1-u)*(u-1/2)^3 +
        (441788552769/781250000)*(1-u)^2*(u-1/2)^2 +
        (57720775621/195312500)*(1-u)^3*(u-1/2) +
        (40140313103/781250000)*(1-u)^4) := by
    unfold test gSym target
    ring
  rw [he]
  positivity

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
