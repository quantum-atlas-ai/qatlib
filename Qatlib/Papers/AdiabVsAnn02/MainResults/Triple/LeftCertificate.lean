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
# Exact exclusion of all left-hand minima at 0.43405
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

/-- A positive sum of squares and nonnegative Bernstein terms
excludes all left-hand competitors at the selected parameter. -/
theorem left_exclude (hu : u ∈ Set.Icc (0:ℝ) (1/2)) :
    target < V 3 (8681/20000) u := by
  have h₀ : 0 ≤ u-0 := sub_nonneg.mpr hu.1
  have h₁ : 0 ≤ 1/2-u := sub_nonneg.mpr hu.2
  have h₂ : u ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  apply (certify (s := 8681/20000) (by constructor <;> norm_num) (by norm_num [target]) h₂).1
  have he : test (8681/20000) u =
      (u-(297/5000)+(21722357565178238288091/39062500000000000000000000))^2/2 +
      (37619188826611703319639291177095828389687575719/3051757812500000000000000000000000000000000000000000) +
      (u-(297/5000))^2*(
        (7498496370671868291809/1757812500000000000000)*(u-0)^4 +
        (12847995274440309706103/146484375000000000000)*(1/2-u)*(u-0)^3 +
        (35468942520846121856603/97656250000000000000)*(1/2-u)^2*(u-0)^2 +
        (80781102236820038382103/146484375000000000000)*(1/2-u)^3*(u-0) +
        (56273151877448290594201/195312500000000000000)*(1/2-u)^4) := by
    unfold test gSym target
    ring
  rw [he]
  positivity

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
