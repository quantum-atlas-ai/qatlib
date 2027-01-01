/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Layers

@[expose] public section

/-!
# The row mass depends only on forced labels and a truncated binomial sum
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Mass

open Polynomial
open Matrix
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {A I J : Type} {D r h k l m q : ℕ}

variable [Fintype A] [DecidableEq A] [DecidableEq J] (R : Rows D J A) (z : J × A)


/-- Unnormalized total drift weight for at most s occupied positions
on a grid with b free sites. -/
def freeMass (x : ℝ) (b s : ℕ) :=
  ∑ i ∈ Finset.range (s+1), (b.choose i : ℝ) * x^i

theorem shifted (g : ℕ → ℝ) (hk : k ≤ h) :
    (∑ l ∈ Finset.range (h+1), if k ≤ l then g (l-k) else 0) =
      ∑ i ∈ Finset.range (h-k+1), g i := by
  rw [show h+1 = k+(h-k+1) by omega,Finset.sum_range_add]
  have he : (∑ l ∈ Finset.range k, if k ≤ l then g (l-k) else 0) = 0 :=
    Finset.sum_eq_zero fun l hl => ite_eq_right (not_le_of_gt (Finset.mem_range.mp hl))
  rw [he,zero_add]
  exact Finset.sum_congr rfl fun i _ => by simp

variable [Fintype J]

/-- Exact mass of each compressed purifier row. The formula involves
only the jump-label list and a scalar sum with at most h+1 terms. -/
theorem mass (hz : R.coeff z.1 z.2 = 1) (j : Small z.1 r h) :
    (compressed R z r h).mass j =
      (∏ i, forced R z (j.val i)) *
        freeMass (drift R z) (r-count z.1 j.val) (h-count z.1 j.val) := by
  rw [row_layers,freeMass]
  simp only [layer_formula R z hz,←Finset.mul_sum]
  exact congrArg ((∏ i, forced R z (j.val i)) * ·)
    (shifted (fun d => ((r-count z.1 j.val).choose d : ℝ) * drift R z ^ d) j.property)

end Qatlib.Papers.LindbladSim16.MainResults.Mass
