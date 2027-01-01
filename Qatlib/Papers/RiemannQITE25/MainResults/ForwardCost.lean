/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.LastFlag
public import Qatlib.Papers.RiemannQITE25.MainResults.FootnoteCost

@[expose] public section

/-!
# A last writer with arbitrary access to earlier conjunctions

In Section 3.1 of arXiv:2504.01065v1, price the first n−2 binary
merges as separate reversible computations. The last writer is free
to choose pairs throughout the register, using previously computed
conjunctions and a fresh output. The second bound assumes that
footnote 3 is charged separately in the same units as the total.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.ForwardCost

open FlagLayers FlagObstruction FlagLimit FlagLowerBound FlagAddress WireSeparation

variable {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
variable {x : Finset (Fin n) → Bits W} {t : W}

/-- Count every local binary merge in the prefix, then all interactions
of the final register-wide writer. -/
def total (parts : List (List Layer)) (w : LastFlag.Writer W) : ℕ :=
  (parts.map List.length).sum + LastFlag.count w

/-- At least three paid interactions per merge on average even if the
last merge is not restricted to the two active control wires. -/
theorem forward {parts : List (List Layer)} (hn : parts.length + 2 = n)
    (hp : ∀ a ∈ parts, Detects (slices (compute a)))
    (hl : Labels x) (hz : ∀ a, x a t = false)
    (w : LastFlag.Writer W) (hw : LastFlag.allowed w)
    (hr : Recognizes x t (LastFlag.execute w)) :
    3 * (n - 1) ≤ total parts w := by
  have h (ls : List (List Layer)) (hs : ∀ a ∈ ls, Detects (slices (compute a))) :
      3 * ls.length ≤ (ls.map List.length).sum := by
    induction ls with
    | nil => simp
    | cons a as ih =>
      have h₁ := detection_cost _ (hs a (by simp))
      have h₂ := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
      rw [List.length_cons,List.map_cons,List.sum_cons]
      omega
  have h₁ := h parts hp
  have h₂ := LastFlag.three_le hl hz w hw hr
  unfold total
  omega

/-- Literal addition of n/2 in the two-wire units of the report
already exceeds the published total by at least one. -/
theorem footnote {parts : List (List Layer)} (hn : parts.length + 2 = n)
    (hp : ∀ a ∈ parts, Detects (slices (compute a)))
    (hl : Labels x) (hz : ∀ a, x a t = false)
    (w : LastFlag.Writer W) (hw : LastFlag.allowed w)
    (hr : Recognizes x t (LastFlag.execute w)) :
    (GateCount.dbqiteEntanglingCount n true : ℝ) + 1 ≤
      (total parts w : ℝ) + (GateCount.classicalCorrectionCount n : ℝ) := by
  have h : (↑(3 * (n-1) : ℕ) : ℝ) ≤ total parts w :=
    Nat.cast_le.mpr (forward hn hp hl hz w hw hr)
  rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h
  rw [GateCount.dbqite_entangling_count_midCircuit n (by omega), GateCount.classicalCorrectionCount]
  norm_num at h ⊢
  linarith

end Qatlib.Papers.RiemannQITE25.MainResults.ForwardCost
