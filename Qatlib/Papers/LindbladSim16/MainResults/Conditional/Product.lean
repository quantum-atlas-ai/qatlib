/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Conditional.Split

@[expose] public section

/-!
# Splitting a coefficient product along two disjoint sets of positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Conditional

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (Small vacant support support_card count_support bit count labels address)
open Qatlib.Papers.LindbladSim16.MainResults.Draw

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] [DecidableEq Y] {z : X} {u : Y}

variable (a : Small (z,u) r h)

theorem disjoint : Disjoint (support (address a)) (support (extras a)) := by
  rw [Finset.disjoint_left]
  exact fun i hi hh => (Finset.mem_filter.mp hh).2
    ((fits_extras a).2 i (Finset.mem_filter.mp hi).2)

theorem union : support a = support (address a) ∪ support (extras a) := by
  ext i
  simp only [support,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hi : (a.val i).1 = z <;> simp [address,extras,extra,Prod.ext_iff,hi]

theorem separate (w : X → Y → ℝ) :
    (∏ i ∈ support a, w (a.val i).1 (a.val i).2) =
      (∏ i ∈ support (address a), w ((address a).val i) (a.val i).2) *
        (∏ i ∈ support (extras a), w z ((extras a).val i)) := by
  rw [union,Finset.prod_union (disjoint a)]
  refine congrArg ((∏ i ∈ support (address a), w ((address a).val i) (a.val i).2) * ·)
    (Finset.prod_congr rfl fun i hi => ?_)
  have hj : (a.val i).1 = z := by
    by_contra hne
    exact (Finset.mem_filter.mp hi).2 ((fits_extras a).2 i hne)
  simp [hj,extras,extra]

end Qatlib.Papers.LindbladSim16.MainResults.Conditional
