/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Squares.Guarantee
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Vanishing error for small perfect squares
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Squares

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive


open Filter Topology

/-- Probability of a correct label set cannot exceed one. -/
theorem success_le (S : Finset (Fin N)) : success S ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun z _ _ => (experiment S).nonneg z)).trans_eq (experiment S).sum_one

/-- The square root is unknown to the circuit and may grow with the
input. The explicit sufficient regime is t³/N² → 0. -/
theorem vanishing {n b : ℕ → ℕ} (S : (i : ℕ) → Finset (Fin (n i)))
    (hn : ∀ᶠ i in atTop, 0 < n i)
    (hs : ∀ᶠ i in atTop, (S i).card = (b i)^2)
    (ht : Tendsto (fun i => ((S i).card:ℝ)^3/(n i:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun i => success (S i)) atTop (𝓝 1) := by
  have hu := ht.const_mul (64/3 : ℝ)
  rw [mul_zero] at hu
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub hu
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun i => success_le (S i))
  filter_upwards [hn,hs] with i hi hj
  exact sub_le_comm.mp (square_count hi (S i) hj)

/-- In particular, any fixed square count is recovered with probability
tending to one. Only an eventual cardinality promise is required. -/
theorem fixed {b : ℕ} (S : (N : ℕ) → Finset (Fin N))
    (hs : ∀ᶠ N in atTop, (S N).card = b^2) :
    Tendsto (fun N => success (S N)) atTop (𝓝 1) := by
  refine vanishing (n := id) (b := fun _ => b) S (eventually_gt_atTop 0) hs ?_
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  apply (tendsto_const_nhds (x := ((b^2:ℕ):ℝ)^3) |>.div_atTop ht).congr'
  filter_upwards [hs] with N he
  dsimp only [id]
  rw [he]

end Qatlib.Papers.QSearchBoyer96.MainResults.Squares
