/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Returns
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A counterexample only to the uniform finite-layer interpretation

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

open Annealing

/-- The coexistence point determines an admissible bath for every
positive system size. -/
theorem transition_pos : 0 < transition := by linarith only [transition_digits.1]

/-- There are actual strings of arbitrarily large size at which the
continuum derivative is strictly negative but the uniform Metropolis
proposal moves to the left with strictly higher probability. -/
theorem bit_reversal (N : ℕ) :
    ∃ n ≥ N, ∃ z : Bits n,
      0 < hammingWeight z ∧ hammingWeight z < n ∧
      slope transition (fraction n (hammingWeight z)) < 0 ∧
      move transition_pos z (hammingWeight z+1) <
        move transition_pos z (hammingWeight z-1) := by
  obtain ⟨n,hn,i,hi,ht,hg,hv⟩ := reversals N
  obtain ⟨z,hz⟩ := exists_string ht.le
  refine ⟨n,hn,z,?_⟩
  rw [hz,move_up transition_pos z hz (hi.trans ht),move_down transition_pos z hz hi]
  exact ⟨hi,ht,hg,hv⟩

/-- No threshold in n works simultaneously for all layers with a
negative slope. The limiting assertion at an interior fraction of
strictly negative derivative is covered separately by right_eventually. -/
theorem not_uniform :
    ¬ (∀ᶠ n in atTop, ∀ z : Bits n,
        slope transition (fraction n (hammingWeight z)) < 0 →
        move transition_pos z (hammingWeight z-1) <
          move transition_pos z (hammingWeight z+1)) := by
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨n,hn,z,_,_,hg,hv⟩ := bit_reversal N
  exact (hN n hn z hg).not_ge hv.le

/-- For fixed positions with a strictly negative limiting derivative,
the paper's direction of motion holds eventually on the real bit space. -/
theorem fixed_weight (hx : x ∈ Set.Ioo (0:ℝ) 1) (hs : slope transition x < 0) :
    ∀ᶠ n in atTop, ∀ z : Bits n, hammingWeight z = layerNear x n →
      move transition_pos z (layerNear x n-1) < move transition_pos z (layerNear x n+1) :=
  right_eventually transition_pos hx
    ((tendsto_nat_floor_mul_div_atTop hx.1.le).comp tendsto_natCast_atTop_atTop) hs

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
