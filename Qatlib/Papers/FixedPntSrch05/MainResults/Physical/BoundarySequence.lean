/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CapOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A sequence of realized demands just above powers of three

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Real Qatlib.Papers.QuantumSearch05.MainResults
variable {q m n : ℕ} {ε d x : ℝ}

namespace Budget

/-- One exponent above the previous recursive threshold. -/
def edge (m : ℕ) : ℝ := ((3^m:ℕ):ℝ)+1

/-- Nontrivial demand at every edge. -/
theorem edge_pos (m : ℕ) : 1 < edge m := by
  unfold edge
  exact lt_add_of_pos_left _ (by positivity)

/-- The minimal odd exponent at this threshold needs just one additional call. -/
theorem edge_any (m : ℕ) : anyDepth (edge m) = queries m + 1 := by
  have hl : ¬ anyDepth (edge m) ≤ queries m := by
    rw [least,edge,three_pow_eq_two_mul_queries]
    linarith
  have hu : anyDepth (edge m) ≤ queries m+1 := by
    rw [least,edge,three_pow_eq_two_mul_queries]
    push_cast
    linarith
  omega

/-- The classical cap here is the previous power of three. -/
theorem edge_classical (m : ℕ) : classical (edge m) = 2*queries m+1 := by
  rw [← three_pow_eq_two_mul_queries,edge,classical,add_sub_cancel_right]
  exact Nat.ceil_natCast _

/-- The phase recursion already requires an entire additional recursion. -/
theorem edge_depth (m : ℕ) : depth (edge m) = m+1 := by
  have hp := zero_lt_one.trans (edge_pos m)
  have hl : ¬ depth (edge m) ≤ m := by rw [least_depth hp,edge]; linarith
  have hu : depth (edge m) ≤ m+1 := by
    rw [least_depth hp,edge,pow_succ]
    have hx : 1 ≤ (3:ℝ)^m := one_le_pow₀ (by norm_num)
    push_cast
    linarith
  omega

/-- Exact data calls at each edge. -/
theorem edge_phase (m : ℕ) : phase (edge m) = 3*queries m + 1 := by
  rw [phase,edge_depth,queries_succ]

/-- Both edge ratios can be expressed as signed errors from their sharp bounds. -/
theorem edge_ratios (m : ℕ) :
    (phase (edge m):ℝ)/anyDepth (edge m) = 3 - 2/((queries m:ℝ)+1) ∧
    (classical (edge m):ℝ)/phase (edge m) = 2/3 + 1/(3*(3*(queries m:ℝ)+1)) := by
  rw [edge_any,edge_phase,edge_classical]
  push_cast
  constructor <;> field_simp <;> ring

end Budget

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
