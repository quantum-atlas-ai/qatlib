/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The depth expression in the qFLO estimate

[RandDepth24], Lemma 7, substitutes a claimed identity into the
continuous depth factor. With `L = log (1 / ε)` and `m = L / log L`,
the factor `ε⁻¹ᐟᵐ` is `L`, whereas the expression on the right of
Eq. (95) is smaller than one for sufficiently large `L`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.RandDepth24.MainResults

/-- Substitution of the proposed continuous node count gives precisely
`L` for the precision factor on the left of Eq. (95). -/
theorem precision_factor_at_proposed_nodes (L : ℝ) (hL : 1 < L) :
    ((Real.exp (-L))⁻¹) ^ ((L / Real.log L)⁻¹) = L := by
  have hp : 0 < L := zero_lt_one.trans hL
  have hl : 0 < Real.log L := Real.log_pos hL
  rw [Real.exp_neg, inv_inv, Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp]
  rw [show L * (L / Real.log L)⁻¹ = Real.log L by
    rw [inv_div]
    field_simp]
  exact Real.exp_log hp

/-- At the proposed continuous node count, the two expressions set
equal in Eq. (95) lie on opposite sides of one for `L ≥ e`. -/
theorem printed_depth_relation_fails (L : ℝ) (hL : Real.exp 1 ≤ L) :
    1 < ((Real.exp (-L))⁻¹) ^ ((L / Real.log L)⁻¹) ∧
      (L / Real.log L) / L ^ 2 < 1 := by
  have hlarge : 1 < L := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hL
  have hp : 0 < L := zero_lt_one.trans hlarge
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hL
  refine ⟨by rw [precision_factor_at_proposed_nodes L hlarge]; exact hlarge, ?_⟩
  apply (div_lt_one (pow_pos hp _)).2
  exact (div_le_self hp.le hlog).trans_lt (by nlinarith [mul_pos hp (sub_pos.mpr hlarge)])

end Qatlib.Papers.RandDepth24.MainResults
