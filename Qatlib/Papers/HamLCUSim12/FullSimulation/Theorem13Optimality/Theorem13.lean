/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Theorem 13 under the success hypothesis in Equation (A7)

[ChildsWiebe2012], arXiv:1202.5822v1, Appendix A, pp. 15–17, claims that every
Figure 3 implementation of a signed linear combination fails with probability
at least `4κ/(κ+1)²`, where `κ = Σ⁺/Σ⁻` is the ratio of coefficient masses.

Equation (A6) bounds the common multiplier `K` in (A3) by `1 / ∑ j, |C j|`.
For input `ψ`, the selected outcome has probability `|K|² ‖∑ j, C j • (U j ψ)‖²`.
Equation (A7) replaces the squared output norm by the square of the signed sum
of the coefficients as an upper bound. This step can fail even with two
linearly independent unitaries, as shown in the companion module `TwoBranches`.

Here `theorem13_success_mass_identity` rewrites the ratio in (A7) in terms of
`κ`. Both failure bounds take the success inequality as an explicit hypothesis
`hp` and prove the remaining algebraic implication in (A8).
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.HamLCUSim12.FullSimulation.Theorem13Optimality

/-- The proposed squared success bound in Eqs. (A7)–(A8) of [ChildsWiebe2012]
`((Σ⁺−Σ⁻)/(Σ⁺+Σ⁻))²` of Appendix A equals `((κ−1)/(κ+1))²` with `κ = Σ⁺/Σ⁻`. -/
theorem theorem13_success_mass_identity (Sp Sm : ℝ) (hSm : 0 < Sm) :
    ((Sp - Sm) / (Sp + Sm)) ^ 2
      = ((Sp / Sm - 1) / (Sp / Sm + 1)) ^ 2 := by
  have hSmne : Sm ≠ 0 := ne_of_gt hSm
  have hsub : Sp - Sm = (Sp / Sm - 1) * Sm := by
    rw [sub_mul, div_mul_cancel₀ Sp hSmne, one_mul]
  have hadd : Sp + Sm = (Sp / Sm + 1) * Sm := by
    rw [add_mul, div_mul_cancel₀ Sp hSmne, one_mul]
  rw [hsub, hadd, mul_div_mul_right _ _ hSmne]

/-- For `κ > 0`, the failure probability in (A8) of [ChildsWiebe2012]
`P_− = 1 − pSuccess` is at least `4κ/(κ+1)²` whenever the success probability is at
most `((κ−1)/(κ+1))²`. -/
theorem theorem13_optimal_failure (κ pSuccess : ℝ) (hκ : 0 < κ)
    (hp : pSuccess ≤ ((κ - 1) / (κ + 1)) ^ 2) :
    4 * κ / (κ + 1) ^ 2 ≤ 1 - pSuccess := by
  have hne : κ + 1 ≠ 0 := ne_of_gt (by linarith)
  have hkey : 1 - ((κ - 1) / (κ + 1)) ^ 2 = 4 * κ / (κ + 1) ^ 2 := by
    field_simp [hne]
    ring
  linarith

/-- A protocol of Figure 3 in [ChildsWiebe2012] whose
success probability is at most `((Σ⁺−Σ⁻)/(Σ⁺+Σ⁻))²` (the additional inequality
in (A7)) fails with probability at least `4κ/(κ+1)²`, `κ = Σ⁺/Σ⁻`. -/
theorem theorem13_failure_lower_bound (Sp Sm pSuccess : ℝ) (hSm : 0 < Sm) (hSp : 0 < Sp)
    (hp : pSuccess ≤ ((Sp - Sm) / (Sp + Sm)) ^ 2) :
    4 * (Sp / Sm) / (Sp / Sm + 1) ^ 2 ≤ 1 - pSuccess := by
  have h1 : pSuccess ≤ ((Sp / Sm - 1) / (Sp / Sm + 1)) ^ 2 := by
    rw [theorem13_success_mass_identity Sp Sm hSm] at hp
    exact hp
  exact theorem13_optimal_failure (Sp / Sm) pSuccess (div_pos hSp hSm) h1

end Qatlib.Papers.HamLCUSim12.FullSimulation.Theorem13Optimality
