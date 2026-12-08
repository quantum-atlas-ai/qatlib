/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# Equilibrium row moments of D2Q9

[SanavioSucci2024], Table I and Eqs. (8)–(11), restricted to unit density
and horizontal velocity. Each row has a transverse quadrature weight.
[Source](https://arxiv.org/abs/2310.17973v4).
-/

@[expose] public section

noncomputable section
namespace Qatlib.Papers.CarlemanLB24.MainResults

/-- Horizontal population in a fixed transverse row, with the rest,
negative and positive abscissa weights supplied by the caller. -/
def shearPopulation (row weight cx u : ℝ) : ℝ :=
  row * weight * (1 + 3 * cx * u + 9 / 2 * (cx * u)^2 - 3 / 2 * u^2)

/-- Summing the three equilibrium populations gives the transverse weight
regardless of the horizontal velocity. -/
theorem row_mass (w u : ℝ) :
    shearPopulation w (1/6) (-1) u + shearPopulation w (2/3) 0 u +
      shearPopulation w (1/6) 1 u = w := by
  unfold shearPopulation
  ring

/-- The two moving channels carry exactly the prescribed row momentum. -/
theorem row_momentum (w u : ℝ) :
    shearPopulation w (1/6) 1 u - shearPopulation w (1/6) (-1) u = w * u := by
  unfold shearPopulation
  ring

end Qatlib.Papers.CarlemanLB24.MainResults
