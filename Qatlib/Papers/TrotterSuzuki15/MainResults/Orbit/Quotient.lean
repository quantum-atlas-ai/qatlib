/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Estimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering the total generator from small displacements

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The physical displacement norm divided by |h| tends to the
generator norm for every vector in the common algebraic domain. -/
theorem quotient (hU : Generated X U) (v : D) :
    Tendsto (fun h : ℝ => ‖U h v - (v : Completion D)‖ / |h|)
      (𝓝[≠] 0) (𝓝 ‖X v‖) := by
  have hh := (hasDerivAt_iff_tendsto_slope_zero.mp (hU.origin v)).norm
  simpa only [zero_add,hU.zero,norm_smul,norm_inv,Real.norm_eq_abs,Completion.norm_coe,
    div_eq_inv_mul] using! hh

/-- An estimate for every finite difference passes to a graph
seminorm estimate with the same constant. -/
theorem pass_limit (hU : Generated X U) (v w : D)
    (he : ∀ h : ℝ, ‖U h v - (v : Completion D)‖ ≤
      ‖U h w - (w : Completion D)‖ + |h| * C * dist x y) :
    ‖X v‖ ≤ ‖X w‖ + C * dist x y := by
  refine le_of_tendsto_of_tendsto (quotient hU v) ((quotient hU w).add_const (C * dist x y)) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp := abs_pos.mpr (show h ≠ 0 from hh)
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  convert he h using 2
  ring

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
