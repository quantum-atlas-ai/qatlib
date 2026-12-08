/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# Conservation across a BGK collision

A channel moment shared by the incoming and equilibrium populations survives
a relaxation step for any real relaxation parameter.
-/

@[expose] public section

namespace Qatlib.Concepts.LatticeKinetics.CollisionStream

/-- A linear channel moment is unchanged by BGK interpolation whenever
the equilibrium and incoming values of this moment agree. -/
theorem bgk_conserved_moment {ι : Type*} [Fintype ι] (ω : ℝ) (w f e : ι → ℝ)
    (h : (∑ i, w i * e i) = ∑ i, w i * f i) :
    (∑ i, w i * ((1-ω)*f i + ω*e i)) = ∑ i, w i * f i := by
  have regroup (i : ι) : w i * ((1-ω)*f i + ω*e i) =
      (1-ω)*(w i*f i) + ω*(w i*e i) := by ring
  simp_rw [regroup]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h]
  ring

end Qatlib.Concepts.LatticeKinetics.CollisionStream
