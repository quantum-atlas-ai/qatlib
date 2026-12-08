/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.MonitoredShad23.ShadowChannel

@[expose] public section

namespace QatlibTests.Papers.MonitoredShadowChannel

open Matrix Qatlib Qatlib.Papers.MonitoredShad23
open Qatlib.Foundations.PureStateMath
open scoped BigOperators RealInnerProductSpace

/-- The output on any density matrix, prepared from the trajectory record, is its dual moment. -/
theorem density_dual_moment {O : Type*} [Fintype O] {d : ℕ}
    (K : O → Operator d) (complete : ∑ o, (K o)ᴴ * K o = 1) (hd : d ≠ 0)
    (ρ : MState (Fin d)) :
    prepareRecords K complete (fun o => dualSnapshot (K o)) ρ.M =
      (d : ℝ) • ∑ o, (recordWeight (K o) * ⟪dualSnapshot (K o), ρ.M⟫) • dualSnapshot (K o) :=
  dual_shadow_eq_moment K complete hd ρ.M

end QatlibTests.Papers.MonitoredShadowChannel
