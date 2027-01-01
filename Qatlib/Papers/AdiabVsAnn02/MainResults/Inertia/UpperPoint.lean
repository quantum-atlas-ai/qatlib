/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Sweep

@[expose] public section

/-!
# Eight hundred and forty-eight bits at interpolation time 0.3675

Each prefix, including the spike row and the last weight, is checked
by integer arithmetic in the Lean kernel.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

namespace Numeric

/-- Unit field at s=147/400, with energies measured in units of 1/20000000. -/
def right (e : ℕ) (f : ℕ → Bool) : Test 848 := ⟨3675000,10000000,e,f⟩

/-- No negative pivots at 114.4963500. -/
theorem right_low : (right 2289927000 (fun _ => false)).Accepted := by
  decide +kernel

/-- A negative pivot at 114.4963501. -/
theorem right_first : (right 2289927002 (fun i => i == 291)).Accepted := by
  decide +kernel

/-- A single negative pivot at 114.5988341. -/
theorem right_second : (right 2291976682 (fun i => i == 210)).Accepted := by
  decide +kernel

/-- Two negative pivots at 114.5988342. -/
theorem right_high : (right 2291976684 (fun i => i == 210 || i == 296)).Accepted := by
  decide +kernel

end Numeric

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
