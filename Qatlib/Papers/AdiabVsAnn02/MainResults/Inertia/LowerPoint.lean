/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Sweep

@[expose] public section

/-!
# Eight hundred and forty-eight bits at interpolation time 0.3660

Exact integer recurrences test two ordered levels on either side of
their rational brackets. Each interval has width one ten-millionth.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

namespace Numeric

/-- Unit field at s=183/500, with energies measured in units of 1/20000000. -/
def left (e : ℕ) (f : ℕ → Bool) : Test 848 := ⟨3660000,10000000,e,f⟩

/-- No negative pivots at 114.2932928. -/
theorem left_low : (left 2285865856 (fun _ => false)).Accepted := by
  decide +kernel

/-- A negative pivot at 114.2932929. -/
theorem left_first : (left 2285865858 (fun i => i == 295)).Accepted := by
  decide +kernel

/-- A single negative pivot at 114.3385888. -/
theorem left_second : (left 2286771776 (fun i => i == 212)).Accepted := by
  decide +kernel

/-- Two negative pivots at 114.3385889. -/
theorem left_high : (left 2286771778 (fun i => i == 212 || i == 296)).Accepted := by
  decide +kernel

end Numeric

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
