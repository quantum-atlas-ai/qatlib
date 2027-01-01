/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatCompare
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The minimum over the entire bit space

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
open scoped Classical
variable {n m k j w a b : ℕ} {s t x y z r E C ε : ℝ}
variable {v u : Fin (n+1) → ℝ}

namespace Profiles

open Filter

/-- The ordered full gap is no larger than its reduced counterpart
after both are minimized over the full physical parameter interval. -/
theorem whole (hn : 3 ≤ n) : cube_min n ≤ minimum n := by
  have hb : BddBelow (cube_split n '' Set.Icc (0:ℝ) 1) := by
    refine ⟨0,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact (cube_pos hn hs.2).le
  obtain ⟨s,hs,he⟩ := attains (regular n)
  rw [minimum,← he]
  exact (csInf_le hb ⟨s,hs,rfl⟩).trans (compare hn hs.2)

/-- Both full and symmetric ordered gaps are positive and the same finite
upper estimate controls the full system. -/
theorem actual (hk : 6 ≤ k) :
    0 < cube_min (width k) ∧ cube_min (width k) ≤ minimum (width k) ∧
      minimum (width k) ≤ exp ((5-(k:ℝ)/16)*width k) := by
  obtain ⟨_,_,_⟩ := range k
  have hw : 3 ≤ width k := by omega
  exact ⟨cube_min_pos hw,whole hw,rate hk⟩

/-- The logarithmic obstruction concerns the actual lowest two energies,
without a restriction to the invariant subspace. -/
theorem whole_diverges :
    Tendsto (fun k : ℕ => -log (cube_min (width k))/(width k:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ diverges
  filter_upwards [eventually_ge_atTop 6] with k hk
  exact div_le_div_of_nonneg_right
    (neg_le_neg (log_le_log (actual hk).1 (actual hk).2.1)) (Nat.cast_nonneg _)

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
