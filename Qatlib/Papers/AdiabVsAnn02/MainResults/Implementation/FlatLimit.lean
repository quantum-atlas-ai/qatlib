/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A smooth unique minimum with superexponential gap decay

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

/-- The normalized negative logarithm has no finite limit on this subsequence. -/
theorem diverges :
    Tendsto (fun k : ℕ => -log (minimum (width k))/(width k:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,hN⟩ := exists_nat_gt (16*(5+b))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 6] with k hkn hk
  obtain ⟨_,hm,hn⟩ := range k
  have hw : 0 < (width k:ℝ) := by exact_mod_cast (show 0 < width k by omega)
  have h := log_le_log (finite hk).1 (rate hk)
  rw [log_exp] at h
  have hb : b ≤ (k:ℝ)/16-5 := by linarith only [hN,show (N:ℝ) ≤ k by exact_mod_cast hkn]
  exact hb.trans ((le_div_iff₀ hw).mpr (by linarith only [h]))

/-- Equation (27), a negative derivative at one half and a unique global minimum
on the left are compatible with a positive ordered gap at each finite size and
a faster decay than any fixed exponential along a sequence of widths. -/
theorem example_family :
    Annealing.Barrier.Expansion cost 3 shape ∧
    (∀ x : ℝ, 0 ≤ shape x) ∧ shape 0 = 0 ∧ (∀ x : ℝ, shape x = 0 → x = 0) ∧
    (∃ d < (0:ℝ), HasDerivAt shape d (1/2)) ∧
    (∀ n : ℕ, 3 ≤ n → cost n 0 = 0 ∧ (∀ w, 0 < w → 1 ≤ cost n w) ∧ 0 < minimum n) ∧
    Tendsto width atTop atTop ∧
    Tendsto (fun k : ℕ => -log (minimum (width k))/(width k:ℝ)) atTop atTop := by
  refine ⟨expansion,fun x => mul_nonneg (expNegInvGlue.nonneg _) (exp_pos _).le,
    root,?_,⟨_,?_,slope⟩,?_,unbounded,diverges⟩
  · intro x h
    by_contra hx
    exact (positive hx).ne' h
  · linarith only [positive (show (1/2:ℝ) ≠ 0 by norm_num)]
  · exact fun n hn => ⟨cost_zero _,fun _ hw => optimum (by omega) hw,minimum_pos hn⟩

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
