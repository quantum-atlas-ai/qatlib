/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatAction
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A counterexample to the unrestricted weight-profile extension

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Filter Set
open scoped Topology ContDiff
variable {s t x y z r C θ φ : ℝ}

namespace Profiles



/-- At either natural normalization of the leading coefficient there are
two competing interior minima separated by a positive barrier. The action in
(26) is well defined, but no polynomial prefactor gives (25) for the global
ordered gap along the whole path. This concerns the hypotheses in (27)
without an additional fixed-arity locality assumption. -/
theorem obstruction (hc : 0 < C) :
    Annealing.Barrier.Expansion cost 3 shape ∧ ContDiff ℝ ∞ shape ∧
    IsMinOn shape (Icc (0:ℝ) 1) 0 ∧
    (∀ u ∈ Icc (0:ℝ) 1, IsMinOn shape (Icc (0:ℝ) 1) u → u = 0) ∧
    (∃ d < (0:ℝ), HasDerivAt shape d (1/2)) ∧
    (∀ n : ℕ, 3 ≤ n → cost n 0 = 0 ∧ (∀ w, 0 < w → 1 ≤ cost n w) ∧
      0 < cube_min n ∧ cube_min n ≤ minimum n) ∧
    (∃ s θ φ, wells C s θ φ ∧ 0 < action C s θ φ ∧
      ∀ A > (0:ℝ), ∀ p : ℝ, ∀ᶠ k : ℕ in atTop,
      0 < cube_min (width k) ∧ cube_min (width k) ≤ minimum (width k) ∧
      minimum (width k) < A*(width k:ℝ)^p*exp (-action C s θ φ*width k)) ∧
    Tendsto width atTop atTop ∧
    Tendsto (fun k : ℕ => -log (cube_min (width k))/(width k:ℝ)) atTop atTop ∧
    Tendsto (fun k : ℕ => -log (minimum (width k))/(width k:ℝ)) atTop atTop := by
  obtain ⟨s,x,y,h⟩ := coexist hc
  refine ⟨expansion,smooth,unique.1,unique.2,⟨_,?_,slope⟩,?_,
    ⟨s,x,y,h,strict_action h,fun _ ha p => beats ha p _⟩,unbounded,whole_diverges,diverges⟩
  · linarith only [positive (show (1/2:ℝ) ≠ 0 by norm_num)]
  · exact fun n hn => ⟨cost_zero n,fun _ hw => optimum (by omega) hw,cube_min_pos hn,whole hn⟩

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
