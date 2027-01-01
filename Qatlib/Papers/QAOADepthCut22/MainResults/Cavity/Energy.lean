/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Hamiltonian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Per-instance energy as a finite sum of products

Separate the coupling in the measured cost from the phase on its
own edge, before taking an expectation over any disorder.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message Circuit

variable {n p : ℕ} (β γ : Fin p → ℝ)

/-- One path assignment and one marked pair in the energy sum. -/
def contribution (z : Fin n → Bits p) (e : Bond n) (J : Bond n → ℝ) :=
  (∏ i, f β (z i)) * onPair rootSpin z e * ∏ d, sample γ z e d (J d)

private theorem normalize (hn : 0 < n) (a b v : ℂ) (j : ℝ) :
    a * (v * (((j:ℂ) * b / Real.sqrt n) / n)) =
      a * b * ((Real.sqrt n * (j:ℂ)) * v) / (n:ℂ)^2 := by
  have hs : (Real.sqrt n : ℂ)^2 = (n:ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n)
  have hr : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← hs]
  field_simp

/-- The actual Born expectation, with one factor for each independent label. -/
theorem energy_expansion (hn : 0 < n) (J : Bond n → ℝ) :
    (instanceEnergy β γ J : ℂ) =
      (∑ e, ∑ z, contribution β γ z e J) / (n:ℂ)^2 := by
  rw [born,path_sum]
  simp only [cost,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => ?_
  rw [contribution,sample_prod]
  exact normalize hn _ (onPair rootSpin z e) _ (J e)

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
