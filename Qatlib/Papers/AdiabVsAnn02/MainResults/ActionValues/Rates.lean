/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Reported
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.AllRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical logarithmic rates from the scalar equation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

open Filter Triple ActionRate Detuning
open scoped Topology

/-- Both choices of the physical Hilbert space have this limiting
negative logarithm per site at their true path minima. -/
def Rate (q : ℕ) (S : ℝ) :=
  Tendsto (fun n : ℕ => -log (symGap q n)/n) atTop (𝓝 S) ∧
  Tendsto (fun n : ℕ => -log (allGap q n)/n) atTop (𝓝 S)

/-- An exact algebraic and logarithmic expression for the exponential
rate. The coefficient is independent of the choice of coexistence angles. -/
theorem exact_rate {q : ℕ} (hq : 3 ≤ q) :
    ∃ d, 0 < d ∧ equation (epsilon q) d = 0 ∧
      (∀ s θ φ, Wells q s θ φ → instantonAction q s θ φ = exactValue (epsilon q) d) ∧
      Rate q (exactValue (epsilon q) d) := by
  obtain ⟨d,⟨hd,he⟩,_⟩ := positive_root hq
  obtain ⟨s,θ,φ,hw,_⟩ := Triple.action hq
  refine ⟨d,hd,he,fun _ _ _ h => exact_value hq h hd he,?_⟩
  rw [← exact_value hq hw hd he]
  exact ⟨log_rate hw hq,full_minimum_rate hw hq⟩

/-- All three numerical intervals hold for both logarithmic rates.
No unknown switching times, angles or energies occur in the statement. -/
theorem numerical_rates :
    (∃ x ∈ Set.Ioo (0.20154645:ℝ) 0.201546451, Rate 3 x) ∧
    (∃ y ∈ Set.Ioo (0.494610797:ℝ) 0.494610798, Rate 5 y) ∧
    (∃ z ∈ Set.Ioo (0.700881579:ℝ) 0.70088158, Rate 7 z) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨_,_,_,h,_⟩ := Triple.action (show 3 ≤ (3:ℕ) by decide)
    exact ⟨_,action3 h,log_rate h (by decide),full_minimum_rate h (by decide)⟩
  · obtain ⟨_,_,_,h,_⟩ := Triple.action (show 3 ≤ (5:ℕ) by decide)
    exact ⟨_,action5 h,log_rate h (by decide),full_minimum_rate h (by decide)⟩
  · obtain ⟨_,_,_,h,_⟩ := Triple.action (show 3 ≤ (7:ℕ) by decide)
    exact ⟨_,action7 h,log_rate h (by decide),full_minimum_rate h (by decide)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
