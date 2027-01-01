/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Localization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A bounded secant representation of the finite energy correction
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}

/-- The finite-shift divided difference, extended by zero on the diagonal. -/
def slope (s a u : ℝ) := (shift s u-shift s a)/(u-a)

/-- Exact signed increment, including at a coincident pair. -/
theorem slope_eq (s a u : ℝ) : slope s a u*(u-a) = shift s u-shift s a := by
  by_cases he : u = a
  · simp [he]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr he)

/-- Uniform secant slope estimate off the terminal point. -/
theorem slope_bound (hs : s ∈ Set.Ico (0:ℝ) 1) (a u : ℝ) : |slope s a u| ≤ 2/(1-s) := by
  by_cases he : u = a
  · have hp := sub_pos.mpr hs.2
    rw [slope,he,sub_self,zero_div,abs_zero]
    positivity
  rw [slope,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))]
  exact shift_lip hs _ _

/-- Secants with arbitrarily moving arguments stay bounded for a
strictly preterminal limiting parameter. -/
theorem Setup.secants (g : Setup U S X) (hs : Tendsto S U (𝓝 s)) (ht : s < 1)
    (A B : ℕ → ℝ) : Limited U (fun n => slope (S n) (A n) (B n)) := by
  apply ((fixed U 2).div (tendsto_const_nhds.sub hs) (sub_pos.mpr ht)).le
  exact g.times.mono fun _ hh => slope_bound hh _ _

/-- The exact order-one shift between compared layers is negligible on
the chosen energy scale if their relative displacement is negligible. -/
theorem Setup.shift_zero (g : Setup U S X) (hs : Tendsto S U (𝓝 s)) (ht : s < 1)
    (he : Tendsto (fun n => (B n-A n)/D n) U (𝓝 0)) :
    Tendsto (fun n => (shift (S n) (B n)-shift (S n) (A n))/D n) U (𝓝 0) := by
  apply ((g.secants hs ht A B).vanish he).congr'
  exact Eventually.of_forall fun _ => by dsimp only;rw [← mul_div_assoc,slope_eq]

/-- Exact decomposition in the scaled energy coordinate. -/
theorem scaled_energy (n : ℕ) (hd : 0 < d) (s a u : ℝ) :
    (expanded n s u-expanded n s a)/d =
      N n*(valley s u-valley s a)/d+slope s a u*(scaled n d a u*relative n d) := by
  rw [displacement hd,← mul_div_assoc,slope_eq,expanded,expanded]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
