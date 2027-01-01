/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Lower
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual logarithmic decay rate is the action in Eqs. (26a) and (26b)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}

/-- The true minimum in the symmetric sector has exactly the printed
coefficient of n in its negative logarithm, for every fixed integer q at least three. -/
theorem log_rate (hw : Wells q s θ φ) (hq : 3 ≤ q) :
    Tendsto (fun n : ℕ => -log (symGap q n)/n) atTop (𝓝 (instantonAction q s θ φ)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    filter_upwards [eventually_ge_atTop 3,upper_gap hw hq hb'] with n hn he
    have hh := log_le_log (symmetric_positive hq hn) he
    rw [log_exp] at hh
    exact hb.trans_le ((le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr (by linarith only [hh]))
  intro b hb
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  filter_upwards [eventually_ge_atTop 3,lower_gap hw hq ha] with n hn he
  have hh := log_le_log (exp_pos _) he
  rw [log_exp] at hh
  exact lt_of_le_of_lt ((div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
    (by linarith only [hh])) ha'

/-- Existence form with every scalar hypothesis discharged and with a strictly
positive coefficient. No numerical fit is an input. -/
theorem cubic_rate (hq : 3 ≤ q) :
    ∃ s θ φ, Wells q s θ φ ∧ 0 < instantonAction q s θ φ ∧
      Tendsto (fun n : ℕ => -log (symGap q n)/n) atTop (𝓝 (instantonAction q s θ φ)) := by
  obtain ⟨s,θ,φ,hw,hp⟩ := Triple.action hq
  exact ⟨s,θ,φ,hw,hp,log_rate hw hq⟩

/-- The rounded switching parameter in Figure 2 and the coefficient calculated
at those same two wells describe the logarithmic limit of the q=3 gaps. -/
theorem three_rate :
    ∃ s ∈ Set.Ioo (8681/20000:ℝ) (4341/10000), ∃ θ φ, Wells 3 s θ φ ∧
      Tendsto (fun n : ℕ => -log (symGap 3 n)/n) atTop (𝓝 (instantonAction 3 s θ φ)) := by
  obtain ⟨s,hs,θ,φ,hw⟩ := figure_two
  exact ⟨s,hs,θ,φ,hw,log_rate hw le_rfl⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
