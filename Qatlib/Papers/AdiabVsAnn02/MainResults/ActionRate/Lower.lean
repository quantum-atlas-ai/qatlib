/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Poincare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The logarithmically sharp lower bound along the closed physical interpolation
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

/-- Every exponential with rate strictly above the instanton action
is eventually a uniform lower bound, in unscaled physical units. -/
theorem lower_path (hw : Wells q t θ φ) (hq : 3 ≤ q) (hε : instantonAction q t θ φ < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1, exp (-(n*ε)) ≤ symGapAt q n s := by
  obtain ⟨r,hr,hr'⟩ := exists_between hε
  filter_upwards [eventually_ge_atTop 4,uniform_flux hw hq hr,absorb le_rfl tendsto_const_nhds hr' 4 4]
    with n hn hc ha
  have hl : Set.Ico (0:ℝ) 1 ⊆ {s | exp (-(n*ε)) ≤ symGapAt q n s} := by
    intro s hs
    have hh := poincare hn hq hs (exp_pos (n*r)).le (fun x hx => hc s x hx)
    have hp := symmetric_positive_at hq (by omega : 3 ≤ n) hs.2.le
    change exp (-(n*ε)) ≤ _
    rw [exp_neg,inv_le_iff_one_le_mul₀' (exp_pos _)]
    exact hh.trans (mul_le_mul_of_nonneg_right ha hp.le)
  have hh := closure_minimal hl (isClosed_le continuous_const (symmetric_continuous q n))
  rw [closure_Ico zero_ne_one] at hh
  exact fun _ hs => hh hs

/-- The physical minimum over all interpolation times cannot decay faster
than the action exponent. -/
theorem lower_gap (hw : Wells q t θ φ) (hq : 3 ≤ q) (hε : instantonAction q t θ φ < ε) :
    ∀ᶠ n : ℕ in atTop, exp (-(n*ε)) ≤ symGap q n := by
  filter_upwards [lower_path hw hq hε] with n h
  obtain ⟨s,hs,he⟩ := symmetric_attains q n
  exact (h s hs).trans_eq he

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
