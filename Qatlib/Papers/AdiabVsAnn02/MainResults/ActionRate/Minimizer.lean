/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All finite gap minimizers converge to the unique scalar transition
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

variable {r : ℝ}

private theorem close_open (hw : Wells q t θ φ) (hq : 3 ≤ q) (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Ico (0:ℝ) 1,
      exp (-(n*r)) ≤ symGapAt q n s ∨ dist s t ≤ δ := by
  apply all_limits
  intro U hU
  apply all_choices
  intro S
  apply Ultrafilter.eventually_imp.mpr
  intro hs
  rcases U.em (fun n => symGapAt q n (S n) < exp (-(n*r))) with hg|hg
  · have he := Metric.tendsto_nhds.mp (narrow hw hq hU hr hs hg) δ hδ
    exact he.mono fun _ h => Or.inr h.le
  exact hg.mono fun _ h => Or.inl (le_of_not_gt h)

/-- Outside any fixed neighborhood of the switch no fixed positive
exponential gap rate is possible, uniformly on the closed path. -/
theorem away (hw : Wells q t θ φ) (hq : 3 ≤ q) (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1, δ ≤ dist s t →
      exp (-(n*r)) ≤ symGapAt q n s := by
  filter_upwards [close_open hw hq hr (half_pos hδ)] with n h
  have hs : Set.Ico (0:ℝ) 1 ⊆
      {s | exp (-(n*r)) ≤ symGapAt q n s} ∪ {s | dist s t ≤ δ/2} := fun s h₁ => h s h₁
  have hh := closure_minimal hs ((isClosed_le continuous_const (symmetric_continuous q n)).union
    (isClosed_le (continuous_id.dist continuous_const) continuous_const))
  rw [closure_Ico zero_ne_one] at hh
  intro s h₁ h₂
  exact (hh h₁).resolve_right ((half_lt_self hδ).trans_le h₂).not_ge

/-- Location of any sequence of times attaining the actual minimum.
Equality of a finite minimizing time and the scalar transition is not assumed. -/
theorem minimizer_limit (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hs : ∀ᶠ n in atTop, S n ∈ Set.Icc (0:ℝ) 1 ∧ symGapAt q n (S n) = symGap q n) :
    Tendsto S atTop (𝓝 t) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hp := hw.action_pos
  have hu := upper_gap hw hq (half_lt_self hp)
  have hl := away hw hq (half_pos (half_pos hp)) hδ
  filter_upwards [hs,hu,hl,eventually_ge_atTop 1] with n h hh he hn
  by_contra! hb
  have hg := (he _ h.1 hb).trans_eq h.2
  have ht := exp_le_exp.mp (hg.trans hh)
  linarith only [ht,mul_pos (by positivity : (0:ℝ) < n) hp]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
