/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Performance.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A positive instance-averaged gain for the full objective

A lower bound on the average selected second moment suffices.
The lower threshold for D is independent of the number of clauses,
the scopes and the distributions. A single explicit mixer angle
works simultaneously for all these choices.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Selection

open PredicateFour.CSPModel PredicateFour.CSPFamily Readout Estimate Filter
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The uniform gain coefficient after absorbing the quadratic error. -/
def rate (k : ℕ) (v : ℝ) := gain k * v / 2

/-- A positive variance floor gives a positive gain coefficient. -/
theorem rate_pos (k : ℕ) {v : ℝ} (hv : 0 < v) : 0 < rate k v :=
  half_pos (mul_pos (gain_pos k) hv)

/-- The degree required for the second moment to dominate the
quadratic error can be chosen uniformly over the ensemble. -/
theorem eventually_large (k : ℕ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ D : ℕ in atTop, 0 < D ∧ slack k ≤ rate k v * Real.sqrt D := by
  have ht : Tendsto (fun D : ℕ => Real.sqrt D) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop (slack k / rate k v))]
    with D hd hs
  exact ⟨hd,(div_le_iff₀' (rate_pos k hv)).mp hs⟩

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} (T : Selection F) {k D : ℕ} {v : ℝ}

/-- Change from the instance-dependent centered improvement to the
expected total score and the family baseline. -/
theorem average_advantage (β γ : ℝ) :
    F.instanceLaw.expect (T.advantage β γ) =
      F.instanceLaw.expect (T.output β γ) - F.muFamily * F.m := by
  rw [CSPFamily.muFamily_eq_expect]
  change _ = _ - F.instanceLaw.expect (fun ω => mu (F.instance ω)) * F.m
  simp only [FinDist.expect,advantage,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]

variable (ht : F.Typical) (hb : F.BooleanValues) (hw : F.BoundedArity k)
variable (hd : F.BoundedDegree (D+1)) (hD : 0 < D)
variable (hm : v * F.m ≤ T.mass) (hs : slack k ≤ rate k v * Real.sqrt D)
include ht hb hw hd hD hm hs

/-- Lower bound for the instance-averaged improvement over the
realized baseline. -/
theorem average_gain :
    rate k v * F.m / Real.sqrt D ≤
      F.instanceLaw.expect (T.advantage (angle k) (phaseAngle D)) := by
  have hq : slack k / D ≤ rate k v / Real.sqrt D := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)).trans_eq
      (by rw [mul_assoc,← sq,Real.sq_sqrt (by positivity)])
  refine le_trans ?_ (T.total_floor ht hb hw hd hD)
  calc
    _ = gain k * (v * F.m) / Real.sqrt D - F.m * (rate k v / Real.sqrt D) := by
      unfold rate
      ring
    _ ≤ _ := sub_le_sub
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (gain_pos k).le) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))

/-- Eq. (4.31) with an explicit finite positive coefficient and
degree condition, using the complete measured cost. -/
theorem expected_score :
    F.muFamily * F.m + rate k v * F.m / Real.sqrt D ≤
      F.instanceLaw.expect (T.output (angle k) (phaseAngle D)) := by
  have h := T.average_gain ht hb hw hd hD hm hs
  rw [average_advantage] at h
  linarith

end Qatlib.Papers.QAOACSP16.MainResults.Selection
