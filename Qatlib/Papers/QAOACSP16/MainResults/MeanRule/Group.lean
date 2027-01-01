/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.StrictCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Applying paired sums to the actual mean-centered choice

The assignment is held fixed for the moment. The only averaging is
over independently sampled predicate tables. The gain and its
cross-moment proxy are separate quantities.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.MeanRule

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (j : V) (r x b : V → Bool)

/-- Centered derivative contributed by one sampled table. -/
def centered (i : Fin F.m) (t : P) := deviation (F.pred i t) j x

/-- Cross moment proxy over active labels, conditional on the partition
and frozen assignment. -/
def proxy :=
  Smooth.pairing (fun _ => F.law) (gradient F j x) (centered F j x) (active F.scope r j)

/-- Actual expected marked contribution for the printed sign. -/
def response := F.instanceLaw.expect (Centered.term F r x b j)

/-- Averaging the frozen bits gives the sum of the per-table thresholds. -/
theorem add_centers (ω : Fin F.m → P) :
    Centered.threshold F r j ω =
      ∑ i ∈ active F.scope r j, center (F.pred i (ω i)) j := by
  unfold Centered.threshold Greedy.response subtotal gradient center
  simp only [← Partition.normalized]
  exact Avg.collect _ _ (fun i => Greedy.slope (F.pred i (ω i)) j)

/-- The exact centered sum inside (6.9). -/
theorem add_deviations (ω : Fin F.m → P) :
    Centered.delta F r x j ω = subtotal (centered F j x) (active F.scope r j) ω := by
  rw [Centered.delta,add_centers]
  simp only [Greedy.response,gradient,subtotal,centered,deviation,Finset.sum_sub_distrib]

/-- Equation (6.10) with its correlation written as a paired sum. -/
theorem score_eq :
    response F j r x b = Smooth.score (fun _ => F.law) (gradient F j x)
      (centered F j x) (active F.scope r j) (Smooth.sign (b j)) := by
  unfold response Smooth.score
  refine congrArg F.instanceLaw.expect (funext fun ω => ?_)
  unfold Centered.term
  cases hr : r j
  · simp [Greedy.response,subtotal,Partition.empty F.scope j hr]
  · rw [Centered.output,ite_eq_left hr,add_deviations,mul_comm]
    rfl

variable (ht : F.Typical)
include ht

/-- At each fixed assignment the derivative has zero mean over input draws. -/
theorem gradient_zero (i : Fin F.m) : F.law.expect (gradient F j x i) = 0 :=
  slope_centered j F.law (F.pred i) (ht i) x

/-- Centering over frozen bits preserves the zero mean over input draws. -/
theorem centered_zero (i : Fin F.m) : F.law.expect (centered F j x i) = 0 := by
  have hc : F.law.expect (fun t => center (F.pred i t) j) = 0 := by
    simp only [center,← Partition.normalized]
    rw [Avg.swap F.law uniformCube (fun t y => Greedy.slope (F.pred i t) j y)]
    simp only [slope_centered j F.law (F.pred i) (ht i),Avg.constant]
  unfold centered deviation
  rw [Avg.sub,hc,slope_centered j F.law (F.pred i) (ht i),sub_zero]

variable (hb : ∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1)
include hb

/-- Every frozen assignment gives a nonnegative average over predicate draws. -/
theorem response_nonnegative : 0 ≤ response F j r x b := by
  rw [score_eq]
  exact Smooth.nonnegative _ _ _ _ (gradient_zero F j x ht)
    (fun i t => aligned (F.pred i t) j (hb i t) x) _

/-- Large-degree comparison against the cross moment, before averaging
anything about the masks or the frozen assignment. -/
theorem response_affine {H a : ℝ} (hs : ((active F.scope r j).card:ℝ) ≤ H^2)
    (ha : 0 < a) (hu : a ≤ 1) (hH : Smooth.cutoff (a^2) ≤ H) :
    Smooth.margin (a^2)*H * (proxy F j r x - a*H^2) ≤ H^2 * response F j r x b := by
  rw [score_eq]
  exact Smooth.affine _ _ _ _ (gradient_zero F j x ht) (centered_zero F j x ht)
    (fun i t => (half (F.pred i t) j (hb i t) x).trans (by norm_num))
    (fun i t => bounded (F.pred i t) j (hb i t) x)
    (fun i t => aligned (F.pred i t) j (hb i t) x) hs ha hu hH _

end Qatlib.Papers.QAOACSP16.MainResults.MeanRule
