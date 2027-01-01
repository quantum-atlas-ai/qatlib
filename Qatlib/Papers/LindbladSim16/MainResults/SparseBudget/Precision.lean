/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBudget.Time

@[expose] public section

/-!
# Logarithmic mesh and response precision at the inflated horizon
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBudget

open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank lists device precision factor)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.SparseProgram (steps)
open Qatlib.Papers.LindbladSim16.MainResults.Circuit (segments segments_pos)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance iterations slots)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
  (length scale accuracy budget area letters storage rejection)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m q l b h u r s : ℕ} {S τ t ε : ℝ}

/-- Inflation only adds its logarithm to the mesh scale. A
coarser polynomial bound suffices for all sparse parameters. -/
theorem length_bound (d n m : ℕ) (τ : ℝ) (he : 0 < ε) :
    length (horizon d n m τ) ε ≤ length τ ε + inflation d n m := by
  have hp : 0 < (inflation d n m:ℝ) := zero_lt_one.trans_le (inflation_one _ _ _)
  have hh : 0 < scale τ / accuracy ε :=
    div_pos (Ordinary.time_pos _) (Ordinary.precision_pos he)
  rw [length,length,horizon_scale,horizon,mul_div_assoc,Real.log_mul hp.ne' hh.ne']
  linarith only [Real.log_le_sub_one_of_pos hp]

private theorem ratio (d n m : ℕ) (τ : ℝ) (he : 0 < ε) :
    let a := budget (horizon d n m τ) (ε/2)
    ⌈τ/ε⌉₊ ≤ iterations a := by
  intro a
  let T := horizon d n m τ
  have ht : 1 ≤ T := horizon_one _ _ _ _
  have hp : 0 < T := zero_lt_one.trans_le ht
  have ha : 0 < a := (Ordinary.budget_bounds _ (half_pos he)).1
  have hu : a ≤ accuracy (ε/2)/T := by
    have h := (Ordinary.budget_bounds T (half_pos he)).2
    rw [scale,max_eq_right ht] at h
    exact h
  have hx : a*T ≤ ε := by
    have h := (le_div_iff₀ hp).mp hu
    rw [accuracy] at h
    linarith only [h,min_le_left (ε/2) (2:ℝ),he]
  have hi : 0 < (iterations a:ℝ) := by exact_mod_cast Truncation.iterations_pos a
  have hh := (div_le_iff₀ hi).mp (Truncation.iterations_bound ha)
  have hm : 1 ≤ (iterations a:ℝ)*a := by linarith only [hh]
  rw [Nat.ceil_le,div_le_iff₀ he]
  have hτ : τ ≤ T := (le_max_right _ _).trans (horizon_ge d n m τ)
  linarith only [hτ,mul_le_mul_of_nonneg_right hm hp.le,mul_le_mul_of_nonneg_left hx hi.le]

/-- The value precision is at most two address widths, a
polynomial allowance in m and the mesh depth. -/
theorem precision_bound (d n m : ℕ) (τ : ℝ) (he : 0 < ε) :
    precision n m τ ε ≤ 2*n+5+(m+1)+depth (budget (horizon d n m τ) (ε/2)) := by
  have hm : Nat.clog 2 (m+1) ≤ m+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold precision depth
  exact Nat.add_le_add (Nat.add_le_add_left hm _)
    (Nat.clog_mono_right _ (Nat.add_le_add_right (ratio d n m τ he) 1))

end Qatlib.Papers.LindbladSim16.MainResults.SparseBudget
