/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SegmentLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single legal list with two distinct subsequential success parameters

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Filter Topology
variable {D m q n : ℕ} {t C a : ℝ}


namespace SegmentParameter

/-- Even lengths simulate time one and odd lengths simulate half a unit. -/
def alternating (r : ℕ) : ℝ := (if r%2 = 0 then 1 else 1/2) / (r : ℝ)

/-- The step sizes satisfy even the pointwise bound with constant one. -/
theorem inverse (r : ℕ) : 0 ≤ alternating r ∧ alternating r ≤ 1/(r : ℝ) := by
  rw [alternating]
  constructor
  · split <;> positivity
  · exact div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg _)

/-- For a constant total time, specialize the general limit to the physical scalar list. -/
theorem scalar_limit {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => parameter scalarLists n (s/n)) atTop (𝓝 (Real.exp (-(2*s)))) := by
  have h : Tendsto (fun n : ℕ => n * (s/n)) atTop (𝓝 s) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).symm
  simpa only [scalar_scale,mul_one] using
    converges scalarLists (fun n => div_nonneg hs (Nat.cast_nonneg n)) h

private theorem subsequence (k : ℕ) : Tendsto (fun n : ℕ => 2*n+k) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with n hn
  omega

/-- Limit at the even lengths. -/
theorem even :
    Tendsto (fun n => parameter scalarLists (2*n) (alternating (2*n))) atTop
      (𝓝 (Real.exp (-2))) := by
  have h := (scalar_limit zero_le_one).comp (subsequence 0)
  simpa [Function.comp_def,alternating] using h

/-- Limit at the odd lengths. -/
theorem odd :
    Tendsto (fun n => parameter scalarLists (2*n+1) (alternating (2*n+1))) atTop
      (𝓝 (Real.exp (-1))) := by
  have h := (scalar_limit (show (0:ℝ) ≤ 1/2 by norm_num)).comp (subsequence 1)
  have he (n : ℕ) : (2*n+1)%2 ≠ 0 := by omega
  norm_num [Function.comp_def,alternating,he] at h ⊢
  exact h

/-- The bound on individual steps at the start of Section 4.3 does not force convergence. -/
theorem no_limit (a : ℝ) :
    ¬ Tendsto (fun n => parameter scalarLists n (alternating n)) atTop (𝓝 a) := by
  intro h
  have hh : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    simpa only [Nat.add_zero] using subsequence 0
  have h₁ := tendsto_nhds_unique (h.comp hh) even
  have h₂ := tendsto_nhds_unique (h.comp (subsequence 1)) odd
  have he := Real.exp_injective (h₁.symm.trans h₂)
  norm_num at he

end SegmentParameter

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
