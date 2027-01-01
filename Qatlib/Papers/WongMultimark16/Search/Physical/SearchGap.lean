/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.BinaryProbability
public import Qatlib.Papers.WongMultimark16.Search.Physical.Scales
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Discriminant and overlap for search with k accepted vertices

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n k : ℕ} {γ t : ℝ}

/-- Physical gap in the two-dimensional sector. -/
def gap (n k : ℕ) (γ : ℝ) := Real.sqrt ((1-(n:ℝ)*γ)^2 + 4*k*γ)

/-- The exact coupling is the square root of the accepted fraction. -/
theorem overlap_sq (n k : ℕ) : lastCoupling n k ^ 2 = (k:ℝ)/n := by
  rw [lastCoupling,mul_pow,Real.sq_sqrt (by positivity),rho_sq,mul_one_div]

/-- The input must have a nonzero component in each color for a
two-direction statement. -/
theorem overlap_range (hk : 0 < k) (hc : k < n) :
    0 < lastCoupling n k ∧ lastCoupling n k < 1 := by
  have hn := hk.trans hc
  have hp : 0 < lastCoupling n k := mul_pos (by positivity) (rho_pos hn)
  refine ⟨hp,(sq_lt_sq₀ hp.le zero_le_one).mp ?_⟩
  rw [overlap_sq,one_pow]
  exact (div_lt_one (by positivity)).mpr (by exact_mod_cast hc)

/-- Critical-rate specialization of the spectral gap. -/
theorem gap_critical (hn : 0 < n) (k : ℕ) :
    gap n k (1/n) = 2*lastCoupling n k := by
  have hc : 0 ≤ lastCoupling n k := mul_nonneg (Real.sqrt_nonneg _) (rho_pos hn).le
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0),
    mul_pow,overlap_sq]
  ring

/-- Convert the coefficient of the marked-superposition coupling to kγ. -/
theorem scaled_overlap (hn : 0 < n) (k : ℕ) (γ : ℝ) :
    (n:ℝ)*γ*lastCoupling n k^2 = k*γ := by
  rw [overlap_sq]
  field_simp

/-- The eigenphase expression has the exact discriminant of the paper. -/
theorem gap_frequency (hn : 0 < n) (k : ℕ) (hg : 0 < γ) :
    gap n k γ = 2*frequency (n*γ) (lastCoupling n k) := by
  have hb : 0 < (n:ℝ)*γ := by positivity
  have hr : 0 ≤ frequency (n*γ) (lastCoupling n k) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),mul_pow,frequency_sq hb,scaled_overlap hn]
  unfold bias
  ring

/-- Closed formula independent of which vertices are marked. -/
def curve (n k : ℕ) (γ t : ℝ) :=
  (k:ℝ)/n + (1-(k:ℝ)/n) * (4*k*γ/(gap n k γ)^2) * Real.sin (gap n k γ/2*t)^2

/-- Convert the generic exact formula to the observable parameters. -/
theorem curve_eq (hn : 0 < n) (k : ℕ) (hg : 0 < γ) (t : ℝ) :
    binaryProbability (n*γ) (lastCoupling n k) t = curve n k γ t := by
  rw [curve,gap_frequency hn k hg,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    binaryProbability,contrast,scaled_overlap hn,overlap_sq,mul_pow]
  rw [show ∀ r : ℝ, 4*(k:ℝ)*γ/(2^2*r) = k*γ/r from fun r => by
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring]

end Qatlib.Papers.WongMultimark16.Search.Physical
