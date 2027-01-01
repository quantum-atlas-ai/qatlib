/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AnnularMean
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SecondError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A bounded-error logarithmic law at the marginal dimensions

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ}


open Real
variable {p : ℕ} {z : ℝ}

/-- An explicit additive constant, independent of side length. -/
def marginalBudget (d p : ℕ) :=
  2 * budget d + logBudget d p + logCoefficient d p * Real.log (16 * ((d:ℝ)+1))

/-- The radial coefficient is nonnegative in every dimension. -/
theorem logCoefficient_nonneg (d p : ℕ) : 0 ≤ logCoefficient d p :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ballFactor_pos p).le)
    (pow_nonneg radial_range.1 _)

/-- Transfer a finite grid estimate to the logarithm of the original
side length, with a bounded error independent of the selected dyadic index. -/
theorem log_transfer [NeZero d] (hd : d = 2*p) (hn : 16*(d+1) ≤ n)
    (hk : 2^j ≤ n) (hu : n ≤ cutoff d j)
    (hm : |z - (∫ u : Torus d, smooth j u ^ p ∂angular d)| ≤ 2 * budget d) :
    |z - logCoefficient d p * Real.log n| ≤ marginalBudget d p := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : (n:ℝ) ≤ 4*((d:ℝ)+1) * 2^j := by unfold cutoff at hu;exact_mod_cast hu
  have hl : 16*((d:ℝ)+1) ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 4 ≤ (2:ℝ)^j := by
    by_contra! h
    linarith [mul_lt_mul_of_pos_left h (by positivity : (0:ℝ) < 4*((d:ℝ)+1))]
  have hz : (2:ℝ)^j ≤ (n:ℝ) := by exact_mod_cast hk
  have ha : 0 < (2:ℝ)^j / 4 := by positivity
  have hL : |Real.log ((2:ℝ)^j / 4) - Real.log n| ≤ Real.log (16*((d:ℝ)+1)) := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      (Real.log_le_log ha (by linarith))),← Real.log_div hn'.ne' ha.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ ha]
    linarith
  have h := mul_le_mul_of_nonneg_left hL (logCoefficient_nonneg d p)
  rw [← abs_of_nonneg (logCoefficient_nonneg d p),← abs_mul,
    abs_of_nonneg (logCoefficient_nonneg d p),mul_sub] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨h₃,h₄⟩ := abs_le.mp (annular_mean hd hp)
  obtain ⟨h₅,h₆⟩ := abs_le.mp hm
  unfold marginalBudget
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The exact angular factor at dimension two. -/
theorem coefficient_two : logCoefficient 2 1 = (2 * π)⁻¹ := by
  unfold logCoefficient ballFactor radialFactor
  have := Real.pi_pos
  norm_num
  field_simp
  ring

/-- The exact angular factor at dimension four. -/
theorem coefficient_four : logCoefficient 4 2 = (8 * π^2)⁻¹ := by
  unfold logCoefficient ballFactor radialFactor
  have := Real.pi_pos
  norm_num [Nat.factorial]
  field_simp
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
