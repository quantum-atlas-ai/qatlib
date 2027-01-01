/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Expansion
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Precision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Meaning of the two asymptotic truncations in Figure 7

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

open Asymptotics BasisChange Filter
open scoped Topology

/-- In the matrix with the scalar factor removed, the first neglected
terms are little-o of one over the square root of n. -/
theorem little (i j : Fin 4) :
    (fun n : ℕ => full n i j - retained n i j) =o[atTop]
      (fun n : ℕ => 1 / Real.sqrt n) := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with n hn h
    exact False.elim ((show 1/Real.sqrt n ≠ 0 by positivity) h))]
  have he : Tendsto (fun n : ℕ => 512/Real.sqrt n) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [eventually_ge_atTop 16] with n hn
  have h : 16 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  rw [Real.norm_eq_abs,one_div,div_inv_eq_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (raw_bound h i j) (Real.sqrt_nonneg _)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hp.le]

/-- Over the full search time, the entrywise perturbation relative to the
expanded Hamiltonian has vanishing integrated size. -/
theorem integrated (i j : Fin 4) :
    Tendsto (fun n : ℕ => clock n *
      |changed (gammaC n) n i j - HprimeLead (gammaC n) n i j|) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => (256*Real.pi) / Real.sqrt n) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold clock; positivity) _ he
  filter_upwards [eventually_ge_atTop 16] with n hn
  have h : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hc := mul_le_mul_of_nonneg_left (count_scale (n:=n) (by omega)).2
    (by positivity : 0 ≤ Real.pi/2)
  refine (mul_le_mul hc (critical_bound h i j) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

/-- The exact rotated block is not obtained by treating r as fully isolated.
Only the leading matrix has that property. -/
theorem isolation (hn : 6 ≤ n) (hγ : γ ≠ 0) :
    changed γ n 1 3 ≠ 0 ∧ HprimeLead γ n 1 3 = 0 ∧
      (leadingFour γ n).mulVec ![0,1,0,0] = Er γ n • ![0,1,0,0] := by
  refine ⟨?_,rfl,?_⟩
  · rw [changed_eq hn]
    change -γ * full n 1 3 - 0 ≠ 0
    rw [sub_zero]
    exact mul_ne_zero (neg_ne_zero.mpr hγ) (not_decoupled hn)
  funext i
  fin_cases i <;> simp [leadingFour,Er,mulVec,dotProduct,Fin.sum_univ_four]

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
