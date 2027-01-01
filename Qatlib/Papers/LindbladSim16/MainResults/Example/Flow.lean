/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Example.Kraus
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Exact damping semigroup for the two rows of Section 2.1

The coherence modes decay at half the population rate. The formula holds
on the whole operator algebra, including both off-diagonal matrix units.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Example

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {δ t : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Reset

/-- Probability of decay from the excited state at time t. -/
def decay (t : ℝ) : ℝ := 1 - Real.exp (-t)

theorem decay_pos (h : 0 < t) : 0 < decay t :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h))

theorem decay_nonneg (h : 0 ≤ t) : 0 ≤ decay t :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h))

theorem decay_lt (t : ℝ) : decay t < 1 := sub_lt_self _ (Real.exp_pos _)

theorem amplitude (t : ℝ) : Real.sqrt (1-decay t) = Real.exp (-t/2) := by
  rw [decay,sub_sub_cancel,Real.sqrt_eq_rpow,←Real.exp_mul]
  ring_nf

theorem entry_action (h : 0 ≤ δ) (h' : δ ≤ 1) (X : Operator 2) :
    Euler.gain (channel δ).op X =
      !![X 0 0 + (δ:ℂ)*X 1 1, (Real.sqrt (1-δ):ℂ)*X 0 1;
        (Real.sqrt (1-δ):ℂ)*X 1 0, (1-(δ:ℂ))*X 1 1] := by
  rw [Euler.gain_apply,Fin.sum_univ_two,first,second]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two] <;> simp <;>
    first | ring1 | linear_combination (X 1 1)*(lost_sq h) | linear_combination (X 1 1)*(retained_sq h')

private theorem coherence (i j : Fin 2) (hne : i ≠ j) (t : ℝ) :
    lindbladSemigroup damping t (single i j 1) =
      (Real.exp (-t/2):ℂ) • (single i j 1) := by
  have he : lindbladApply damping (single i j 1) =
      (-1/2:ℂ) • (single i j 1) := by
    rw [damping_apply]
    ext x y
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals fin_cases x <;> fin_cases y <;>
      norm_num [lower,Matrix.mul_apply,Fin.sum_univ_two]
  have h := lindbladSemigroup_eigenmode _ _ _ he t
  rw [show (t:ℂ)*(-1/2) = ((-t/2:ℝ):ℂ) by push_cast; ring,←Complex.ofReal_exp] at h
  exact h

/-- The source channel equals the continuous evolution at the stated
time parameter for every input matrix. -/
theorem flow (h : 0 ≤ t) (X : Operator 2) :
    Euler.gain (channel (decay t)).op X = lindbladSemigroup damping t X := by
  have h₀ := lindbladSemigroup_eigenmode _ _ _ ground t
  rw [mul_zero,Complex.exp_zero,one_smul] at h₀
  have he : X = X 0 0 • blank 0 + X 0 1 • single 0 1 1 +
      X 1 0 • single 1 0 1 + X 1 1 • blank 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blank]
  rw [entry_action (decay_nonneg h) (decay_lt t).le,amplitude]
  change _ = lindbladSemigroupMap damping t h X
  conv_rhs =>
    rw [he,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  change _ = X 0 0 • lindbladSemigroup damping t (blank 0) +
    X 0 1 • lindbladSemigroup damping t (single 0 1 1) +
    X 1 0 • lindbladSemigroup damping t (single 1 0 1) +
    X 1 1 • lindbladSemigroup damping t (blank 1)
  rw [h₀,coherence 0 1 (by decide),coherence 1 0 (by decide),population h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blank,decay] <;> ring

end Qatlib.Papers.LindbladSim16.MainResults.Example
