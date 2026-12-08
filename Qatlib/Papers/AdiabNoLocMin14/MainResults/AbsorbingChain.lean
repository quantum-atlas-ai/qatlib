/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Common row limits with a transient state

[JarretJordan2014], §4.1, Definition 1 asks that every initial vertex yield the same
limiting distribution. Without positivity of that distribution this condition can
hold in a reducible chain. A one-step transition to a fixed absorbing vertex displays
the distinction in Proposition 1. The strictly shifted connected Hamiltonians used
later in the paper admit a positive stationary law.
-/

@[expose] public section

namespace Qatlib.Papers.AdiabNoLocMin14.MainResults

/-- Both states jump with probability one to state zero. -/
def absorbingKernel : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]

/-- The two rows are probability distributions on the states. -/
theorem absorbing_kernel_stochastic (i : Fin 2) :
    (∀ j, 0 ≤ absorbingKernel i j) ∧ ∑ j, absorbingKernel i j = 1 := by
  constructor
  · intro j; fin_cases i <;> fin_cases j <;> norm_num [absorbingKernel]
  · fin_cases i <;> norm_num [absorbingKernel, Fin.sum_univ_two]

private theorem absorbing_pow_succ (n : ℕ) : absorbingKernel ^ (n + 1) = absorbingKernel := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [absorbingKernel, Matrix.mul_apply, Fin.sum_univ_two]

/-- The powers have the same limiting law from every starting vertex, as in Eq. (15),
although the transient vertex is inaccessible from the absorbing one. -/
theorem common_limit_without_irreducibility :
    (∀ i j : Fin 2, Filter.Tendsto (fun n : ℕ => (absorbingKernel ^ n) i j)
      Filter.atTop (nhds (if j = 0 then 1 else 0))) ∧
    ¬ (∀ i j : Fin 2, ∃ n : ℕ, 0 < (absorbingKernel ^ n) i j) := by
  constructor
  · intro i j
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [absorbing_pow_succ]
    fin_cases i <;> fin_cases j <;> norm_num [absorbingKernel]
  · intro h
    obtain ⟨n, hn⟩ := h 0 1
    cases n with
    | zero => norm_num [Matrix.one_apply] at hn
    | succ k => rw [absorbing_pow_succ] at hn; norm_num [absorbingKernel] at hn

end Qatlib.Papers.AdiabNoLocMin14.MainResults
