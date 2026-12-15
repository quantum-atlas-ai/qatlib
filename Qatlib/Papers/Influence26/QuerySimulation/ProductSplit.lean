/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.Influence26.QuerySimulation.DecisionTree
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.DistributionAA.CubeProductPoincare
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Product expectations conditional on a queried bit

Fixing one coordinate gives a mixture of two smaller product cubes with weights one minus the bias and the bias.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.BiasedSimulation
open Qatlib.Concepts.ProbabilityCore.DistributionAA
open Qatlib.Papers.Influence26.UniformSimulation
open scoped BigOperators
noncomputable section

/-- Splitting off a coordinate multiplies the two conditional expectations by their Bernoulli weights. -/
private theorem expect_insert_split {n : ℕ} (p : ℝ) (i : Fin (n+1))
    (F : (Fin (n+1) → Bool) → ℝ) :
    cubeExpect (n+1) (muWeight p (n+1)) F =
      (1-p)*cubeExpect n (muWeight p n) (fun x => F (i.insertNth false x)) +
      p*cubeExpect n (muWeight p n) (fun x => F (i.insertNth true x)) := by
  classical
  have hw (b : Bool) (x : Fin n → Bool) :
      muWeight p (n+1) (i.insertNth b x) = (if b then p else 1-p)*muWeight p n x := by
    unfold muWeight
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have he := Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (n+1) => Bool) i)
    (fun x => muWeight p (n+1) x * F x)
  rw [cubeExpect, ← he, Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ x, muWeight p (n+1) (i.insertNth true x) * F (i.insertNth true x)) +
    (∑ x, muWeight p (n+1) (i.insertNth false x) * F (i.insertNth false x)) = _
  simp_rw [hw]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold cubeExpect
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Averaging a function equals the Bernoulli-weighted average of its two pinned versions,
each evaluated on the original full product cube. -/
theorem product_expect_pin_split {n : ℕ} (p : ℝ) (i : Fin n) (F : (Fin n → Bool) → ℝ) :
    cubeExpect n (muWeight p n) F =
      (1-p)*cubeExpect n (muWeight p n) (fun x => F (pin i false x)) +
      p*cubeExpect n (muWeight p n) (fun x => F (pin i true x)) := by
  classical
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have pin_update (b : Bool) (x : Fin (n+1) → Bool) : pin i b x = Function.update x i b := by
      funext j
      by_cases e : j=i
      · subst j; simp [pin]
      · simp [pin,e]
    have collapse (b : Bool) : cubeExpect (n+1) (muWeight p (n+1)) (fun x => F (pin i b x)) =
        cubeExpect n (muWeight p n) (fun x => F (i.insertNth b x)) := by
      rw [expect_insert_split p i]
      simp only [pin_update, Fin.update_insertNth]
      ring
    rw [collapse, collapse]
    exact expect_insert_split p i F

end
end Qatlib.Papers.Influence26.BiasedSimulation
