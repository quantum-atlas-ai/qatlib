/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.Word
public import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError

@[expose] public section

/-!
# Primitive implementation error for the unfolded preparation

The word of Equation (12) of arXiv:2504.01065v1 calls the initial
preparation in both directions and uses signed Hamiltonian and
reference pulses. We propagate operator errors of those calls on
the literal word. This bound accounts for gate implementation error
separately from the time-discretization error in `ProductConnection`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.WordError

open scoped Matrix Matrix.Norms.L2Operator
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Papers.GroundDBrak24.MainResults.FoldedQueries
open Qatlib.Papers.GroundDBrak24.MainResults.AlternatingQueries
open Qatlib.Papers.RiemannQITE25.MainResults.Word

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem product_step (A B C D : Matrix.unitaryGroup ι ℂ) :
    ‖(A * B).val - (C * D).val‖ ≤ ‖A.val - C.val‖ + ‖B.val - D.val‖ := by
  refine (l2_norm_mul_sub_mul_le A.val B.val C.val D.val).trans (add_le_add ?_ ?_)
  · exact mul_le_of_le_one_right (norm_nonneg _) (l2_norm_unitary_le_one B.property)
  · exact mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one C.property)

private theorem inverse_error (U V : Matrix.unitaryGroup ι ℂ) :
    ‖(U⁻¹).val - (V⁻¹).val‖ = ‖U.val - V.val‖ := by
  change ‖star U.val - star V.val‖ = _
  rw [← star_sub, norm_star]

variable {U V : Matrix.unitaryGroup ι ℂ}
  {D D' A A' : ℝ → Matrix.unitaryGroup ι ℂ} {a b c : ℝ}

/-- Separate budgets for preparation, Hamiltonian simulation and reflection.
Negative times are allowed, and the warm inverse needs no extra hypothesis. -/
theorem word_error (hU : ‖U.val - V.val‖ ≤ a)
    (hA : ∀ t, ‖(A t).val - (A' t).val‖ ≤ b) (hD : ∀ t, ‖(D t).val - (D' t).val‖ ≤ c)
    (w : List (Gate ℝ)) :
    ‖(evaluate U D A w).val - (evaluate V D' A' w).val‖ ≤
      (count .warm w : ℝ) * a + (count .hamiltonian w : ℝ) * b +
        (count .diagonal w : ℝ) * c := by
  induction w with
  | nil => simp [evaluate, count]
  | cons g gs ih =>
    have hp := product_step (Gate.evaluate U D A g) (evaluate U D A gs)
      (Gate.evaluate V D' A' g) (evaluate V D' A' gs)
    refine hp.trans ?_
    simp only [count, Gate.kind] at ih
    cases g with
    | warm adj =>
      cases adj <;> simp only [Gate.evaluate, inverse_error] <;>
        simp [count, Gate.kind] <;> linarith
    | hamiltonian t =>
      simp [Gate.evaluate, count, Gate.kind]
      linarith [hA t]
    | diagonal t =>
      simp [Gate.evaluate, count, Gate.kind]
      linarith [hD t]

/-- Sum the implementation allowance over the simulation times of the
word, retaining the sign and the multiplicity of every occurrence. -/
def simulationBudget (f : ℝ → ℝ) : List (Gate ℝ) → ℝ
  | [] => 0
  | .hamiltonian t :: w => f t + simulationBudget f w
  | _ :: w => simulationBudget f w

/-- With exact preparation and reference phases, the sum of the individual
simulation bounds controls the whole implemented unitary. -/
theorem simulation_error (U : Matrix.unitaryGroup ι ℂ) (D : ℝ → Matrix.unitaryGroup ι ℂ)
    (f : ℝ → ℝ) (hA : ∀ t, ‖(A t).val - (A' t).val‖ ≤ f t) (w : List (Gate ℝ)) :
    ‖(evaluate U D A w).val - (evaluate U D A' w).val‖ ≤ simulationBudget f w := by
  induction w with
  | nil => simp [evaluate, simulationBudget]
  | cons g w ih =>
    refine (product_step (Gate.evaluate U D A g) (evaluate U D A w)
      (Gate.evaluate U D A' g) (evaluate U D A' w)).trans ?_
    cases g with
    | warm rev => cases rev <;> simpa [Gate.evaluate, simulationBudget] using ih
    | diagonal t => simpa [Gate.evaluate, simulationBudget] using ih
    | hamiltonian t => exact add_le_add (hA t) ih

private theorem budget_append (f : ℝ → ℝ) (u v : List (Gate ℝ)) :
    simulationBudget f (u ++ v) = simulationBudget f u + simulationBudget f v := by
  induction u with
  | nil => simp [simulationBudget]
  | cons g u ih => cases g <;> simp [simulationBudget, ih, add_assoc]

/-- Signed reversal preserves the budget for a time-symmetric error law. -/
theorem budget_adjoint (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t) (w : List (Gate ℝ)) :
    simulationBudget f (adjointWord w) = simulationBudget f w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [show adjointWord (g :: w) = adjointWord w ++ [g.adj] by simp [adjointWord],
      budget_append, ih]
    cases g <;> simp [Gate.adj, simulationBudget, hf, add_comm]

/-- A nonuniform schedule triples earlier simulation errors and adds
the two opposite pulses of the current step. -/
theorem budget_succ (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t) (s : ℕ → ℝ) (k : ℕ) :
    simulationBudget f (prepareWord gcStep s (k + 1)) =
      3 * simulationBudget f (prepareWord gcStep s k) + 2 * f (Real.sqrt (s k)) := by
  rw [prepareWord, gcStep]
  simp only [budget_append, budget_adjoint f hf, simulationBudget, hf]
  ring

/-- A constant step has a closed-form allowance for its full unfolded circuit. -/
theorem budget_constant (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t) (s : ℝ) (k : ℕ) :
    simulationBudget f (prepareWord gcStep (fun _ => s) k) =
      ((3 : ℝ) ^ k - 1) * f (Real.sqrt s) := by
  induction k with
  | zero => simp [prepareWord, simulationBudget]
  | succ k ih => rw [budget_succ f hf, ih, pow_succ]; ring

variable {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ι)

/-- At depth `k` the coefficients are the actual query counts, expressed
without division by two. The bound at depth zero is the preparation error. -/
theorem gc_error (s : ℕ → ℝ) (k : ℕ) (hU : ‖U.val - V.val‖ ≤ a)
    (hA : ∀ t, ‖(pulse hH t).val - (A' t).val‖ ≤ b)
    (hD : ∀ t, ‖(pulse (reference_hermitian z) t).val - (D' t).val‖ ≤ c) :
    let w := prepareWord gcStep s k
    2 * ‖(execute hH z U w).val - (evaluate V D' A' w).val‖ + (2 * b + c) ≤
      (3 : ℝ) ^ k * (2 * a + 2 * b + c) := by
  intro w
  have he := word_error hU hA hD w
  have hw : (count .warm w : ℝ) = 3 ^ k := by exact_mod_cast (gc_word_counts s k).1
  have ha : (count .hamiltonian w : ℝ) + 1 = 3 ^ k := by
    exact_mod_cast (gc_word_counts s k).2.1
  have hd : 2 * (count .diagonal w : ℝ) + 1 = 3 ^ k := by
    exact_mod_cast (gc_word_counts s k).2.2
  unfold execute
  rw [hw] at he
  linarith [congrArg (fun x : ℝ => x * b) ha, congrArg (fun x : ℝ => x * c) hd]

/-- With the same tolerance on all primitive calls, a precision proportional
to `ε / 3^k` suffices for total operator error at most `ε`. -/
theorem gc_precision (s : ℕ → ℝ) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ‖U.val - V.val‖ ≤ ε / (3 * 3 ^ k))
    (hA : ∀ t, ‖(pulse hH t).val - (A' t).val‖ ≤ ε / (3 * 3 ^ k))
    (hD : ∀ t, ‖(pulse (reference_hermitian z) t).val - (D' t).val‖ ≤ ε / (3 * 3 ^ k)) :
    let w := prepareWord gcStep s k
    ‖(execute hH z U w).val - (evaluate V D' A' w).val‖ ≤ ε := by
  have hb := gc_error hH z s k hU hA hD
  let δ := ε / (3 * 3 ^ k)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have he : (3 : ℝ) ^ k * δ = ε / 3 := by unfold δ; field_simp
  dsimp only at hb ⊢
  linarith only [hb, hδ, he, hε]

end Qatlib.Papers.RiemannQITE25.MainResults.WordError
