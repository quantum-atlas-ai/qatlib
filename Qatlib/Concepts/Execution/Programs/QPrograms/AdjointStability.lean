/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.AdjointProgram
public import Qatlib.Concepts.Execution.Programs.QPrograms.ProgramStability

@[expose] public section

/-!
# Output stability under bidirectional oracle replacement

An adjoint call pays the same operator error as a forward call. Fixed matrix
instructions pay zero. The bound uses the number of slots before substitution,
even though each bound program has no open queries.

## Main statements

* `AdjointProgram.evaluate_sub_le_queries` bounds the change to the product.
* `AdjointProgram.tv_bind_le_queries` controls the full decoded output law.
* `AdjointProgram.expectation_bind_sub_le_queries` handles a bounded continuation.
* `AdjointProgram.prob_bind_sub_le_queries` controls one decoded event.

For background on output distinguishability, see [Watrous2018].

## References

* [Watrous, 2018][Watrous2018]
-/

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.LchsSimulation.StaticLchs
open scoped Matrix Matrix.Norms.L2Operator

namespace Qatlib.Concepts.ProgramKit.AdjointProgram

section Product

variable {I O : Type*} [Fintype I] [DecidableEq I] (p : AdjointProgram I O)
variable {U V : Matrix I I ℂ}

private theorem instruction_le (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (i : AdjointStep I) (hi : i ∈ p.word) : ‖instructionMatrix U i‖ ≤ 1 := by
  apply l2_norm_unitary_le_one
  cases i with
  | forward => exact hU
  | backward => exact conjTranspose_mem_unitaryGroup hU
  | gate G => exact p.unitary G hi

private theorem product_eq (U : Matrix I I ℂ) (w : List (AdjointStep I)) :
    (w.map (instructionMatrix U)).prod = evaluate U w := by
  induction w with
  | nil => rfl
  | cons i rest ih => rw [List.map_cons, List.prod_cons, ih, evaluate]

private theorem price_sum (U V : Matrix I I ℂ) (w : List (AdjointStep I)) :
    (w.map (fun i => ‖instructionMatrix U i - instructionMatrix V i‖)).sum =
      (adjointQueryCount w : ℝ) * ‖U - V‖ := by
  induction w with
  | nil => simp [adjointQueryCount]
  | cons i rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases i <;> simp only [instructionMatrix, adjointQueryCount, sub_self, norm_zero,
      ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose, Nat.cast_add, Nat.cast_one] <;>
      ring

/-- The difference of two bidirectional products is bounded by the
original query count times the error of one oracle. -/
theorem evaluate_sub_le_queries (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) :
    ‖evaluate U p.word - evaluate V p.word‖ ≤ p.queries * ‖U - V‖ := by
  let pairs := p.word.map (fun i => (instructionMatrix U i, instructionMatrix V i))
  have hp : ∀ q ∈ pairs, ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact ⟨p.instruction_le hU i hi, p.instruction_le hV i hi⟩
  have h := l2_norm_list_prod_sub_prod_le pairs hp
  simp only [pairs, List.map_map, Function.comp_def] at h
  rw [product_eq, product_eq, price_sum] at h
  exact h

end Product

variable {I : Type} {O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable (p : AdjointProgram I O) {U V : Matrix I I ℂ} {ψ : QState I}

/-- Binding two unitaries changes the decoded distribution by at most
one operator error per original forward or adjoint query. -/
theorem tv_bind_le_queries (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) (hψ : Normalized ψ) :
    (1 / 2 : ℝ) * ∑ o, |(p.bind U hU).prob 1 ψ o - (p.bind V hV).prob 1 ψ o| ≤
      p.queries * ‖U - V‖ := by
  have hone : (1 : Matrix I I ℂ) ∈ Matrix.unitaryGroup I ℂ := Submonoid.one_mem _
  apply le_trans (decoded_tv_le_norm p.decode ((p.bind U hU).normalized hone hψ)
    ((p.bind V hV).normalized hone hψ))
  rw [run_bind, run_bind, ApplyGate, ApplyGate, ← Matrix.sub_mulVec]
  have h := norm_applyGate_le (evaluate U p.word - evaluate V p.word) ψ
  rw [(normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ, mul_one] at h
  exact h.trans (p.evaluate_sub_le_queries hU hV)

/-- The expected value of a bounded decision after readout inherits
the same error bound. The decision is fixed across both implementations. -/
theorem expectation_bind_sub_le_queries (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) (hψ : Normalized ψ)
    (f : O → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ o, (p.bind U hU).prob 1 ψ o * f o) - ∑ o, (p.bind V hV).prob 1 ψ o * f o| ≤
      p.queries * ‖U - V‖ := by
  have hone : (1 : Matrix I I ℂ) ∈ Matrix.unitaryGroup I ℂ := Submonoid.one_mem _
  exact (expectation_sub_le_tv _ _ f
    (((p.bind U hU).sum_prob hone hψ).trans ((p.bind V hV).sum_prob hone hψ).symm) hf).trans
      (p.tv_bind_le_queries hU hV hψ)

/-- For a single decoded outcome the error uses the same count,
including calls to the inverse oracle. -/
theorem prob_bind_sub_le_queries (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hV : V ∈ Matrix.unitaryGroup I ℂ) (hψ : Normalized ψ) (o : O) :
    |(p.bind U hU).prob 1 ψ o - (p.bind V hV).prob 1 ψ o| ≤ p.queries * ‖U - V‖ := by
  have hone : (1 : Matrix I I ℂ) ∈ Matrix.unitaryGroup I ℂ := Submonoid.one_mem _
  exact (component_sub_le_tv _ _
    (((p.bind U hU).sum_prob hone hψ).trans ((p.bind V hV).sum_prob hone hψ).symm) o).trans
      (p.tv_bind_le_queries hU hV hψ)

end Qatlib.Concepts.ProgramKit.AdjointProgram
