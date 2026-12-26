/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.StoppingPOVM

@[expose] public section

/-!
# Operational readout of a finite stopping measurement

Turn prefix effects into linear operations on arbitrary joint input
matrices. Compute each event on copies of the unknown state by charging
each outcome at its release time. The probability formula is valid on
every prefix, including time zero.

## Main statements

* `ordinary` turns a causal effect family into branch operations.
* `StoppingPOVM.at_time` resolves the stop operation by actual copy count.
* `StoppingPOVM.by_time` computes the cumulative output weight.
* `StoppingPOVM.final` computes the final event on the original prefixes.

For the trace formulation of measurement see [Watrous2018].

## References

* [Watrous, 2018][Watrous2018]
-/

noncomputable section
open Matrix
open scoped Classical Matrix ComplexOrder
open Qatlib.Concepts.MixedFidelity.FidelityMetric.CopyBudgetPadding
namespace Qatlib.Concepts.ProgramKit
open CopyPOVM

variable {I X : Type*} [Fintype I] [DecidableEq I] {Q : ℕ}

omit [DecidableEq I] in
/-- Linear probability operation associated to an effect. -/
def traceOp {q : ℕ} (E : Block I q) : Block I q →ₗ[ℂ] ℂ where
  toFun R := (E * R).trace
  map_add' R S := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c R := by simp [Matrix.trace_smul]

/-- Convert prefix effects to operations that obey trace conservation
even on correlated inputs. The output space need not be finite. -/
def ordinary [MeasurableSpace X] (P : CausalStopping I X Q) :
    OrdinaryCopyStopping I X Q where
  stop q s := traceOp (P.stop q s)
  stop_positive q s hs R hR := (P.stop_positive q s hs).trace_mul_nonneg hR
  stop_empty q := by
    apply LinearMap.ext
    intro R
    simp [traceOp, P.stop_empty]
  stop_add q s t hs ht h := by
    apply LinearMap.ext
    intro R
    simp [traceOp, P.stop_add q s t hs ht h, Matrix.add_mul, Matrix.trace_add]
  continuation q := traceOp (P.continuation q)
  continuation_positive q R hR := (P.continuation_positive q).trace_mul_nonneg hR
  initial R := by
    change (_ * R).trace + (_ * R).trace = _
    rw [← Matrix.trace_add, ← Matrix.add_mul, P.initial, Matrix.one_mul]
  causal q h R := by
    change (_ * R).trace + (_ * R).trace = (_ * discardRight q 1 R).trace
    rw [← Matrix.trace_add, ← Matrix.add_mul, ← P.causal q h, pad_discard_trace]
  terminal R := by simp [traceOp, P.terminal]

namespace StoppingPOVM

variable [Fintype X] (P : StoppingPOVM I X Q)

/-- Weight of a single output on exactly the copies required to produce it. -/
def weight (v : I → ℂ) (x : X) : ℂ :=
  (P.effect x * pure (copies v (P.used x))).trace

variable [Nonempty I] [MeasurableSpace X]

/-- The operational learner associated to an output-dependent readout. -/
def learner : OrdinaryCopyStopping I X Q := ordinary P.causal

/-- An event at a specified time receives contributions precisely
from the outcomes released at that time. -/
theorem at_time (v : I → ℂ) (s : Set X) (q : ℕ) :
    P.learner.stop q s (pure (copies v q)) =
      ∑ x, if x ∈ s ∧ P.used x = q then P.weight v x else 0 := by
  change (P.stop q s * pure (copies v q)).trace = _
  rw [stop, Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P.used x = q
  · subst q
    by_cases hs : x ∈ s <;> simp [weight, hs, due_self]
  simp [h, due_other _ h]

/-- The cumulative event counts each released outcome exactly once,
evaluating it on its own prefix of the input. -/
theorem by_time (v : I → ℂ) (s : Set X) (q : ℕ) :
    P.learner.runProbability v s q =
      ∑ x, if x ∈ s ∧ P.used x ≤ q then P.weight v x else 0 := by
  induction q with
  | zero => simp only [OrdinaryCopyStopping.runProbability, at_time, Nat.le_zero]
  | succ q ih =>
    rw [OrdinaryCopyStopping.runProbability, ih, at_time, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hs : x ∈ s
    · simp only [hs, true_and]
      split_ifs <;> first | omega | simp
    simp [hs]

/-- The final probability uses no artificial probabilities on
unused copies, even for an unnormalized input vector. -/
theorem final (v : I → ℂ) (s : Set X) :
    P.learner.runProbability v s Q =
      ∑ x, if x ∈ s then P.weight v x else 0 := by
  simp only [by_time, P.bound, and_true]

/-- Price the actual stop time using any real tariff. Each released
outcome contributes its own cost, even if it represents a failure. -/
theorem charge (v : I → ℂ) (s : Set X) (price : ℕ → ℝ) :
    ∑ q ∈ Finset.range (Q+1), price q * (P.learner.stop q s (pure (copies v q))).re =
      ∑ x, if x ∈ s then price (P.used x) * (P.weight v x).re else 0 := by
  simp only [at_time, Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ s
  · have hq := Finset.mem_range.mpr (Nat.lt_succ_of_le (P.bound x))
    simp [hx, apply_ite Complex.re, mul_ite, hq]
  simp [hx]

end StoppingPOVM
end Qatlib.Concepts.ProgramKit
