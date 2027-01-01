/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Script
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Correct outputs and separate expected charges from one physical tree

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}

namespace Unknown
variable {p : Fin n → ℝ}

variable (e : Layout n d) (a : Fin n) (U : Operator n) (x : Fin n)

theorem miss_nonneg (k : ℕ) :
    0 ≤ 1 - chance e (extend e U) (slot e a) k x := by
  unfold chance amplSuccessProb
  exact sub_nonneg.mpr (Real.sin_sq_le_one _)

theorem nonneg (q : Access) (s : Script) : 0 ≤ bill e a U x q s := by
  induction s with
  | finish => rw [bill]; split <;> positivity
  | trial k next ih =>
    rw [bill]
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (miss_nonneg _ _ _ _ _) ih)
  | draw hm b ih =>
    rw [bill,mean]
    exact div_nonneg (sum_nonneg fun i _ => ih i) (Nat.cast_nonneg _)

theorem dominated (q : Access) (s : Script) :
    bill e a U x q s ≤ bill e a U x .member s := by
  induction s with
  | finish =>
    rw [bill,bill,ite_eq_left rfl]
    split <;> simp
  | trial k next ih =>
    rw [bill,bill]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ih (miss_nonneg _ _ _ _ _))
    rw [amount,amount]
    cases q <;> simp
  | draw hm b ih =>
    rw [bill,bill,mean,mean]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => ih i) (Nat.cast_nonneg _)

/-- One physical tree realizes both statistics. The correct outcome has
probability one and the actual count of membership calls dominates the
two directional advice ledgers. -/
theorem physical (hu : U ∈ unitaryGroup (Fin n) ℂ) (s : Script) :
    let P := compile e a U hu s
    let A := column (slot e a) (Ket (slot e a))
    correct (query e x) P.tree A P.decoder x = 1 ∧
    calls (query e x) P.tree A = bill e a U x .member s ∧
    ∀ q, 0 ≤ bill e a U x q s ∧ bill e a U x q s ≤ calls (query e x) P.tree A := by
  have hh := compiled e a U hu x 1 0 s
  have hc := compiled e a U hu x 0 1 s
  simp only [play,reward,zero_mul,one_mul,add_zero,zero_add] at hh hc
  refine ⟨hh,hc,fun q => ⟨nonneg e a U x q s,?_⟩⟩
  exact (dominated e a U x q s).trans hc.ge

end Unknown
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
