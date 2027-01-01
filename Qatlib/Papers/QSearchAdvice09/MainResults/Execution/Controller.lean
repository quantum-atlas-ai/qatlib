/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From one finite script to all three bounds of Proposition 3.2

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

/-- The first j rounds in order. The success branch halts immediately. -/
def runThrough : ℕ → Script → Script
  | 0, next => next
  | j+1, next => runThrough j (stage j next)

/-- One controller for each list size. Its definition takes no distribution,
advice matrix, target, or success probabilities. -/
def algorithm (n : ℕ) := runThrough (Schedule.rounds n) .finish

variable (e : Layout n d) (a : Fin n) (U : Operator n) (x : Fin n)

theorem accumulated (hp : IsProbDist n p) (hs : Supplies a U p) (m : ℕ) (tail : Script) :
    bill e a U x .member (runThrough m tail) =
    (∑ j ∈ range m, reach (Schedule.hit (p x)) j * Schedule.fee (p x) j) +
      reach (Schedule.hit (p x)) m * bill e a U x .member tail := by
  induction m generalizing tail with
  | zero => simp [runThrough,reach]
  | succ m ih =>
    rw [runThrough,ih,stage_cost e a U x hp hs,sum_range_succ]
    simp only [reach,prod_range_succ]
    ring

theorem count_eq (hp : IsProbDist n p) (hs : Supplies a U p) :
    bill e a U x .member (algorithm n) = Schedule.budget (p x) n (rotations n) := by
  rw [algorithm,accumulated e a U x hp hs,bill,ite_eq_left rfl]
  rfl

theorem budget_bound (hp : IsProbDist n p) (hs : Supplies a U p) (q : Access) :
    bill e a U x q (algorithm n) ≤ Schedule.budget (p x) n (Schedule.fallback n) := by
  refine (dominated e a U x q _).trans ?_
  rw [count_eq e a U x hp hs,Schedule.budget,Schedule.budget]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (reach_nonneg _ (fun i => (Schedule.hit_mem (hp.1 x) (point hp x) i).2) _))
  simp [Schedule.fallback]

/-- Proposition 3.2. The correctness event is that of the compiled tree.
All three ledgers use this same execution. At an impossible target the
uniform guarantee still holds. -/
theorem proposition (hp : IsProbDist n p) (hs : Supplies a U p)
    (hu : U ∈ unitaryGroup (Fin n) ℂ) :
    let P := compile e a U hu (algorithm n)
    let A := column (slot e a) (Ket (slot e a))
    correct (query e x) P.tree A P.decoder x = 1 ∧
    calls (query e x) P.tree A = Schedule.budget (p x) n (rotations n) ∧
    ∀ q, 0 ≤ bill e a U x q (algorithm n) ∧
      bill e a U x q (algorithm n) ≤ 53 * Real.sqrt n ∧
      (0 < p x → bill e a U x q (algorithm n) ≤
        min (83 / Real.sqrt (p x) + 4 / 3) (53 * Real.sqrt n)) := by
  have hn : 0 < n := Fin.pos x
  obtain ⟨hc,he,hb⟩ := physical e a U x hu (algorithm n)
  refine ⟨hc,he.trans (count_eq e a U x hp hs),fun q => ⟨(hb q).1,?_,fun ht => ?_⟩⟩
  · exact (budget_bound e a U x hp hs q).trans
      (Schedule.universally hn (hp.1 x) (point hp x))
  · refine (budget_bound e a U x hp hs q).trans ?_
    rw [Schedule.agreement]
    exact Schedule.both hn ht (point hp x)

end Unknown
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
