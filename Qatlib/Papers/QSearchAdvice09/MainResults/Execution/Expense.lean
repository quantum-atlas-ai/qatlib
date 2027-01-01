/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Controller
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Feasible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full three-oracle cost of Algorithm 3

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

/-- Total cost for a fixed target of advice mass y. A successful direct draw
costs two calls. A verified k-iteration trial costs 3k+2. -/
def expense (n : ℕ) (y : ℝ) : Script → ℝ
  | .finish => rotations n
  | .trial k next => (3 * k + 2 : ℝ) +
      (1 - amplSuccessProb (Real.arcsin (Real.sqrt y)) k) * expense n y next
  | .draw _ b => mean fun i => expense n y (b i)

theorem sum_bill (e : Layout n d) (a : Fin n) (U : Operator n)
    (hp : IsProbDist n p) (hs : Supplies a U p) (x : Fin n) (s : Script) :
    expense n (p x) s = bill e a U x .forward s + bill e a U x .inverse s +
      bill e a U x .member s := by
  induction s with
  | finish => simp [expense,bill]
  | trial k next ih =>
    rw [expense,ih,bill,bill,bill,chance_eq e hp hs]
    simp only [amount,reduceCtorEq,ite_false,ite_true,Nat.cast_add,Nat.cast_one]
    ring
  | draw hm b ih =>
    rw [expense,bill,bill,bill]
    simp only [mean,ih,sum_add_distrib,add_div]

/-- Use all three actual oracle counts with unit weights, averaged over x. -/
def total (p : Fin n → ℝ) := ∑ x, p x * expense n (p x) (algorithm n)

theorem total_eq (e : Layout n d) (a : Fin n) (U : Operator n)
    (hp : IsProbDist n p) (hs : Supplies a U p) :
    total p = ∑ x, p x * (bill e a U x .forward (algorithm n) +
      bill e a U x .inverse (algorithm n) + bill e a U x .member (algorithm n)) := by
  exact sum_congr rfl fun x _ => congrArg (p x * ·) (sum_bill e a U hp hs x _)

theorem individual (hp : IsProbDist n p) (x : Fin n) :
    0 ≤ expense n (p x) (algorithm n) ∧
    expense n (p x) (algorithm n) ≤ 159 * Real.sqrt n ∧
    (0 < p x → expense n (p x) (algorithm n) ≤
      3 * min (83 / Real.sqrt (p x) + 4 / 3) (53 * Real.sqrt n)) := by
  obtain ⟨U,hu,hs⟩ := available x hp
  let e := basic n
  have h := (proposition e x U x hp hs hu).2.2
  obtain ⟨ha,hb,hc⟩ := h .forward
  obtain ⟨hd,he,hf⟩ := h .inverse
  obtain ⟨hg,hh,hi⟩ := h .member
  rw [sum_bill e x U hp hs]
  exact ⟨add_nonneg (add_nonneg ha hd) hg,by linarith only [hb,he,hh],
    fun h => by linarith only [hc h,hf h,hi h]⟩

theorem total_nonneg (hp : IsProbDist n p) : 0 ≤ total p :=
  sum_nonneg fun x _ => mul_nonneg (hp.1 x) (individual hp x).1

theorem uniform (hp : IsProbDist n p) : total p ≤ 159 * Real.sqrt n := by
  have hh := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (individual hp x).2.1 (hp.1 x)
  rw [← sum_mul,hp.2,one_mul] at hh
  exact hh

end Unknown
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
