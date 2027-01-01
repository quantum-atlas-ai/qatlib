/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expected payment of one complete round using fresh samples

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

/-- Uniform choice is made before the amplification. A given length can
affect both cost and outcome. No independence of these quantities is used. -/
theorem draw_cost {m : ℕ} (hm : 0 < m) (y r : ℝ) :
    mean (fun i : Fin m => ((i.val:ℝ)+1) +
      (1-amplSuccessProb (Real.arcsin (Real.sqrt y)) i.val) * r) =
    AdviceSchedule.verifiedTrialCost m + (1-AdviceSchedule.amplifiedHit y m) * r := by
  unfold mean
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i:ℝ)+1),
    Fin.sum_univ_eq_sum_range (fun i : ℕ => amplSuccessProb (Real.arcsin (Real.sqrt y)) i)]
  have he (s t : ℝ) : (s + ((m:ℝ)*1 - t) * r) / m =
      s / m + (1 - t / m) * r := by
    field_simp
  exact he _ _

theorem point {p : Fin n → ℝ} (hp : IsProbDist n p) (x : Fin n) : p x ≤ 1 :=
  (single_le_sum (s := univ) (fun i _ => hp.1 i) (mem_univ x)).trans hp.2.le

theorem sample (hp : IsProbDist n p) (x : Fin n) :
    amplSuccessProb (Real.arcsin (Real.sqrt (p x))) 0 = p x := by
  have h := Real.sqrt_nonneg (p x)
  have h' := Real.sqrt_le_one.mpr (point hp x)
  simp only [amplSuccessProb,Nat.cast_zero,mul_zero,zero_add,one_mul,
    Real.sin_arcsin (by linarith only [h]) h',Real.sq_sqrt (hp.1 x)]

/-- Round j draws a fresh sample, tests it, and upon a miss draws a
uniform length below the integer width. Each branch does a fresh trial. -/
def stage (j : ℕ) (tail : Script) : Script :=
  .trial 0 (.draw (Schedule.nonempty j) fun i => .trial i.val tail)

variable (e : Layout n d) (a : Fin n) (U : Operator n) (x : Fin n)

theorem paid_trial (hp : IsProbDist n p) (hs : Supplies a U p) (k : ℕ) (tail : Script) :
    bill e a U x .member (.trial k tail) =
      (k+1:ℝ) + (1-amplSuccessProb (Real.arcsin (Real.sqrt (p x))) k) *
        bill e a U x .member tail := by
  rw [bill,amount,chance_eq e hp hs]
  simp

theorem stage_cost (hp : IsProbDist n p) (hs : Supplies a U p) (j : ℕ) (tail : Script) :
    bill e a U x .member (stage j tail) =
      Schedule.fee (p x) j + (1-Schedule.hit (p x) j) * bill e a U x .member tail := by
  rw [stage,paid_trial e a U x hp hs,sample hp,bill]
  simp_rw [paid_trial e a U x hp hs]
  rw [draw_cost (Schedule.nonempty j),Schedule.hit,Schedule.fee,Nat.cast_zero]
  ring

end Unknown
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
