/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Coin
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Direct
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Ledger
public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Rounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An oracle-independent controller with three directional costs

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

/-- A finite controller, specified before any oracle or target is known.
Both a single test and a length-zero amplification are verified trials. -/
inductive Script where
  | finish
  | trial (k : ℕ) (miss : Script)
  | draw {m : ℕ} (hm : 0 < m) (branch : Fin m → Script)

variable (e : Layout n d) (a : Fin n) (U : Operator n)

/-- Interpret the controller in the same physical model as the lower bound.
Only the designated advice gates depend on U. -/
def compile (hu : U ∈ unitaryGroup (Fin n) ℂ) : Script → Plan n d
  | .finish => direct e (slot e a)
  | .trial k next =>
    amplify e (extend e U) (unitary e hu) (slot e a) k (compile hu next)
  | .draw hm b => random a hm (fun i => compile hu (b i))

/-- Branch expectation of one type of access. The charge at each trial is
counted from its circuit word. The continuation is weighted by its actual
Born miss probability and a random draw is averaged over its outcomes. -/
def bill (x : Fin n) (q : Access) : Script → ℝ
  | .finish => if q = .member then (rotations n:ℝ) else 0
  | .trial k next =>
    (charge e a k q:ℝ) + (1 - chance e (extend e U) (slot e a) k x) * bill x q next
  | .draw _ b => mean (fun i => bill x q (b i))

theorem mean_affine {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (u v : ℝ) :
    mean (fun i => u + v * f i) = u + v * mean f := by
  simp only [mean,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum]
  field_simp

/-- The compiled tree is correct with probability one. Its exact expected
membership count is the membership component of the word ledger. -/
theorem compiled (hu : U ∈ unitaryGroup (Fin n) ℂ) (x : Fin n) (u v : ℝ) (s : Script) :
    play (query e x) (compile e a U hu s) (slot e a) (Ket (slot e a)) x u v =
      u + v * bill e a U x .member s := by
  induction s with
  | finish =>
    rw [compile,direct_value,bill,ite_eq_left rfl]
  | trial k next ih =>
    rw [compile,amplify_rule,ih,bill,amount]
    simp only [reduceCtorEq,ite_false,Nat.cast_add,Nat.cast_one]
    ring
  | draw hm b ih =>
    rw [compile,random_value (query_unitary e x),bill]
    simp_rw [ih]
    exact mean_affine hm _ _ _

end Unknown
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
