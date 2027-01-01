/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Geometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Finite and unbounded readouts obey the same cost bound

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

open scoped Topology
open Filter

/-- The number of calls of a valid procedure is never negative. -/
theorem nonnegative {O : Operator d} (ho : O ∈ unitaryGroup (Fin d) ℂ)
    {P : VariableKrausCircuit d} (hp : variableKrausWellFormed P)
    (r : Reader n) (A : Operator d) (x : Fin n) :
    0 ≤ reward O P r A x 0 1 := by
  induction P generalizing A r with
  | halt b => simp [final_value]
  | step c P ih =>
    cases c with
    | gate G =>
      rw [free]
      exact ih hp.2 _ _
    | query =>
      rw [paid (P := P) ho hp,one_mul]
      exact add_nonneg (positive _) (ih hp _ _)
  | instrument s K next ih =>
    rw [observed]
    exact sum_nonneg fun i _ => ih i (hp.2 i) _ _

/-- The additional finite model used for the upper bound uses the
same adaptive semantics as the unrolled machine, with a fully specified
common branch factor. -/
structure Exact (O : Fin n → Operator d) where
  strategy : Plan n d
  initial : Operator d
  normalized : mass initial = 1
  valid : ∀ x, correct (O x) strategy.tree initial strategy.decoder x = 1

variable {O : Fin n → Operator d}

/-- The expected query cost of a finite exact program on input x. -/
def time (a : Exact O) (x : Fin n) := calls (O x) a.strategy.tree a.initial

/-- Costs of finite exact programs are nonnegative on every label. -/
theorem time_nonneg (ho : ∀ x, O x ∈ unitaryGroup (Fin d) ℂ) (a : Exact O)
    (x : Fin n) : 0 ≤ time a x := by
  simpa [reward,time] using
    nonnegative (ho x) a.strategy.legal a.strategy.decoder a.initial x

/-- The subset bound also applies directly to finite Kraus
implementations with explicit terminal reports. -/
theorem finite_subset (S : Finset (Fin n)) (ho : ∀ x, O x ∈ unitaryGroup (Fin d) ℂ)
    (hf : OneCall O) (a : Exact O) :
    (S.card:ℝ) * Real.sqrt (S.card-1:ℕ)/2 ≤ ∑ x ∈ S, time a x := by
  apply from_loss S (time_nonneg ho a)
  let f (t : ℝ) := (S.card:ℝ)*(1+t) +
    2*Real.sqrt (S.card-1:ℕ) * ∑ x ∈ S,time a x
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := by
    have hh : Continuous f := by unfold f; fun_prop
    exact hh.continuousWithinAt
  have hl (t : ℝ) (h : 0<t) : (S.card:ℝ)^2 ≤ f t := by
    have hs := adaptive S ho hf a.strategy.legal (fun _ => a.initial) a.strategy.decoder h
    rw [common S a.initial a.normalized] at hs
    simpa only [budget,a.normalized,a.valid,sub_self,mul_zero,add_zero,mul_one,
      sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,time,f,mul_add] using hs
  have h := ge_of_tendsto ht
    (eventually_mem_nhdsWithin.mono fun x (hx : x ∈ Set.Ioi (0:ℝ)) => hl x hx)
  simpa [f] using h

/-- A finite implementation obeys the same weighted lower bound. -/
theorem finite_lower (ho : ∀ x, O x ∈ unitaryGroup (Fin d) ℂ) (hf : OneCall O)
    (a : Exact O) {p : Fin n → ℝ} (hp : IsProbDist n p) (hp' : Antitone p) :
    (adviceSqrtSum p - 1)/2 ≤ average p (time a) :=
  (rank_shift hp).trans (from_subsets hp hp' (time_nonneg ho a)
    (fun S _ => finite_subset S ho hf a))

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
