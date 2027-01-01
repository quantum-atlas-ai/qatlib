/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.First
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower bound surviving concentrated advice distributions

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

open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ENNReal

variable {O : Fin n → Operator d}

private theorem other (hn : 2 ≤ n) (x : Fin n) : ∃ y : Fin n, x ≠ y := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  by_cases h : x=a
  · subst x
    refine ⟨b,fun e => ?_⟩
    have : (0:ℕ)=1 := congrArg Fin.val e
    omega
  exact ⟨a,h⟩

/-- An exact finite search must pay for at least one oracle use on
each possible mark, not just in the worst case. -/
theorem finite_one (hn : 2 ≤ n) (ho : ∀ x, O x ∈ unitaryGroup (Fin d) ℂ)
    (a : Exact O) (x : Fin n) : 1 ≤ time a x := by
  obtain ⟨y,hy⟩ := other hn x
  have h := first (ho x) (ho y) a.strategy.legal a.initial a.strategy.decoder hy
  simp only [reward,a.normalized,a.valid] at h
  unfold time
  linarith only [h]

private theorem unrolled {x : Fin n} {V : Operator d}
    (hx : O x ∈ unitaryGroup (Fin d) ℂ) (hv : V ∈ unitaryGroup (Fin d) ℂ)
    {P : InstrumentCircuit d} (hp : instrumentCircuitWellFormed P)
    (r : Reader n) (ρ : Operator d) (hρ : IsDensityOperator ρ)
    {y : Fin n} (h : x ≠ y) :
    instrumentCircuitEventMass (O x) P ρ (fun b w => decide (r b w=x)) +
    instrumentCircuitEventMass V P ρ (fun b w => decide (r b w=y)) - 1 ≤
    instrumentCircuitExpectedQueries (O x) P ρ := by
  obtain ⟨A,hA,h1⟩ := factor hρ
  let r' : Reader n := fun b w => r b (restoreInstrumentRecord P w)
  have he := first hx hv (compileInstrumentCircuit_wellFormed P hp) A r' h
  have eq (U : Operator d) (z : Fin n) : correct U (compileInstrumentCircuit P) A r' z =
      instrumentCircuitEventMass U P ρ (fun b w => decide (r b w=z)) := by
    rw [correct,hA]
    exact instrumentCircuit_compile_event U P ρ (fun b w => decide (r b w=z))
  simp only [reward,eq,calls,hA,h1,instrumentCircuit_compile_expected] at he
  linarith only [he]

/-- With unbounded control, take a simultaneous finite approximation.
Two different target outputs cannot both be nearly certain unless
the machine spends at least one query on the given input. -/
theorem machine_one (hn : 2 ≤ n) (ho : ∀ x, O x ∈ unitaryGroup (Fin d) ℂ)
    (a : Search O) (x : Fin n) {T : ℝ} (hT : 0 ≤ T)
    (hc : expense a x ≤ ENNReal.ofReal T) : 1 ≤ T := by
  obtain ⟨y,hxy⟩ := other hn x
  by_contra! h
  let t := Real.sqrt ((1-T)/4)
  have ht : 0<t := Real.sqrt_pos.mpr (by linarith)
  have hq : t^2 = (1-T)/4 := Real.sq_sqrt (by linarith)
  obtain ⟨P,r,hp,hs,he⟩ := approximate {x} a ht (T := fun _ => T)
    (fun _ => hT) (by simpa using hc)
  have hd := (unrolled (O := O) (ho x) (ho y) hp r a.input a.density hxy).trans
    (he x (mem_singleton_self _))
  linarith only [hs x,hs y,hq,hd,h]

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
