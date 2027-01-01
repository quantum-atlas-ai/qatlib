/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Rename
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Permutation invariance for exact adaptive query complexity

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

namespace Ranking
variable (σ : Equiv.Perm (Fin n))
variable {W : Type}

variable {p : Fin n → ℝ} {O : Fin n → Operator d}

theorem average_eq (a : Exact O) (p : Fin n → ℝ) :
    average (p ∘ σ) (time (finite σ a)) = average p (time a) :=
  Equiv.sum_comp σ (fun x => p x * time a x)

theorem risk_eq (a : Search O) (p : Fin n → ℝ) :
    risk (arbitrary σ a) (p ∘ σ) = risk a p :=
  Equiv.sum_comp σ (fun x => ENNReal.ofReal (p x) * expense a x)

theorem relabel {r : ℝ} (h : Achieves p r) : Achieves (p ∘ σ) r := by
  cases h with
  | finite ha a =>
    rw [← average_eq σ a]
    exact .finite (access σ ha) (finite σ a)
  | looping ha a hf =>
    rw [← risk_eq σ a]
    exact .looping (access σ ha) (arbitrary σ a) (by rwa [risk_eq])

/-- Sorting is without loss even for a finite mean with an infinite
conditional cost off the support. -/
theorem invariant (p : Fin n → ℝ) : optimum (p ∘ σ) = optimum p := by
  unfold optimum
  congr 1
  ext r
  refine ⟨fun h => ?_,relabel σ⟩
  have he : (p ∘ σ) ∘ σ.symm = p := by ext i;simp
  exact he ▸ relabel σ.symm (p := p ∘ σ) h

theorem law (hp : IsProbDist n p) : IsProbDist n (p ∘ σ) :=
  ⟨fun i => hp.1 (σ i),(Equiv.sum_comp σ p).trans hp.2⟩

/-- Existence of a decreasing enumeration, including ties. -/
theorem sort (p : Fin n → ℝ) : ∃ τ : Equiv.Perm (Fin n), Antitone (p ∘ τ) := by
  refine ⟨Tuple.sort (fun i => -p i),?_⟩
  intro i j hij
  exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -p i) hij)

/-- The cost guarantee of Proposition 2.4 requires only the ranked
weights, whatever the physical order of the input list. -/
theorem arbitrary_order (hn : 0 < n) (hp : IsProbDist n p) (ho : Antitone (p ∘ σ)) :
    (adviceSqrtSum (p ∘ σ)-1)/2 ≤ optimum p ∧
    optimum p ≤ Real.pi * Real.exp 1 * adviceSqrtSum (p ∘ σ) := by
  rw [← invariant σ p]
  exact bounds hn (law σ hp) ho

end Ranking
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
