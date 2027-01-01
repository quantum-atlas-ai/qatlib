/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Optimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The rank permutation costs no oracle calls in either access basis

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

/-- A ranked address i corresponds to physical location σ i. -/
def ranked (e : Fin d ≃ (Fin n × Fin 2) × W) : Fin d ≃ (Fin n × Fin 2) × W :=
  e.trans ((Equiv.prodCongr σ.symm (Equiv.refl _)).prodCongr (Equiv.refl _))

theorem port (e : Fin d ≃ (Fin n × Fin 2) × W) (i : Fin d) :
    ranked σ e i = ((σ.symm (e i).1.1,(e i).1.2),(e i).2) := rfl

theorem phase (e : Fin d ≃ (Fin n × Fin 2) × W) :
    query e ∘ σ = query (ranked σ e) := by
  funext x
  rw [Function.comp_apply,query_eq,query_eq]
  simp only [port,Equiv.eq_symm_apply]

theorem bit [DecidableEq W] [Fintype W] (e : Fin d ≃ (Fin n × Fin 2) × W) :
    bitQuery e ∘ σ = bitQuery (ranked σ e) := by
  have ht : turn e = turn (ranked σ e) := by
    ext i j
    simp only [turn,bank_eq,port,Prod.mk.injEq,Equiv.apply_eq_iff_eq]
  funext x
  have he : query e (σ x) = query (ranked σ e) x := congrFun (phase σ e) x
  rw [Function.comp_apply,← change_basis,he,ht,change_basis]

/-- Renumbering has no additional membership calls in either basis. -/
theorem access {O : Fin n → Operator d} (h : Access O) : Access (O ∘ σ) := by
  cases h with
  | phase e => rw [phase];exact .phase _
  | bit e => rw [bit];exact .bit _

variable {O : Fin n → Operator d}

/-- Keep the quantum circuit and undo the permutation on its report. -/
def finite (a : Exact O) : Exact (O ∘ σ) where
  strategy := ⟨a.strategy.tree,a.strategy.legal,fun b w => σ.symm (a.strategy.decoder b w)⟩
  initial := a.initial
  normalized := a.normalized
  valid := by
    intro x
    simpa only [correct,Function.comp_apply,Equiv.symm_apply_eq] using a.valid (σ x)

/-- Keep all control states, measurement records and stopping rules. -/
def arbitrary (a : Search O) : Search (O ∘ σ) where
  Control := a.Control
  machine := a.machine
  valid := a.valid
  start := a.start
  decode := fun c b w => σ.symm (a.decode c b w)
  input := a.input
  density := a.density
  correct := by
    intro x
    simpa only [Function.comp_apply,Equiv.symm_apply_eq] using a.correct (σ x)

end Ranking
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
