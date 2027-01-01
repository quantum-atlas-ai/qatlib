/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Observe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Concatenating a verified word with a decision tree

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

/-- Put a query word in front of a measurement-and-control tree. -/
def attach (c : Circuit (Fin d)) (P : VariableKrausCircuit d) :=
  c.foldr VariableKrausCircuit.step P

/-- A legal prefix and a legal suffix give a legal adaptive execution. -/
theorem attached {c : Circuit (Fin d)} (hc : IsUnitaryCircuit c)
    {P : VariableKrausCircuit d} (hp : variableKrausWellFormed P) :
    variableKrausWellFormed (attach c P) := by
  induction c with
  | nil => exact hp
  | cons a c ih =>
    cases a with
    | gate G =>
      obtain ⟨hg,hc'⟩ := (isUnitaryCircuit_gate G c).mp hc
      exact ⟨hg,ih hc'⟩
    | query => exact ih ((isUnitaryCircuit_query _).mp hc)

/-- Attach a verified word without changing the record decoder. -/
def prepend (c : Circuit (Fin d)) (hc : IsUnitaryCircuit c) (P : Plan n d) : Plan n d where
  tree := attach c P.tree
  legal := attached hc P.legal
  decoder := P.decoder

/-- The payoff of a normalized input is the payoff after executing
the entire prefix, plus exactly its counted membership calls. -/
theorem proceeded {O : Operator d} (ho : O ∈ unitaryGroup (Fin d) ℂ)
    (z : Fin d) (P : Plan n d) (c : Circuit (Fin d)) (hc : IsUnitaryCircuit c)
    {φ : QState (Fin d)} (hφ : Normalized φ) (x : Fin n) (u v : ℝ) :
    play O (prepend c hc P) z φ x u v =
      v * QueryCount c + play O P z (Run O c φ) x u v := by
  change reward O (attach c P.tree) P.decoder (column z φ) x u v = _
  induction c generalizing φ with
  | nil => simp [attach,QueryCount,Run,play]
  | cons a c ih =>
    change reward O (.step a (attach c P.tree)) P.decoder (column z φ) x u v = _
    cases a with
    | gate G =>
      obtain ⟨hg,hc'⟩ := (isUnitaryCircuit_gate G c).mp hc
      rw [free,column_step,QueryCount,Run]
      exact ih hc' (normalized_applyGate hg hφ)
    | query =>
      have hq := (isUnitaryCircuit_query _).mp hc
      rw [paid ho (attached hq P.legal),column_step,QueryCount,Run,column_mass,
        measureProb_univ hφ,show O *ᵥ φ = ApplyGate O φ from rfl,ih hq (normalized_applyGate ho hφ)]
      push_cast
      ring

/-- A known ket selects its own continuation with probability one. -/
theorem read_ket {O : Operator d} (ho : O ∈ unitaryGroup (Fin d) ℂ)
    (fallback : Fin n) (y : Fin d → Fin d) (next : Fin d → Plan n d)
    (z i : Fin d) (x : Fin n) (u v : ℝ) :
    play O (inspect fallback y next) z (Ket i) x u v =
      play O (next i) z (Ket (y i)) x u v := by
  rw [inspect_value ho,sum_eq_single i]
  · simp [BornProb,Qatlib.Foundations.PureStateMath.Ket]
  · intro j _ hj
    simp [BornProb,Qatlib.Foundations.PureStateMath.Ket,hj]
  · simp

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
