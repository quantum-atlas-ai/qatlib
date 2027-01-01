/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.FiniteCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Achievable costs in both models of membership access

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

open scoped ENNReal

/-- The physical oracle may be represented in the phase or Boolean
basis. The algorithm chooses a fixed workspace and layout. -/
inductive Access : (Fin n → Operator d) → Prop where
  | phase {W : Type} (e : Fin d ≃ (Fin n × Fin 2) × W) : Access (query e)
  | bit {W : Type} [DecidableEq W] [Fintype W] (e : Fin d ≃ (Fin n × Fin 2) × W) :
      Access (bitQuery e)

/-- Both representations are unitary and satisfy the one-call bound. -/
theorem access_rule {O : Fin n → Operator d} (h : Access O) :
    (∀ x, O x ∈ unitaryGroup (Fin d) ℂ) ∧ OneCall O := by
  cases h with
  | phase e => exact ⟨query_unitary e,query_call e⟩
  | bit e => exact ⟨bit_unitary e,bit_call e⟩

/-- Actual finite expectations attainable by exact procedures. The first
case is a finite Kraus tree. The second permits indefinitely many rounds
and arbitrary classical control, with no conditional bound on a null input. -/
inductive Achieves (p : Fin n → ℝ) : ℝ → Prop where
  | finite {D : ℕ} {O : Fin n → Operator D} (h : Access O) (a : Exact O) :
      Achieves p (average p (time a))
  | looping {D : ℕ} {O : Fin n → Operator D} (h : Access O)
      (a : Search O) (hf : risk a p ≠ ⊤) : Achieves p (risk a p).toReal

/-- Use the infimum, so the complexity definition requires no
unproved attainment theorem for unbounded adaptive algorithms. -/
def optimum (p : Fin n → ℝ) := sInf {r : ℝ | Achieves p r}

/-- Uniform comparison with every feasible cost. -/
theorem feasible_lower {p : Fin n → ℝ} (hp : IsProbDist n p) (hp' : Antitone p)
    {v : ℝ} (h : Achieves p v) : (adviceSqrtSum p-1)/2 ≤ v := by
  cases h with
  | finite h a => exact finite_lower (access_rule h).1 (access_rule h).2 a hp hp'
  | looping h a hf =>
    have hq := total_lower hp hp' (access_rule h).1 (access_rule h).2 a
    have hr := ENNReal.toReal_mono hf hq
    by_cases hh : 0 ≤ (adviceSqrtSum p - 1)/2
    · rwa [ENNReal.toReal_ofReal hh] at hr
    · exact (le_of_not_ge hh).trans ENNReal.toReal_nonneg

/-- A minimal physical workspace using the address and one response bit. -/
def basic (n : ℕ) : Layout n (n*2) :=
  finProdFinEquiv.symm.trans {
    toFun := fun p => (p,())
    invFun := Prod.fst
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The geometric loop itself supplies a feasible exact strategy. -/
def geometric (e : Layout n d) (z : Fin d) : Exact (query e) where
  strategy := Geometric.plan e z
  initial := column z (Ket z)
  normalized := by rw [column_mass,measureProb_univ (normalized_ket z)]
  valid := by
    intro x
    simpa [play,reward] using (Geometric.search e z x 1 0)

/-- The feasible costs are nonempty for each nonempty input list. -/
theorem attained (n : ℕ) (hn : 0<n) (p : Fin n → ℝ) :
    Achieves p (average p Geometric.latency) := by
  let z : Fin (n*2) := ⟨0,by omega⟩
  have he : time (geometric (basic n) z) = Geometric.latency := by
    funext x
    simpa [play,reward,time,geometric] using Geometric.search (basic n) z x 0 1
  rw [← he]
  exact .finite (.phase _) _

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
