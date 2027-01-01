/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Average cost with zero-probability inputs and infinite branches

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

namespace Progress
variable {n d : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ENNReal Topology
open Filter


variable {O : Fin n → Operator d}

/-- Average over the actual execution, with extended expectations so
that a null-probability label can have infinite conditional cost. -/
def risk (a : Search O) (p : Fin n → ℝ) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (p i) * expense a i

private theorem part {a : Search O} {p : Fin n → ℝ}
    (h : risk a p ≠ ⊤) (x : Fin n) :
    ENNReal.ofReal (p x) * expense a x ≠ ⊤ :=
  ne_top_of_le_ne_top h (single_le_sum
    (f := fun i => ENNReal.ofReal (p i) * expense a i) (fun _ _ => zero_le)
    (mem_univ x))

/-- A finite average controls the conditional expected cost at every
positive-weight location. -/
theorem supported {a : Search O} {p : Fin n → ℝ}
    (h : risk a p ≠ ⊤) {x : Fin n} (hx : 0 < p x) : expense a x ≠ ⊤ := by
  intro ht
  have he := part h x
  exact he (by rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hx).ne'])

/-- The ordinary finite average is recovered on every integrable run. -/
theorem finite_risk {a : Search O} {p : Fin n → ℝ}
    (hp : IsProbDist n p) (h : risk a p ≠ ⊤) :
    (risk a p).toReal = average p (fun x => (expense a x).toReal) := by
  rw [risk,ENNReal.toReal_sum (fun x _ => part h x)]
  exact sum_congr rfl fun i _ => by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp.1 i)]

/-- Lower bound on the actual expectation of any exact instrument
machine, including those with infinite mean cost. -/
theorem total_lower {p : Fin n → ℝ} (hp : IsProbDist n p) (hp' : Antitone p)
    (ho : ∀ x, O x ∈ unitaryGroup (Fin d) ℂ) (hf : OneCall O)
    (a : Search O) :
    ENNReal.ofReal ((adviceSqrtSum p - 1)/2) ≤ risk a p := by
  by_cases h : risk a p = ⊤
  · rw [h]
    exact le_top
  have hc (x) (hx : 0 < p x) : expense a x ≤ ENNReal.ofReal (expense a x).toReal :=
    (ENNReal.ofReal_toReal (supported h hx)).symm.le
  have he := advice hp hp' ho hf a (fun _ => ENNReal.toReal_nonneg) hc
  rw [← finite_risk hp h] at he
  exact (ENNReal.ofReal_le_ofReal he.1).trans_eq (ENNReal.ofReal_toReal h)

/-- Instantiation on a physical address and binary response register. -/
theorem phase_lower {W : Type} (e : Fin d ≃ (Fin n × Fin 2) × W)
    {p : Fin n → ℝ} (hp : IsProbDist n p) (hp' : Antitone p)
    (a : Search (query e)) :
    ENNReal.ofReal ((adviceSqrtSum p - 1)/2) ≤ risk a p :=
  total_lower hp hp' (query_unitary e) (query_call e) a

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
