/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Confirm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual success and continuation probabilities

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
variable (e : Layout n d)

/-- Measure a candidate, verify it, and on failure invoke P on the
original start ket. -/
def verify (z : Fin d) (P : Plan n d) :=
  inspect (e z).1.1 id (confirm e z P)

private theorem single_site (φ : QState (Fin d)) (hφ : Normalized φ)
    (i : Fin d) (u v r : ℝ) :
    ∑ j, BornProb φ j * (v + if j=i then u else r) =
      v + MeasureProb φ {i} * u + (1-MeasureProb φ {i})*r := by
  have he (j : Fin d) : BornProb φ j * (v + if j=i then u else r) =
      BornProb φ j * (v+r) + if j=i then BornProb φ j * (u-r) else 0 := by
    by_cases h : j=i <;> simp [h]
    ring
  have h1 : ∑ j, BornProb φ j = 1 := measureProb_univ hφ
  simp only [he,sum_add_distrib,← sum_mul,h1,MeasureProb,sum_singleton]
  rw [sum_ite_eq',ite_eq_left (mem_univ i)]
  ring

/-- The stopping probability, remaining probability and verification
cost all come from the same executed tree. -/
theorem verify_rule (x : Fin n) (P : Plan n d) (z : Fin d)
    {φ : QState (Fin d)} (hφ : Normalized φ) (u v : ℝ) :
    let p := MeasureProb φ {slot e x}
    play (query e x) (verify e z P) z φ x u v =
      v + p*u + (1-p)*play (query e x) P z (Ket z) x u v := by
  rw [verify,inspect_value (query_unitary e x)]
  simp only [id_eq,confirm_rule]
  exact single_site _ hφ _ _ _ _

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
