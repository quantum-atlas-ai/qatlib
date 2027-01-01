/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Verifying the candidate and resuming at a clean register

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

/-- An active label whose checked response is zero has passed the test. -/
def verdict (P : Plan n d) (i j : Fin d) :=
  if (e i).1.2=1 ∧ (e j).1.2=0 then answer (e i).1.1 else P

/-- No active false positive and no missed active mark are possible. -/
theorem verdict_rule (x : Fin n) (P : Plan n d) (i : Fin d) :
    verdict e P i (toggle e x i) = if i=slot e x then answer x else P := by
  have ht : ((e i).1.2=1 ∧ (e (toggle e x i)).1.2=0) ↔ i=slot e x := by
    rw [slot_eq,toggle,e.apply_symm_apply]
    by_cases ha : x=(e i).1.1 <;> by_cases hb : (e i).1.2=1 <;> simp [ha,hb]
  rw [verdict]
  by_cases h : i=slot e x
  · rw [ite_eq_left (ht.mpr h),ite_eq_left h,← ((slot_eq e i x).mp h).1]
  · rw [ite_eq_right (mt ht.mp h),ite_eq_right h]

/-- Save the measured label i. Run the two basis changes and the
membership query. Restore z before the verdict's continuation. -/
def confirm (z : Fin d) (P : Plan n d) (i : Fin d) :=
  prepend (check e) (check_legal e).1
    (inspect (e z).1.1 (fun _ => z) (verdict e P i))

/-- Testing an actual candidate costs one query, then either reports
the marked label or invokes the original continuation from z. -/
theorem confirm_rule (x : Fin n) (P : Plan n d) (i z : Fin d) (u v : ℝ) :
    play (query e x) (confirm e z P i) z (Ket i) x u v =
      v + if i=slot e x then u else play (query e x) P z (Ket z) x u v := by
  have h : play (query e x) (answer x) z (Ket z) x u v = u := by
    change reward _ (.halt false) (fun _ _ => x) _ _ _ _ = _
    rw [final_value,column_mass,measureProb_univ (normalized_ket _)]
    simp
  rw [confirm,proceeded (query_unitary e x) _ _ _ _ (normalized_ket _),
    (check_legal e).2.1,checked,read_ket (query_unitary e x),verdict_rule]
  by_cases hx : i=slot e x <;> simp [hx,h]

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
