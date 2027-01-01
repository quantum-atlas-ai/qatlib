/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.VerifierAccuracy

@[expose] public section

/-!
# Born probability of a coherent recheck

The verifier runs on the address found in the previous output. We
retain every fresh record. Conditional on a basis record, the new
majority has exactly the stated distribution, even if earlier
workspaces are entangled [HoyerMoscaDeWolf2003, Section 3].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {X I W Y Z : Type} [Fintype W] [DecidableEq W] {V : Verifier X I W}

namespace Experiment

variable (P : Experiment V Y) (a : Y → I) (d : ℕ)

/-- Append a fresh majority test controlled by the address function a.
The answer is an additional Boolean readout of the joint record. -/
def recheck : Experiment V (Y × Bool) where
  Record := P.Record × (Fin (samples d) → W)
  seed := (P.seed, fun _ => V.blank)
  run := fun x =>
    controlledBlock (fun r => parallelCheck (samples d) (V.gate x (a (P.read r)))) *
      TensorGate (P.run x) (1 : Gate (Fin (samples d) → W))
  read := fun r => (P.read r.1, majority V.answer r.2)
  calls := P.calls + samples d
  circuit := by
    have hu := P.circuit.tensor (.free (1 : Gate (Fin (samples d) → W)) (unitaryGroup _ ℂ).one_mem)
    have hh := (Uses.batch (V := V) (fun r => a (P.read r)) (samples d)).mul hu
    rwa [Nat.add_zero, Nat.add_comm] at hh

/-- The complete joint state has the old record amplitude times the fresh
checker amplitudes for the selected candidate. -/
theorem recheck_state (x : X) (r : P.Record) (y : Fin (samples d) → W) :
    (P.recheck a d).state x (r,y) = P.state x r * V.record x (a (P.read r)) d y :=
  fresh_entry (fun r => parallelCheck (samples d) (V.gate x (a (P.read r)))) (P.run x)
    r P.seed y (fun _ => V.blank)

/-- Joint probability of an old event and a positive recheck, as a weighted
sum of the address-dependent majority probabilities. -/
theorem recheck_joint (x : X) (b : Y → Bool) :
    (P.recheck a d).prob x (fun z => b z.1 && z.2) =
      ∑ r : P.Record, (if b (P.read r) then ‖P.state x r‖ ^ 2 else 0) *
        V.accept x (a (P.read r)) d := by
  change (∑ z : P.Record × (Fin (samples d) → W), if b (P.read z.1) && majority V.answer z.2
    then ‖(P.recheck a d).state x z‖ ^ 2 else 0) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold Verifier.accept mass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [P.recheck_state, norm_mul, mul_pow]
  cases b (P.read r) <;> cases majority V.answer y <;> simp

/-- A two-sided bound on the rates of accepted branches transfers to
the event's joint mass with the new verifier success. -/
theorem recheck_bounds (x : X) (b : Y → Bool) {l u : ℝ}
    (h : ∀ y, b y → l ≤ V.accept x (a y) d ∧ V.accept x (a y) d ≤ u) :
    P.prob x b * l ≤ (P.recheck a d).prob x (fun z => b z.1 && z.2) ∧
    (P.recheck a d).prob x (fun z => b z.1 && z.2) ≤ P.prob x b * u := by
  rw [P.recheck_joint]
  unfold prob mass
  rw [Finset.sum_mul, Finset.sum_mul]
  constructor
  · refine Finset.sum_le_sum fun r _ => ?_
    by_cases hb : b (P.read r)
    · rw [ite_eq_left hb]
      exact mul_le_mul_of_nonneg_left (h _ hb).1 (sq_nonneg _)
    simp [hb]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hb : b (P.read r)
  · rw [ite_eq_left hb]
    exact mul_le_mul_of_nonneg_left (h _ hb).2 (sq_nonneg _)
  simp [hb]

end Experiment

end Qatlib.Papers.BndErrSearch03.MainResults.Search
