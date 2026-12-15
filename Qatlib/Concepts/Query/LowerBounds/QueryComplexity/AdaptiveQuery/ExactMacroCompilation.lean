/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.AdaptiveQueryPurification

/-!
# Exact macro budgets for deferred observations

A well-formed finite partition/projective tree over the workspace bit oracle admits a single
unitary word for all inputs and initial states. It records each terminal branch in its own
history slot, using one padded query per query layer and one advancement gate after each layer.
Gate counts are for arbitrary workspace unitaries, including history-coordinate transports.
-/

@[expose] public section

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Concepts.QueryComplexity.AdaptiveQuery

variable {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- The fixed word stores every unnormalized terminal branch in enumeration order, pads the
unused slots with zero, and uses exactly one initial macro and three macros per paid query. -/
theorem observed_full_history_exact_macro_cost
    (P : ObservedCircuit ((Fin n × Bool) × W)) (hP : observedWellFormed P) :
    ∃ C : Circuit ((Fin n × Bool) × (W × Fin (observedTreeNodes P + 1) × Bool)),
      IsUnitaryCircuit C ∧ QueryCount C = observedQueryDepth P ∧
      GateCount C = 1 + 3 * observedQueryDepth P ∧
      ∀ (f : Fin n → Bool) (ψ : QState ((Fin n × Bool) × W)),
        let ts := observedTraces (workspaceBitOracle (W := W) f) P ψ
        ts.length ≤ observedTreeNodes P + 1 ∧
        ∀ x, Run (workspaceBitOracle f) C (deferredObservedInput ψ) x =
          (ts.getD x.2.2.1.val (emptyObservedTrace _)).state (x.1, x.2.1) / Real.sqrt 2 := by
  let R := observedTreeNodes P
  let e := adaptiveHistorySlots P
  let blank : Fin (R + 1) := 0
  obtain ⟨U₀, hU₀, hinit⟩ := adaptiveFrontierInitial_transport P hP blank (e 0)
  have htrans (j : ℕ) := adaptiveFrontierLayer_transport P hP j (e j) (e (j + 1))
  choose U hU hstep using htrans
  let active j := adaptiveEmbeddedActive (e j) (adaptiveFrontierActive P j)
  let d := observedQueryDepth P
  let C := adaptiveFrontierLayerWord U₀ U active d
  obtain ⟨hc, hq, hg⟩ := adaptiveFrontierLayerWord_cost U₀ U active hU₀ hU d
  refine ⟨C, hc, hq, hg, ?_⟩
  intro f ψ
  have hlen := congrArg List.length
    (adaptiveFrontierEnumeration_final (workspaceBitOracle (W := W) f) P d le_rfl ψ)
  simp only [List.length_map, adaptiveFrontierEnumeration_length] at hlen
  constructor
  · rw [← hlen]
    exact (adaptiveFrontier_card_le_nodes P d).trans (Nat.le_succ R)
  · intro x
    have hblank : deferredObservedInput (R := R) ψ =
        (fun y => if y.2.2.1 = blank then ψ (y.1, y.2.1) / Real.sqrt 2 else 0) := by
      funext y
      have h : y.2.2.1.val = 0 ↔ y.2.2.1 = blank :=
        ⟨fun hz => Fin.ext hz, congrArg Fin.val⟩
      simp [deferredObservedInput, h]
    have hr := run_adaptiveFrontierLayerWord P e blank U₀ U hinit hstep f ψ d
    rw [← hblank] at hr
    change Run (workspaceBitOracle f) C (deferredObservedInput ψ) x = _
    rw [show C = adaptiveFrontierLayerWord U₀ U _ d from rfl, hr]
    exact congrArg (fun z : ℂ => z / Real.sqrt 2)
      (adaptiveFrontier_final_coordinate (workspaceBitOracle (W := W) f) P ψ
        ((x.1, x.2.1), x.2.2.1))

/-- The full-history word preserves the acceptance probability after final history readout,
with its query count and macro count fixed before the input oracle is supplied. -/
theorem observed_acceptance_exact_macro_cost
    (P : ObservedCircuit ((Fin n × Bool) × W)) (hP : observedWellFormed P) :
    ∃ C : Circuit ((Fin n × Bool) × (W × Fin (observedTreeNodes P + 1) × Bool)),
      IsUnitaryCircuit C ∧ QueryCount C = observedQueryDepth P ∧
      GateCount C = 1 + 3 * QueryCount C ∧
      ∀ (f : Fin n → Bool) (ψ : QState ((Fin n × Bool) × W)),
        MeasureProb (Run (workspaceBitOracle f) C (deferredObservedInput ψ))
          (adaptiveObservedHistoryEvent P (observedTreeNodes P)) =
          observedAcceptance (workspaceBitOracle f) P ψ := by
  obtain ⟨C, hc, hq, hg, hrun⟩ := observed_full_history_exact_macro_cost P hP
  refine ⟨C, hc, hq, by rw [hq, hg], fun f ψ => ?_⟩
  exact observed_full_history_acceptance_transport P (observedTreeNodes P) C f ψ
    (hrun f ψ).1 (hrun f ψ).2

end Qatlib.Concepts.QueryComplexity.AdaptiveQuery
