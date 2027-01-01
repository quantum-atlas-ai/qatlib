/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.GroundDBrak24.MainResults.RbsNetwork
import Mathlib.Tactic.Ring

/-!
# Parameter-shift evaluation counts for Eq. (43)

[GroundDBrak24], Appendix IX, charges two shifted evaluations per
independent one-qubit rotation in the hardware-efficient circuit and
four evaluations per tied beam-splitter parameter. We count the circuits
of the two schedules. The choice of shift and the gradient identity
are separate from this accounting.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.ShiftBudget

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CostModels.Reflection (count pair count_append)
open Qatlib.Concepts.UnitaryApprox.RotationGates (ry ry_unitary)
open BondEdges BondCZ AddressedRbs RbsNetwork

variable {n p e : ℕ}

/-- One addressed rotation per parameter, followed by a fixed list of
controlled-Z edges. A true axis bit selects Y and a false bit selects Z. -/
abbrev Layout (n p : ℕ) := Fin p → Fin n × Bool × List (Edge n)

/-- Emit a site rotation and its controlled-Z layer. -/
def stage (x : Fin n × Bool × List (Edge n)) (θ : ℝ) : List (ReflectionGate n) :=
  .inl (x.1, if x.2.1 then ry θ else Rz θ) :: x.2.2.flatMap czWord

private theorem entanglers (es : List (Edge n)) :
    reflectionLegal (es.flatMap czWord) ∧ count pair (es.flatMap czWord) = es.length := by
  induction es with
  | nil => simp [reflectionLegal, count]
  | cons a es ih =>
    have h := cz_execution a
    rw [List.flatMap_cons, reflectionLegal_append, count_append, ih.2, h.2.1,
      List.length_cons, Nat.add_comm]
    exact ⟨⟨h.1, ih.1⟩,rfl⟩

private theorem stage_spec (x : Fin n × Bool × List (Edge n)) (θ : ℝ) :
    reflectionLegal (stage x θ) ∧ count pair (stage x θ) = x.2.2.length := by
  obtain ⟨hl,hc⟩ := entanglers x.2.2
  refine ⟨?_,?_⟩
  · rw [stage, reflectionLegal, List.forall_mem_cons]
    exact ⟨by cases x.2.1 <;>
      simp [reflectionGateLegal, rz_unitary, ry_unitary], hl⟩
  · simpa only [stage, count, List.map_cons, List.sum_cons, pair, zero_add] using hc

/-- Full addressed hardware-efficient program in chronological order. -/
def hardwareWord (L : Layout n p) (θ : Fin p → ℝ) : List (ReflectionGate n) :=
  (List.ofFn fun i => stage (L i) (θ i)).flatten

/-- All actual rotation angles give legal circuits with a common pair count. -/
theorem hardware_layout (L : Layout n p) (θ : Fin p → ℝ) :
    reflectionLegal (hardwareWord L θ) ∧
      count pair (hardwareWord L θ) = ∑ i, (L i).2.2.length := by
  induction p with
  | zero => simp [hardwareWord, reflectionLegal, count]
  | succ p ih =>
    have ht := ih (fun i => L i.succ) (fun i => θ i.succ)
    have hs := stage_spec (L 0) (θ 0)
    unfold hardwareWord at ht ⊢
    rw [List.ofFn_succ, List.flatten_cons, reflectionLegal_append, count_append,
      Fin.sum_univ_succ, hs.2, ht.2]
    exact ⟨⟨hs.1,ht.1⟩,rfl⟩

/-- Use the actual CZ instruction list as the cost currency. -/
theorem hardware_cz (L : Layout n p) (θ : Fin p → ℝ) :
    czCount (translate (hardwareWord L θ)) = ∑ i, (L i).2.2.length := by
  obtain ⟨hl,hc⟩ := hardware_layout L θ
  exact (translate_spec hl).2.2.1.trans hc

/-- Shift one parameter of an epoch in either of the two directions. -/
def trialAngles (θ : Fin e → Fin p → ℝ) (δ : ℝ) (trial : Fin e × Fin p × Fin 2)
    (i : Fin p) : ℝ :=
  θ trial.1 i + if i = trial.2.1 then (if trial.2.2 = 0 then δ else -δ) else 0

/-- The hardware-efficient schedule visits every epoch and parameter
with both signs of the shift. -/
def hardwareCost (L : Layout n p) (θ : Fin e → Fin p → ℝ) (δ : ℝ) : ℕ :=
  ∑ trial, czCount (translate (hardwareWord L (trialAngles θ δ trial)))

/-- Equation (43) for the two-evaluation schedule, using the actual
compiled circuit size at any final parameter values. -/
theorem hardware_training (L : Layout n p) (θ : Fin e → Fin p → ℝ) (δ : ℝ)
    (final : Fin p → ℝ) :
    hardwareCost L θ δ = 2 * p * e * czCount (translate (hardwareWord L final)) := by
  simp only [hardwareCost, hardware_cz, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

/-- Equation (43) for the four-evaluation tied RBS schedule, with the
gate size of the same ten-site network interpreted on the register. -/
theorem rbs_training (layers epochs : ℕ) (θ : ℕ → ℝ) (δ : ℝ) :
    CzAccounting.vqeCost 10 epochs (CzAccounting.warmRbsWord 10 layers) θ δ =
      4 * (tenEdges layers).length * epochs *
        czCount (translate (warm (tenEdges layers) θ)) := by
  have hl := congrArg List.length (ten_addresses layers)
  rw [List.length_map] at hl
  rw [CzAccounting.vqe_cost_eq, hl, (warm_execution _ _).cz.2.1, hl]

end Qatlib.Papers.GroundDBrak24.MainResults.ShiftBudget
