/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Response

@[expose] public section

/-!
# Exact query lower bounds for Boolean comparison oracles on arbitrary workspace
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.General

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

variable [DecidableEq ι]

/-- Surround each query by a change of basis on its response qubit. -/
def changeBasis : Circuit (ι × Bool) → Circuit (ι × Bool)
  | [] => []
  | Step.gate U :: C => Step.gate U :: changeBasis C
  | Step.query :: C =>
    Step.gate (responseGate ι) :: Step.query :: Step.gate (responseGate ι) :: changeBasis C

/-- Each response conversion costs two fixed unitaries and no extra comparisons. -/
theorem basis_counts (C : Circuit (ι × Bool)) :
    QueryCount (changeBasis C) = QueryCount C ∧
    GateCount (changeBasis C) = GateCount C + 2 * QueryCount C := by
  induction C with
  | nil => simp [changeBasis]
  | cons s C ih => cases s <;> simp [changeBasis,ih.1,ih.2] <;> omega

variable [Fintype ι]

/-- Unitarity is preserved on the entire response and workspace register. -/
theorem basis_unitary {C : Circuit (ι × Bool)} (h : IsUnitaryCircuit C) :
    IsUnitaryCircuit (changeBasis C) := by
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons s C ih =>
    cases s <;> simp [changeBasis,response_unitary] at h ⊢
    · exact ⟨h.1,ih h.2⟩
    · exact ih h

variable [NeZero n]

/-- Full state equality for all inputs, with a potentially entangled response. -/
theorem bit_run (a : ι → Fin n) (j : Fin n) (C : Circuit (ι × Bool)) (ψ : QState (ι × Bool)) :
    Run (oracle (address a) (fun _ => 1) j) (changeBasis C) ψ =
      Run (BitOracleOn (fun i => decide (a i < j))) C ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons s C ih => cases s <;> simp [changeBasis,ih,response]

/-- An address may occur on arbitrarily many workspace labels. Even
with a Boolean answer register, exact search implies SDP feasibility. -/
theorem bit_necessary (a : ι → Fin n) {E : Fin n → Finset (ι × Bool)} (hd : Separated E)
    (h : FixedSpaceQueryUpperBound
      (fun j : Fin n => BitOracleOn (fun i => decide (a i < j))) E 0 k) :
    PaperSDP n k := by
  obtain ⟨he,_,C,ψ,hu,hp,hq,hsol⟩ := h
  have hs : ∀ _ : ι × Bool, ‖(1:ℂ)‖ = 1 := by simp
  refine necessary (address a) (s := fun _ => 1) hs hd ⟨he,oracle_unitary _ hs,
    changeBasis C,ψ,basis_unitary hu,hp,(basis_counts C).1.le.trans hq,?_⟩
  intro j
  rw [bit_run]
  exact hsol j

/-- The certified lower bounds through five queries hold for XOR comparison
access without requiring an initially clean answer bit. -/
theorem bit_lower (a : ι → Fin n) {E : Fin n → Finset (ι × Bool)} (hd : Separated E) :
    FixedSpaceQueryLowerBound
      (fun j : Fin n => BitOracleOn (fun i => decide (a i < j))) E 0 (cost n) := by
  refine ⟨⟨le_rfl,zero_lt_one⟩,fun _ => bitOracleOn_unitary _,?_⟩
  intro C ψ hu hp hsol
  exact minimum (bit_necessary a hd
    ⟨⟨le_rfl,zero_lt_one⟩,fun _ => bitOracleOn_unitary _,C,ψ,hu,hp,le_rfl,hsol⟩)

end Qatlib.Papers.OrderedSearch06.MainResults.General
