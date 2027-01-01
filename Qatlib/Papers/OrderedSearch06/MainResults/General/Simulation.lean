/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Equation

@[expose] public section

/-!
# Equal-query simulation between the two phase conventions of Section II A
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

open Qatlib.Concepts.OrderedOracle
open Qatlib.Papers.OrderedSearch06.OracleSymmetry

/-- After each comparison insert one fixed diagonal sign gate. -/
def convert (U : Matrix ι ι ℂ) : Circuit ι → Circuit ι
  | [] => []
  | Step.query :: C => Step.query :: Step.gate U :: convert U C
  | Step.gate A :: C => Step.gate A :: convert U C

/-- The conversion preserves queries and adds exactly one gate per query. -/
theorem convert_counts (U : Matrix ι ι ℂ) (C : Circuit ι) :
    QueryCount (convert U C) = QueryCount C ∧
    GateCount (convert U C) = GateCount C + QueryCount C := by
  induction C with
  | nil => simp [convert]
  | cons s C ih => cases s <;> simp [convert,ih.1,ih.2] <;> omega

variable [Fintype ι]

/-- A pointwise gate identity suffices for the complete circuit,
including all workspace amplitudes and every possible initial state. -/
theorem conversion (U O P : Matrix ι ι ℂ)
    (h : ∀ ψ, ApplyGate U (ApplyGate O ψ) = ApplyGate P ψ)
    (C : Circuit ι) (ψ : QState ι) : Run O (convert U C) ψ = Run P C ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons s C ih => cases s <;> simp [convert,ih,h]

/-- The extra gate is legal for every occurrence. -/
theorem convert_unitary [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {C : Circuit ι} (h : IsUnitaryCircuit C) : IsUnitaryCircuit (convert U C) := by
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons s C ih =>
    cases s <;> simp [convert,hU] at h ⊢
    · exact ⟨h.1,ih h.2⟩
    · exact ih h

variable [NeZero n]

/-- The original comparison function on the folded address. The choice
of half is an extra work bit ignored by the oracle. -/
def original (j : Fin n) : Matrix (Fin (2*n)) (Fin (2*n)) ℂ :=
  Matrix.diagonal (fun i => (paperF j.val (halfLabel (NeZero.pos n) i).val : ℂ))

/-- The known sign of the second half as a single input-independent unitary. -/
def correction (n : ℕ) : Matrix (Fin (2*n)) (Fin (2*n)) ℂ :=
  Matrix.diagonal polarity

/-- Unitarity is independent of the threshold. -/
theorem correction_unitary (n : ℕ) :
    correction n ∈ Matrix.unitaryGroup (Fin (2*n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,correction,Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext i
  rw [mul_comm]
  exact phase_star (polarity_norm i)

/-- One query in either convention, followed by the same gate, acts
as one query in the other convention. -/
theorem switch (j : Fin n) (ψ : QState (Fin (2*n))) :
    ApplyGate (correction n) (ApplyGate (original j) ψ) = ApplyGate (paperOracle j) ψ ∧
    ApplyGate (correction n) (ApplyGate (paperOracle j) ψ) = ApplyGate (original j) ψ := by
  rw [paper_phase,correction,original,oracle]
  simp only [applyGate_diagonal]
  constructor <;> funext i <;>
    simp only [sign,Fin.lt_def,paperF,polarity,Int.ofNat_lt] <;>
    split_ifs <;> norm_num

/-- Exact equality of both simulations on any input and initial state,
with the same simulation circuit for all hidden thresholds. -/
theorem simulate (C : Circuit (Fin (2*n))) (hc : IsUnitaryCircuit C) :
    let D := convert (correction n) C
    IsUnitaryCircuit D ∧ QueryCount D = QueryCount C ∧
    GateCount D = GateCount C + QueryCount C ∧
    ∀ j : Fin n, ∀ ψ, Run (original j) D ψ = Run (paperOracle j) C ψ ∧
      Run (paperOracle j) D ψ = Run (original j) C ψ :=
  ⟨convert_unitary (correction_unitary n) hc,(convert_counts _ _).1,(convert_counts _ _).2,
    fun j ψ => ⟨conversion _ _ _ (fun v => (switch j v).1) C ψ,
      conversion _ _ _ (fun v => (switch j v).2) C ψ⟩⟩

end Qatlib.Papers.OrderedSearch06.MainResults.General
