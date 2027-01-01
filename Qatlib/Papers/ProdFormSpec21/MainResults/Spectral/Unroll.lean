/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Circuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Inlining the repeated controlled layers into every QPE query
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Foundations.QueryWordCore.Circuit

/-- Replace every query in a chronological QPE word with
the same concrete implementation. -/
def unroll (block : Circuit ι) : Circuit ι → Circuit ι
  | [] => []
  | Step.gate F :: rest => Step.gate F :: unroll block rest
  | Step.query :: rest => block ++ unroll block rest

omit [Fintype ι] [DecidableEq ι] in
/-- The number of charged gates includes all gates of all
query implementations. -/
theorem unroll_cost (block word : Circuit ι) :
    GateCount (unroll block word) = GateCount word + QueryCount word*GateCount block ∧
    QueryCount (unroll block word) = QueryCount word*QueryCount block := by
  induction word with
  | nil => simp [unroll]
  | cons a w ih =>
    cases a <;> simp [unroll,gateCount_append,queryCount_append,ih,add_mul,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

/-- A unitary implementation in a unitary host remains a
unitary circuit. -/
theorem unroll_unitary {block word : Circuit ι}
    (hb : IsUnitaryCircuit block) (hw : IsUnitaryCircuit word) :
    IsUnitaryCircuit (unroll block word) := by
  induction word with
  | nil => exact isUnitaryCircuit_nil
  | cons a w ih =>
    cases a <;> simp only [unroll,isUnitaryCircuit_gate,isUnitaryCircuit_query,
      isUnitaryCircuit_append] at hw ⊢
    · exact ⟨hw.1,ih hw.2⟩
    exact ⟨hb,ih hw⟩

/-- Replacing queries preserves execution on every input
state when the implementation realizes the oracle matrix. -/
theorem unroll_run {block : Circuit ι}
    (hb : ∀ v, Run 1 block v = ApplyGate U v) (word : Circuit ι) (v : QState ι) :
    Run 1 (unroll block word) v = Run U word v := by
  induction word generalizing v with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [unroll,run_append,hb,ih]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
