/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.IntegerTable
public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.RowBudget

@[expose] public section

/-!
# Circuit generation from only the realized Boolean tables

The input data for one run are scopes, table contents, a row and
two angles. No prior probabilities or unobserved tables enter the
word. The Fourier numerator for each clause is calculated once
per row and can be reused for every repetition.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Table

open Trial Estimate
open PredicateFour.CSPFamily
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V : Type} [DecidableEq V] {m k : ℕ} (H : Fin m → Finset V)

/-- Realized numerator divided by its power-of-two denominator. -/
def coefficient (q : Tables H) (t : Fin (2^k)) (i : Fin m) : ℝ :=
  (numerator (H i) (Rows.entry (H i) t) (q i) : ℝ) / 2^(H i).card

/-- Number of truth-table entries in the numerator of one selected
term per clause. -/
def reads := ∑ i, Fintype.card (H i → Bool)

/-- The total number of accesses needed by all the numerators
across the 2ᵏ rows is at most m times 4ᵏ. -/
theorem reads_le (hw : ∀ i, (H i).card ≤ k) : 2^k * reads H ≤ m * 4^k := by
  have hi (i) : Fintype.card (H i → Bool) ≤ 2^k := by
    rw [size]
    exact Nat.pow_le_pow_right (by decide) (hw i)
  have hs : reads H ≤ m*2^k :=
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i).trans_eq (by simp)
  exact (Nat.mul_le_mul_left (2^k) hs).trans_eq
    (by rw [Nat.mul_left_comm,← Nat.mul_pow])

variable [Fintype V]

/-- Compile a one-layer circuit from local tables and real angles. -/
def compile (q : Tables H) (t : Fin (2^k)) (β γ : ℝ) : List (Step (V → Bool)) :=
  Gates.prepare Finset.univ.toList ++
    ((List.finRange m).flatMap (fun i =>
      Gates.listed (coefficient H q t i) γ (Rows.entry (H i) t).toList) ++
      Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.mixerWord β Finset.univ)

variable {P : Type} [Fintype P] [DecidableEq P] {F : CSPFamily V P}
variable (hn : ∀ i, (F.scope i).Nonempty)
variable {q : ∀ i, P → (F.scope i → Bool) → Bool}
variable (he : Trial.implements F (read F q))
include he

/-- Local integer counts generate the correct signed angle on
each support of the row. -/
theorem correct (ω : Fin F.m → P) (t : Fin (2^k)) (i : Fin F.m) :
    coefficient F.scope (fun j => q j (ω j)) t i = (Rows.row F hn t).drive.amplitude i (ω i) :=
  exact_value F q he i (ω i) ((Rows.row F hn t).inside i)

/-- Compiling the given tables produces precisely the gate word
certified by the circuit analysis. -/
theorem compile_eq (ω : Fin F.m → P) (t : Fin (2^k)) (β γ : ℝ) :
    compile F.scope (fun i => q i (ω i)) t β γ =
      Gates.program (Rows.row F hn t).drive ω β γ := by
  unfold compile Gates.program Gates.costWord
  simp_rw [correct hn he ω t]
  rfl

/-- True shot probabilities for every circuit generated from
the local tables alone. -/
theorem measurement (ω : Fin F.m → P) (t : Fin (2^k)) (β γ : ℝ) (x : V → Bool) :
    ‖Run 1 (compile F.scope (fun i => q i (ω i)) t β γ) (Gates.zero V) x‖^2 =
      (Rows.laws hn ω β γ t).prob x := by
  rw [compile_eq hn he]
  exact Rows.circuit hn ω β γ t x

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Table
