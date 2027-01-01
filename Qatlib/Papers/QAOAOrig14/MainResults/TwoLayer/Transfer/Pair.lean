/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Phase
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Two-spin indices for a single site history

The first component is always the bra bit. The final bit is shared by
the bra and the ket, as required by the measured observable.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

namespace Transfer

open Definitions
open Message (spin middle left right)
open scoped ComplexConjugate

open Complex (I)

/-- One local pair of bra and ket bits. -/
abbrev Index := Bool × Bool

/-- Diagonal index labeled by the ket bit. -/
abbrev same (x : Bool) : Index := (x,x)

/-- Off-diagonal index labeled by the ket bit. -/
abbrev opposite (x : Bool) : Index := (!x,x)

/-- Split a complete matrix sum into its two diagonals. -/
theorem sum_index (f : Index → ℂ) :
    ∑ a, f a = (∑ x, f (same x)) + ∑ x, f (opposite x) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,same,opposite,Bool.not_true,Bool.not_false]
  ring

/-- The matrix entries for the identity readout. -/
def one (a : Index) : ℂ := if a.1 = a.2 then 1 else 0

/-- The Pauli Z entries. -/
def z (a : Index) : ℂ := one a * spin a.2

/-- The Pauli X entries. -/
def x (a : Index) : ℂ := if a.1 = a.2 then 0 else 1

/-- The Pauli Y entries in the chosen ket convention. -/
def y (a : Index) : ℂ := I * spin a.2 * x a

/-- Phase for two indices at an edge. -/
def factor (γ : ℝ) (a b : Index) := phase γ a.1 a.2 b.1 b.2

/-- Paired mixing coefficients from the first index to the second. -/
def mix (β : ℝ) (a b : Index) := q β a.1 b.1 * q (-β) b.2 a.2

/-- Index at the first cost gate. -/
def before (a : Bits 2) : Index := (a 0, a 4)

/-- Index at the second cost gate. -/
def after (a : Bits 2) : Index := (a 1, a 3)

/-- Assemble the two intermediate pairs and the measured bit. -/
def history (a b : Index) (j : Bool) : Bits 2 := ![a.1,b.1,j,b.2,a.2]

/-- Independent summation over the two pairs and final bit enumerates
each site history exactly once. -/
theorem history_sum (F : Bits 2 → ℂ) :
    ∑ a, F a = ∑ b : Index, ∑ c : Index, ∑ j, F (history b c j) := by
  let e : Index × Index × Bool ≃ Bits 2 :=
    ⟨fun t => history t.1 t.2.1 t.2.2,
      fun a => (before a,after a,a 2),fun _ => rfl,
      by intro a;funext i;fin_cases i <;> rfl⟩
  rw [← e.sum_comp F,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The complete weight of a pair of mixing layers on one site. -/
theorem history_weight (β : Fin 2 → ℝ) (a b : Index) (j : Bool) :
    f β (history a b j) = (1/2 : ℂ) *
      (mix (β 0) a b * mix (β 1) b (same j)) := by
  rw [Message.paired,Fin.prod_univ_two]
  rfl

/-- Each site interaction factors independently over the two cost times. -/
theorem link_factors (γ : Fin 2 → ℝ) (a b : Bits 2) :
    link γ a b = factor (γ 0) (before a) (before b) * factor (γ 1) (after a) (after b) :=
  rfl

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
