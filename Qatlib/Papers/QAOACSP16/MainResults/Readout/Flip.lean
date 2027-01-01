/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Fourier.Characters
public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.CostState
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Parity of a simultaneous flip

The signed monomials in the truncated cost change sign on
exactly those clauses with an odd number of flipped sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Readout

open PredicateFour.CSPFamily PredicateFour.Typicality
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {V : Type} [DecidableEq V]

/-- Toggle the sites of the indicated subset. -/
def flip (F : Finset V) (x : V → Bool) (v : V) := if v ∈ F then !x v else x v

/-- An empty flip changes nothing. -/
theorem flip_empty (x : V → Bool) : flip ∅ x = x := by
  funext v
  simp [flip]

/-- A single extra spin can be flipped before the rest. -/
theorem flip_insert {v : V} {F : Finset V} (hv : v ∉ F) (x : V → Bool) :
    flip (insert v F) x = flip F (toggle v x) := by
  funext u
  by_cases h : u = v
  · subst u
    simp [flip,toggle,hv]
  · simp [flip,toggle,h]

/-- The highest character on a scope after one off-scope toggle. -/
theorem off_scope {v : V} {S : Finset V} (hv : v ∉ S) (x : V → Bool) :
    charFun S (toggle v x) = charFun S x := by
  exact Finset.prod_congr rfl fun u hu => congrArg sgn
    (Function.update_of_ne (show u ≠ v from fun h => hv (h ▸ hu)) _ _)

/-- The exact multiplier for any set of toggled qubits. -/
theorem char_flip (S F : Finset V) (x : V → Bool) :
    charFun S (flip F x) = (-1:ℝ)^(S ∩ F).card * charFun S x := by
  have h (v : V) : sgn (flip F x v) =
      (if v ∈ F then (-1:ℝ) else 1) * sgn (x v) := by
    by_cases hv : v ∈ F <;> simp [flip,hv]
  have he : S.filter (· ∈ F) = S ∩ F := by ext; simp
  simp only [charFun,h,Finset.prod_mul_distrib,← Finset.prod_filter,he,Finset.prod_const]

/-- Only odd intersections give a phase difference. -/
theorem flip_difference (S F : Finset V) (x : V → Bool) :
    charFun S x - charFun S (flip F x) =
      if Odd (S ∩ F).card then 2 * charFun S x else 0 := by
  rw [char_flip]
  rcases Nat.even_or_odd (S ∩ F).card with h|h
  · rw [h.neg_one_pow,ite_eq_right (Nat.not_odd_iff_even.mpr h),one_mul,sub_self]
  · rw [h.neg_one_pow,ite_eq_left h]
    ring

/-- On any subset of the measured support the parity test just
counts the number of Y factors selected in Eq. (4.5). -/
theorem inside {S F : Finset V} (h : F ⊆ S) : Odd (S ∩ F).card ↔ Odd F.card := by
  rw [Finset.inter_eq_right.mpr h]

end Qatlib.Papers.QAOACSP16.MainResults.Readout
