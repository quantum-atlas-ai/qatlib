/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Geometric intervals from the actual loop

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

namespace Geometric

/-- A fixed geometric growth ratio, independent of the input size. -/
abbrev Ratio := {b : ℝ // 1 < b}

/-- Choice singled out for the explicit numerical bound. -/
def euler : Ratio := ⟨Real.exp 1, Real.one_lt_exp_iff.mpr one_pos⟩

namespace Family
variable (b : Ratio)

/-- The intended block length in Algorithm 1 at any fixed ratio greater than one. -/
def width (j : ℕ) := ⌊b.val ^ j⌋₊

/-- Number of positions passed at the start of round j, before clipping. -/
def offset (j : ℕ) := ∑ i ∈ Finset.range j, width b i

/-- Intersection with the input register clips the final block. -/
def block (n j : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => offset b j ≤ i.val ∧ i.val < offset b (j+1))

/-- The end of one block immediately precedes the start of the next. -/
theorem advance (j : ℕ) : offset b (j+1) = offset b j + width b j := sum_range_succ _ _

/-- Every intended block has positive length. -/
theorem nonempty_width (j : ℕ) : 1 ≤ width b j :=
  Nat.le_floor (by
    rw [Nat.cast_one]
    exact one_le_pow₀ b.property.le)

/-- The unlimited sequence of starting points is strictly increasing. -/
theorem ordered : StrictMono (offset b) :=
  strictMono_nat_of_lt_succ fun i => by
    rw [advance]
    exact Nat.lt_add_of_pos_right (nonempty_width b i)

/-- No more than n rounds can be required. -/
theorem visits (k : ℕ) : k ≤ offset b k := (ordered b).id_le k

/-- The block actually used by the procedure has at most the intended width. -/
theorem block_size (n j : ℕ) : (block b n j).card ≤ width b j := by
  have ht : (block b n j).image Fin.val ⊆ Finset.Ico (offset b j) (offset b (j+1)) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_Ico.mpr (mem_filter.mp hi).2
  have h := card_le_card ht
  rwa [card_image_of_injective _ Fin.val_injective,Nat.card_Ico,advance,
    Nat.add_sub_cancel_left] at h

/-- The growing prefixes eventually cover each position. -/
theorem exists_round (x : Fin n) : ∃ j, x.val < offset b (j+1) :=
  ⟨x.val,lt_of_lt_of_le (Nat.lt_succ_self _) (visits b _)⟩

/-- First round whose end covers the mark. -/
def stage (x : Fin n) := Nat.find (exists_round b x)

/-- The mark is in precisely this block. -/
theorem belongs (x : Fin n) (j : ℕ) : x ∈ block b n j ↔ stage b x=j := by
  have hv := Nat.find_spec (exists_round b x)
  change x.val < offset b (stage b x+1) at hv
  have hu : offset b (stage b x) ≤ x.val := by
    cases hh : stage b x with
    | zero => simp [offset]
    | succ i =>
      apply le_of_not_gt
      intro h
      have hh' : stage b x ≤ i := Nat.find_min' (exists_round b x) h
      omega
  simp only [block,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨ha,hb⟩
    have h1 : stage b x ≤ j := Nat.find_min' (exists_round b x) hb
    have h2 : j < stage b x+1 := (ordered b).lt_iff_lt.mp (ha.trans_lt hv)
    omega
  · rintro rfl
    exact ⟨hu,hv⟩

/-- Every input reaches its round before the cap. -/
theorem stage_lt (x : Fin n) : stage b x < n := by
  have h : stage b x ≤ x.val :=
    Nat.find_min' (exists_round b x) (lt_of_lt_of_le (Nat.lt_succ_self _) (visits b _))
  exact h.trans_lt x.isLt

end Family

/-- The specialized schedule of Proposition 2.1. -/
abbrev width := Family.width euler
abbrev offset := Family.offset euler
abbrev block := Family.block euler
abbrev stage := Family.stage (n := n) euler

theorem advance (j : ℕ) : offset (j+1) = offset j + width j := Family.advance euler j
theorem nonempty_width (j : ℕ) : 1 ≤ width j := Family.nonempty_width euler j
theorem visits (k : ℕ) : k ≤ offset k := Family.visits euler k
theorem block_size (n j : ℕ) : (block n j).card ≤ width j := Family.block_size euler n j
theorem belongs (x : Fin n) (j : ℕ) : x ∈ block n j ↔ stage x=j :=
  Family.belongs euler x j

end Geometric
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
