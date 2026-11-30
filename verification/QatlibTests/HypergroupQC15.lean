/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HypergroupQC15.MainResults.AKRProgress
import Qatlib.Papers.HypergroupQC15.MainResults.WeightedCosetMeasurement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Weighted coset and AKR consumer checks

The weighted example has a two-coordinate outcome of mass one half. The AKR example
uses the two-element group, its two candidate kernels and three independent trials.
-/

set_option warningAsError true

noncomputable section

open Qatlib.Papers.HypergroupQC15.MainResults
open scoped BigOperators Classical

/-- The selected block contains unequal weights, with a nonzero complement. -/
private def weights (x : Fin 3) : ℝ :=
  if x = 0 then 1 else if x = 1 then 2 else 3

example :
    let ψ := weightedCosetKet weights Finset.univ 6
    let projected : EuclideanSpace ℂ (Fin 3) :=
      WithLp.toLp 2 (fun x => if x ∈ ({0, 1} : Finset (Fin 3)) then ψ x else 0)
    ‖weightedCosetKet weights {0, 1} 3‖ = 1 ∧ ‖projected‖ ^ 2 = 1 / 2 := by
  have hw (x : Fin 3) : 0 ≤ weights x := by
    unfold weights
    split
    · exact zero_le_one
    · split <;> norm_num
  have hs : cosetWeight weights {0, 1} = 3 := by
    norm_num [cosetWeight, weights]
  have ht : cosetWeight weights Finset.univ = 6 := by
    norm_num [cosetWeight, weights, Fin.sum_univ_succ]
  have h := weighted_coset_measurement weights hw {0, 1} (by rw [hs]; norm_num)
    (by rw [ht]; norm_num)
  norm_num [hs, ht] at h ⊢
  exact ⟨h.2.1, h.2.2.2⟩

example :
    inner ℂ (weightedCosetKet weights {0, 1} (cosetWeight weights {0, 1}))
      (weightedCosetKet weights {2} (cosetWeight weights {2})) = 0 :=
  weighted_coset_kets_orthogonal weights (by decide)

private abbrev BinaryGroup := Multiplicative (ZMod 2)
private abbrev BinaryQuotient := BinaryGroup ⧸ (⊥ : Subgroup BinaryGroup)

local instance : Nontrivial BinaryQuotient :=
  (QuotientGroup.quotientBot (G := BinaryGroup)).toEquiv.nontrivial

local instance : Fintype BinaryQuotient := Fintype.ofFinite _
local instance : Fintype (ConjClasses BinaryQuotient) := Fintype.ofFinite _

example : conjugacyMass (ConjClasses.mk (1 : BinaryQuotient)) ≤ 1 / 2 :=
  conjugacy_mass_le_half _

/-- Squared class masses yield the trivial-label probability for the binary quotient. -/
private def binaryCollision : ℝ :=
  ‖(WithLp.toLp 2 (conjugacyMass (G := BinaryQuotient)) :
      EuclideanSpace ℝ (ConjClasses BinaryQuotient))‖ ^ 2

example : binaryCollision ≤ 1 / 2 := conjugacy_collision_le_half

/-- The two labels represent the trivial character and the faithful sign character. -/
private def binaryKernel (b : Bool) : Subgroup BinaryGroup :=
  if b then ⊤ else ⊥

example :
    7 / 8 ≤ (∑ labels : Fin 3 → Bool, if (⨅ i, binaryKernel (labels i)) < ⊤ then
      ∏ i, (if labels i then binaryCollision else 1 - binaryCollision) else 0) := by
  classical
  have h := akr_kernel_intersection_progress (⊥ : Subgroup BinaryGroup)
    binaryKernel true (fun _ => bot_le) (by
      intro b
      cases b <;> simp [binaryKernel, bot_ne_top])
    (fun b => if b then binaryCollision else 1 - binaryCollision) (by
      intro b
      cases b
      · change 0 ≤ 1 - binaryCollision
        apply sub_nonneg.mpr
        exact (conjugacy_collision_le_half (G := BinaryQuotient)).trans (by norm_num)
      · simp [binaryCollision])
    (by simp) rfl 3
  exact (by norm_num : (7 / 8 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ 3).trans h.2.2

#print axioms weighted_coset_measurement
#print axioms weighted_coset_kets_orthogonal
#print axioms conjugacy_mass_le_half
#print axioms conjugacy_collision_le_half
#print axioms akr_kernel_intersection_progress
