/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QLTCCodes26.SyndromeRepair.LocalDescent
import Qatlib.Papers.QLTCCodes26.SyndromeRepair.SupportDistance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# Finite syndrome repair and support bound checks

The first check has a nonzero initial syndrome below the local-distance threshold.
The second checks a sharp positive support bound from a one-term walk certificate.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.QLTCCodes26.SyndromeRepair
open scoped Classical

/-- A nonzero one-block syndrome is removed by a single admissible local correction. -/
example :
    ∃ y : Unit → ℤ, (fun _ => (1 : ℤ)) + y = 0 ∧
      (blockWeight y : ℝ) ≤ (blockWeight (fun _ : Unit => (1 : ℤ)) : ℝ) := by
  let star : Unit → Finset Unit := fun _ => Finset.univ
  let δ : (Unit → ℤ) →+ (Unit → ℤ) := AddMonoidHom.id _
  let d : (Unit → ℤ) →+ (Unit → ℤ) := 0
  have hgap : ∀ z, d z = 0 → z ≠ 0 → LocallyCominimal star δ z →
      (2 : ℝ) ≤ (blockWeight z : ℝ) := by
    intro z _ hz hlocal
    have h := hlocal () (-z) (Finset.subset_univ _)
    have hzero : blockWeight (0 : Unit → ℤ) = 0 := (block_weight_eq_zero _).mpr rfl
    have hw : blockWeight z ≤ 0 := by simpa [δ, hzero] using h
    exact (hz ((block_weight_eq_zero z).mp (Nat.eq_zero_of_le_zero hw))).elim
  have h := repair_cochain star δ d (by simp [d]) 1 (by decide)
    (fun _ => by simp [star]) 2 (by norm_num) hgap (fun _ => (1 : ℤ))
  simpa [δ] using h

/-- With two faces and a singleton support, the bound attains one. -/
example : (1 : ℝ) ≤ (({0} : Finset (Fin 2)).card : ℝ) := by
  let W : Unit → Fin 2 → Fin 2 → ℝ := fun _ _ _ => 1
  have h := support_card_lower_bound ({0} : Finset (Fin 2)) (by simp) W
    (fun _ => 1) (fun _ => 2) 0 (fun _ => by norm_num)
    (by norm_num [Finset.sum_singleton])
    (by norm_num [indicatorPairing, W, Finset.sum_singleton])
    (fun _ => by norm_num [indicatorPairing, W, Finset.sum_singleton])
  convert h using 1
  norm_num [Finset.sum_singleton]
