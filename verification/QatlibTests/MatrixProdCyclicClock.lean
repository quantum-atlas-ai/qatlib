/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MatrixProd07.MainResults.CyclicClock
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.MatrixProd07

private noncomputable def twoSite : ZMod 2 → Bool → Matrix (Fin 1) (Fin 1) ℂ :=
  fun s a => fun _ _ => if s = 0 then (if a then 2 else 1) else (if a then 5 else 3)

example : Matrix.trace ([false, true].map (fun a =>
    clockBlock 1 (fun s => twoSite s a))).prod = 11 := by
  rw [clockWord_trace_eq_sum twoSite _ rfl, ← (ZMod.finEquiv 2).toEquiv.sum_comp]
  simp only [Fin.sum_univ_two, RingEquiv.toEquiv_eq_coe]
  change Matrix.trace (siteProduct twoSite (ZMod.finEquiv 2 0) [false, true]) +
    Matrix.trace (siteProduct twoSite (ZMod.finEquiv 2 1) [false, true]) = 11
  have h0 : ZMod.finEquiv 2 0 = 0 := rfl
  have h1 : ZMod.finEquiv 2 1 = 1 := rfl
  have h10 : (1 : ZMod 2) + 1 = 0 := by decide
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  rw [h0, h1]
  simp only [siteProduct, zero_add, h10]
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, twoSite, hne]

example : ∃ B : Bool → Matrix (ZMod 2 × Fin 1) (ZMod 2 × Fin 1) ℂ,
    ∀ w : List Bool, w.length = 2 → Matrix.trace (w.map B).prod = 1 := by
  let A : ZMod 2 → Bool → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => 1
  have hA (s : ZMod 2) (w : List Bool) : siteProduct A s w = 1 := by
    induction w generalizing s with
    | nil => rfl
    | cons a w ih => simp only [siteProduct, A, one_mul, ih]
  obtain ⟨B, _, hB⟩ := siteIndependent_of_rotation A
    (by intro w _; simp only [hA])
  refine ⟨B, fun w hw => ?_⟩
  rw [hB w hw, hA]
  simp
