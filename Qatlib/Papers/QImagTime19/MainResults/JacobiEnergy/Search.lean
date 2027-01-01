/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy.Decrease
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit scan for the largest squared off-diagonal magnitude
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy

open Matrix Finset
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
  (twoLevelMatrix twoLevel_pair_unitary)

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}
    {X Y : Matrix I I ℂ}

variable {D : ℕ}

/-- Basis coordinates in the supplied order, with the first coordinate
varying according to the standard product enumeration. -/
def pairs (e : I ≃ Fin D) := List.ofFn ((e.prodCongr e).trans finProdFinEquiv).symm

omit [Fintype I] [DecidableEq I] in
theorem pairs_length (e : I ≃ Fin D) : (pairs e).length = D*D := List.length_ofFn

omit [Fintype I] [DecidableEq I] in
theorem listed (e : I ≃ Fin D) (i j : I) : (i,j) ∈ pairs e :=
  List.mem_ofFn.mpr (((e.prodCongr e).trans finProdFinEquiv).symm.surjective _)

omit [Fintype I] in
theorem entry_value (X : Matrix I I ℂ) (i j : I) :
    entry X i j = if i = j then 0 else (Givens.square (X i j)).value := by
  rw [entry,Complex.sq_norm]
  rfl

/-- Test two real squared magnitudes and keep the first on ties.
Eight operations permit both three-operation magnitudes, comparison,
and selection, including the zero charged to a diagonal entry. -/
def scan (X : Matrix I I ℂ) : List (I × I) → I × I → Run (I × I)
  | [],z => ⟨z,0⟩
  | a::xs,z =>
    let u := if entry X a.1 a.2 ≤ entry X z.1 z.2 then z else a
    (⟨u,8⟩ : Run (I × I)).bind (scan X xs)

omit [Fintype I] in
theorem scan_work (X : Matrix I I ℂ) (xs : List (I × I)) (z : I × I) :
    (scan X xs z).work = 8*xs.length := by
  induction xs generalizing z with
  | nil => simp [scan]
  | cons a xs ih =>
    simp only [scan,Run.bind,ih,List.length_cons]
    ring

omit [Fintype I] in
theorem maximum (X : Matrix I I ℂ) (xs : List (I × I)) (z : I × I) :
    let u := (scan X xs z).value
    ∀ a ∈ z::xs, entry X a.1 a.2 ≤ entry X u.1 u.2 := by
  induction xs generalizing z with
  | nil => simp [scan]
  | cons a xs ih =>
    intro u b hb
    let t := if entry X a.1 a.2 ≤ entry X z.1 z.2 then z else a
    have he : entry X z.1 z.2 ≤ entry X t.1 t.2 ∧ entry X a.1 a.2 ≤ entry X t.1 t.2 := by
      unfold t
      split
      next h => exact ⟨le_rfl,h⟩
      next h => exact ⟨le_of_not_ge h,le_rfl⟩
    have ht := ih t t (List.mem_cons_self ..)
    rcases List.mem_cons.mp hb with rfl|hb
    · exact he.1.trans ht
    rcases List.mem_cons.mp hb with rfl|hb
    · exact he.2.trans ht
    exact ih t _ (List.mem_cons_of_mem _ hb)

/-- The active pair captures at least a 1/D² share of the error. -/
theorem pivot_size (e : I ≃ Fin D) (X : Matrix I I ℂ) (x : I) :
    let u := (scan X (pairs e) (x,x)).value
    error X ≤ (D:ℝ)^2 * entry X u.1 u.2 := by
  intro u
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, entry X u.1 u.2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        maximum X _ (x,x) _ (List.mem_cons_of_mem _ (listed e i j))
    _ = _ := by
      have he := (Fintype.card_congr e).trans (Fintype.card_fin _)
      simp [he,pow_two,mul_assoc]

end Qatlib.Papers.QImagTime19.MainResults.JacobiEnergy
