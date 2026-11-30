/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SoftDecoder24.MainResults.DecoderOverlap
import Mathlib.Tactic.NormNum

/-!
# Periodic decoder overlap over a binary code

The code is the first coordinate axis of the two-bit space. A unit input has equal
mass on two distinct codewords, and the selected error set retains half of that mass.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.SoftDecoder24.MainResults.Basic
open Qatlib.Papers.SoftDecoder24.MainResults.DecoderOverlap

namespace QatlibTests.SoftDecoderOverlapRegression

local notation "Word" => (Fin 2 → ZMod 2)

/-- Projection onto the second coordinate is the parity-check map. -/
private def parityCheck : Word →ₗ[ZMod 2] ZMod 2 where
  toFun x := x 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The proper binary code whose second coordinate is zero. -/
private def code : Submodule (ZMod 2) Word := parityCheck.ker

/-- The nonzero codeword on the first coordinate axis. -/
private def axisWord : Word := fun i => if i = 0 then 1 else 0

/-- The first coordinate distinguishes the two supported errors. -/
private theorem axisWord_ne_zero : axisWord ≠ 0 := by
  intro h
  have hfirst := congrFun h (0 : Fin 2)
  simp [axisWord] at hfirst

/-- Equal amplitudes on the two codewords give a unit Euclidean input. -/
private noncomputable def input (e : Word) : ℂ :=
  if e = 0 then (Real.sqrt (1 / 2) : ℂ)
  else if e = axisWord then (Real.sqrt (1 / 2) : ℂ) else 0

/-- The input squared norm sums the two half-masses. -/
private theorem input_mass : ∑ e, ‖input e‖ ^ 2 = 1 := by
  have h (e : Word) : ‖input e‖ ^ 2 =
      (if e = 0 then 1 / 2 else 0) + (if e = axisWord then 1 / 2 else 0) := by
    by_cases h0 : e = 0
    · subst e
      simp [input, axisWord_ne_zero.symm]
    by_cases ha : e = axisWord
    · simp [input, ha, axisWord_ne_zero]
    simp [input, h0, ha]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- Selecting only the zero error keeps one of the two nonzero amplitudes. -/
private noncomputable def accepted (e : Word) : ℂ := if e ∈ ({0} : Finset Word) then input e else 0

/-- The zero error retains half of the unit input's mass. -/
private theorem accepted_mass : ∑ e, ‖accepted e‖ ^ 2 = 1 / 2 := by
  simp [accepted, apply_ite (fun z : ℂ => ‖z‖ ^ 2), input]

/-- A singleton error set is injective modulo the code. -/
private theorem accepted_injective :
    ∀ e e' : Word, accepted e ≠ 0 → accepted e' ≠ 0 → e - e' ∈ code → e = e' := by
  intro e e' he he' _
  have h (x : Word) (hx : accepted x ≠ 0) : x = 0 := by
    by_contra hn
    simp [accepted, hn] at hx
  exact (h e he).trans (h e' he').symm

example : (∑ v, overlap (periodicAmp code input v) (periodicAmp code accepted v)) =
    (Fintype.card Word : ℂ) * (codeSum code).card * overlap input accepted :=
  sum_periodic_overlap code input accepted

example : (∑ v, Zv code input v) / Fintype.card Word = (codeSum code).card := by
  simpa only [input_mass, mul_one] using mean_periodic_mass code input

example : ‖overlap input accepted‖ ≤
    (∑ v, ‖overlap (periodicAmp code input v) (periodicAmp code accepted v)‖) /
      ((Fintype.card Word : ℝ) * (codeSum code).card) :=
  mean_periodic_overlap_norm_ge code input accepted

example (v : Word) : Zv code accepted v = (codeSum code).card * (1 / 2) := by
  rw [periodic_mass_of_coset_injective code accepted accepted_injective, accepted_mass]

example : (codeSum code).card * ‖overlap input accepted‖ ^ 2 / ((codeSum code).card * (1 / 2)) ≤
    (∑ v, ‖overlap (normalizedPeriodic code input v) (normalizedPeriodic code accepted v)‖ ^ 2) /
      Fintype.card Word := by
  have hcode : 0 < ((codeSum code).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, by simp [codeSum]⟩
  apply mean_normalized_overlap_ge code input accepted input_mass _ (mul_pos hcode (by norm_num))
  intro v
  rw [periodic_mass_of_coset_injective code accepted accepted_injective, accepted_mass]

example : (1 / 2 : ℝ) ≤
    (∑ v, ‖overlap (normalizedPeriodic code input v) (normalizedPeriodic code accepted v)‖ ^ 2) /
      Fintype.card Word := by
  have hmass : (∑ e ∈ ({0} : Finset Word), ‖input e‖ ^ 2) = 1 / 2 := by
    simp [input]
  rw [← hmass]
  unfold accepted
  exact mean_accepted_overlap_ge code input input_mass {0}
    (by simp) (by rw [hmass]; norm_num)

#print axioms sum_periodic_overlap
#print axioms mean_periodic_mass
#print axioms mean_periodic_overlap_norm_ge
#print axioms mean_normalized_overlap_ge
#print axioms periodic_mass_of_coset_injective
#print axioms mean_accepted_overlap_ge

end QatlibTests.SoftDecoderOverlapRegression
