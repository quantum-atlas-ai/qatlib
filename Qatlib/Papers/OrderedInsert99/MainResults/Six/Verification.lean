/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Six.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A simultaneous certified realization of the numerical insertion example
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Six

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Foundations.PureStateMath
open scoped Matrix

variable {n k j : ℕ}


open Qatlib.Foundations.QueryWordCore.Circuit

/-- Two comparison queries separated and followed by the cyclic gates.
The initial state is the uniform superposition. -/
def word (v : Vec) : Circuit Z :=
  [.query, .gate (gate (first v)), .query, .gate (gate (second v))]

theorem counts (v : Vec) : QueryCount (word v) = 2 ∧ GateCount (word v) = 2 := ⟨rfl,rfl⟩

theorem gates (v : Vec) (hv : Valid v) : IsUnitaryCircuit (word v) := by
  intro U h
  simp [word] at h
  rcases h with rfl | rfl
  · exact first_unitary v hv
  · exact second_unitary v hv

theorem accept (t : Fin 6) : insertAccept 6 t = {front t, front t + 6} := by
  have h : ∀ i : Fin 6, (⟨i.val+6, by omega⟩:Z) = front i + 6 := by decide
  unfold insertAccept targetSet
  rw [h]
  rfl

theorem half (t : Fin 6) (i : Z) (h : i ∈ insertAccept 6 t) :
    BornProb (state (sqrt 2)⁻¹ (impulse 1) (front t)) i = 1/2 := by
  have hn : front t ≠ front t + 6 := by
    have : ∀ j : Z, j ≠ j + 6 := by decide
    exact this _
  rw [accept, mem_insert, mem_singleton] at h
  rw [paired_target, BornProb]
  rcases h with rfl|rfl <;>
    simp [Ket, hn, Ne.symm hn, norm_inv, Real.sq_sqrt, inv_pow, one_div]

theorem measure (v : Vec) (hv : Valid v) (t : Fin 6) :
    MeasureProb (Run (insertOracle 6 t) (word v) (Uniform Z)) (insertAccept 6 t) = 1 := by
  have hsize : (insertAccept 6 t).card = 2 := by
    rw [accept]
    have h : ∀ j : Z, j ≠ j + 6 := by decide
    exact card_pair (h _)
  simp only [word, Run, output v hv, MeasureProb]
  rw [sum_congr rfl (g := fun _ => (1:ℝ)/2) (half t), sum_const, hsize]
  norm_num

/-- One common choice of exact columns yields both the rounding of
(4.45) and the state and readout guarantees for every shift in (4.47). -/
theorem example_six :
    ∃ v : Vec, IsUnitaryCircuit (word v) ∧ QueryCount (word v) = 2 ∧ GateCount (word v) = 2 ∧
      (∀ i, |first v i - decimal printed₁ i| < 1 / 20000 ∧
        |second v i - decimal printed₂ i| < 1 / 20000) ∧
      ∀ t : Fin 6,
        Run (insertOracle 6 t) (word v) (Uniform Z) =
          (fun i => (sqrt 2 : ℂ)⁻¹ * (Ket (front t) i + Ket (front t+6) i)) ∧
        MeasureProb (Run (insertOracle 6 t) (word v) (Uniform Z)) (insertAccept 6 t) = 1 := by
  obtain ⟨v, hv, he⟩ := factor_exists
  exact ⟨v, gates v hv, (counts v).1, (counts v).2, rounds v he, fun t =>
    ⟨(output v hv t).trans (paired_target t), measure v hv t⟩⟩

end Qatlib.Papers.OrderedInsert99.MainResults.Six
