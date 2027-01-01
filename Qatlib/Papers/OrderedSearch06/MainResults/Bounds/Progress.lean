/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Bounds.Coordinate
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A progress bound for every unitary comparison word
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Bounds

open Finset
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open scoped Real

variable {n k : ℕ} {ι : Type*}

open General
variable [Fintype ι]

/-- The inverse-distance weighted sum of the real input overlaps. -/
def progress (F : Fin n → QState ι) : ℝ :=
  ∑ i, ∑ j, if i < j then (Inner (F i) (F j)).re / (j.val-(i.val:ℝ)) else 0

/-- Working componentwise is valid even for an unstructured workspace. -/
theorem pieces (F : Fin n → QState ι) :
    progress F = ∑ x, piece (fun i => F i x) := by
  rw [progress]
  simp only [piece,term]
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [h,ite_true,inner_apply,Complex.re_sum,sum_div,Complex.star_def]
  · simp [h]

/-- Exact outputs have zero progress measure. -/
theorem final_value {F : Fin n → QState ι} (h : Exact F) : progress F = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases e : i < j
  · simp [h i j,e.ne]
  · simp [e]

variable [DecidableEq ι]

/-- A common unitary does not spend any of the allowed change. -/
theorem gate_value (F : Fin n → QState ι) {U : Matrix ι ι ℂ}
    (hu : U ∈ Matrix.unitaryGroup ι ℂ) :
    progress (fun j => ApplyGate U (F j)) = progress F := by
  simp only [progress,inner_applyGate hu]

/-- Across all workspace components a query can lower the measure by
at most π times the number of inputs. -/
theorem query_value {F : Fin n → QState ι} (hf : ∀ j, Normalized (F j))
    (a : ι → Fin n) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1) :
    progress F - progress (fun j => ApplyGate (oracle a s j) (F j)) ≤ π*n := by
  rw [pieces,pieces,← sum_sub_distrib]
  have hmass : (∑ i, ∑ j, ‖F j i‖ ^ 2) = (n:ℝ) := by
    rw [sum_comm]
    unfold Normalized at hf
    simp [hf]
  calc
    _ ≤ ∑ i, π * ∑ j, ‖F j i‖^2 := by
      refine sum_le_sum fun i _ => ?_
      simp only [oracle,applyGate_diagonal]
      exact one_coordinate (a i) (hs i) (fun j => F j i)
    _ = _ := by rw [← mul_sum,hmass]

/-- Telescoping from any normalized input family to the actual outputs. -/
theorem word (a : ι → Fin n) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1)
    {C : Circuit ι} (hc : IsUnitaryCircuit C) (F : Fin n → QState ι)
    (hf : ∀ j, Normalized (F j)) :
    progress F - progress (fun j => Run (oracle a s j) C (F j)) ≤ QueryCount C * (π*n) := by
  induction C generalizing F with
  | nil => simp
  | cons step C ih =>
    cases step with
    | gate U =>
      obtain ⟨hu,hC⟩ := (isUnitaryCircuit_gate U C).mp hc
      have he := ih hC (fun j => ApplyGate U (F j)) (fun j => normalized_applyGate hu (hf j))
      rw [gate_value _ hu] at he
      exact he
    | query =>
      have he := ih ((isUnitaryCircuit_query C).mp hc) (fun j => ApplyGate (oracle a s j) (F j))
        (fun j => normalized_applyGate (oracle_unitary a hs j) (hf j))
      simp only [run_query,queryCount_query,Nat.cast_add,Nat.cast_one]
      linarith only [he,query_value hf a hs]

end Qatlib.Papers.OrderedSearch06.MainResults.Bounds
