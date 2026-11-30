/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.SpanPrograms.WitnessCosts.PromiseBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Witness costs with duplicated complex columns

Both copies of the imaginary unit share one input label. On the true input the
minimum coefficient cost is one half. On the false input the cost counts both
unavailable copies, giving two. The promise contains both inputs.
-/

set_option autoImplicit false

namespace QatlibTests.SpanProgramWitnessCosts

open Qatlib.Concepts.SpanPrograms
open scoped BigOperators NNReal

noncomputable section

private def program : Program Unit Bool ℂ where
  target := 1
  column _ := Complex.I
  label _ := some ((), true)

private def input (b : Bool) : Unit → Bool := fun _ => b
private def coefficients : Bool → ℂ := fun _ => -Complex.I / 2
private def separator : ℂ →ₗ[ℂ] ℂ := LinearMap.id

/-- Splitting the coefficients across both available copies synthesizes the target. -/
private theorem coefficients_positive : program.PositiveWitness (input true) coefficients := by
  constructor
  · change (∑ j : Bool, coefficients j * Complex.I) = 1
    simp only [Fintype.sum_bool, coefficients]
    calc
      -Complex.I / 2 * Complex.I + -Complex.I / 2 * Complex.I =
          -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I, neg_neg]
  · intro j h
    exact (h rfl).elim

/-- The identity functional normalizes the target on the input with no available columns. -/
private theorem separator_negative : program.NegativeWitness (input false) separator := by
  refine ⟨rfl, fun _ h => ?_⟩
  change false = true at h
  cases h

/-- The two half-modulus coefficients have total squared norm one half. -/
private theorem coefficients_cost : Program.positiveCost coefficients = 1 / 2 := by
  norm_num [Program.positive_cost_eq_sum, coefficients, Fintype.sum_bool, norm_div]

/-- The separator acts with unit modulus on both unavailable columns. -/
private theorem separator_cost : program.negativeCost separator = 2 := by
  norm_num [Program.negative_cost_eq_sum, program, separator, Fintype.sum_bool]

example : Program.positiveCost ((2 : ℂ) • coefficients) = 2 := by
  rw [(Program.positive_witness_scale_target coefficients_positive (2 : ℂ)).2, coefficients_cost]
  norm_num

example : (program.scaleTarget (2 : ℂ)).negativeCost ((2 : ℂ)⁻¹ • separator) = 1 / 2 := by
  rw [(Program.negative_witness_scale_target separator_negative (a := (2 : ℂ)) (by norm_num)).2,
    separator_cost]
  norm_num

example : (program.availableColumns (input true)).card = 2 := by decide

example : program.availableColumns (input false) = ∅ := by decide

/-- The two concrete witnesses certify opposite outputs on the promise. -/
private theorem opposite_outputs :
    program.Accepts (𝕜 := ℂ) (input true) ∧ ¬ program.Accepts (𝕜 := ℂ) (input false) :=
  ⟨(program.accepts_iff_exists_positive_witness _).mpr ⟨_, coefficients_positive⟩,
    Program.not_accepts_of_negative_witness separator_negative⟩

private def promise : Finset (Unit → Bool) := by
  classical
  exact {input true, input false}

/-- The product bound is sharp after each input's cost is minimized and the two
output classes are maximized separately. -/
example : program.witnessSize (𝕜 := ℂ) promise = 1 := by
  classical
  have h := opposite_outputs
  apply le_antisymm
  · have hb := program.witness_size_le_of_uniform_witnesses promise (1 / 2) 2
      (fun x hx ha => by
        rcases (show x = input true ∨ x = input false by simpa [promise] using hx) with rfl | rfl
        · exact ⟨_, coefficients_positive, by simp [coefficients_cost]⟩
        · exact (h.2 ha).elim)
      (fun x hx ha => by
        rcases (show x = input true ∨ x = input false by simpa [promise] using hx) with rfl | rfl
        · exact (ha h.1).elim
        · exact ⟨_, separator_negative, by simp [separator_cost]⟩)
    norm_num at hb
    exact hb
  · exact Program.one_le_witness_size (by simp [promise]) (by simp [promise]) h.1 h.2

end
end QatlibTests.SpanProgramWitnessCosts
