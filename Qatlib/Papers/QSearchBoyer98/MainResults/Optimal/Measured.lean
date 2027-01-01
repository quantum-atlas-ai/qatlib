/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Integer
public import Qatlib.Concepts.Search.Amplitude.SearchStopping.KnownCount.Section3RotationSubgoal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing the measured one-hit experiment with all restart alternatives
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Concepts.QueryWordCore.QueryMachinery

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem tested (hN : Fintype.card I = 2^20)
    (A : Finset I) (hA : A.card = 1) (j : ℕ) :
    MeasureProb (GroverState A j) A = prob sample j := by
  apply measureProb_groverState (by rw [hN]; norm_num)
  · rw [sample_sine,hN,hA]
    norm_num
  · rw [sample_sine]
    norm_num
  · exact (Real.cos_pos_of_mem_Ioo (by
      constructor <;> linarith [sample_angle.1,sample_angle.2,Real.pi_gt_three])).ne'

/-- Actual measurement probabilities at the two printed lengths, the
expected iteration charge, and strict comparison with every distinct
feasible restart length in the same experiment. -/
theorem measured (hN : Fintype.card I = 2^20) (A : Finset I) (hA : A.card = 1) :
    let p := fun j => MeasureProb (GroverState A j) A
    1 - p 804 < 0.00000025 ∧
      p 596 ∈ Set.Ioo (0.844200476:ℝ) 0.844200482 ∧
      596 / p 596 ∈ Set.Ioo (705.99:ℝ) 706 ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 → ∀ i : ℕ, (0 < i ∨ 1/2 ≤ d) → 0 < p i →
        i ≠ 596 → (596+d) / p 596 < ((i:ℝ)+d) / p i := by
  dsimp only
  simp only [tested hN A hA]
  refine ⟨near_certain,at596,mean596,?_⟩
  intro d hl hu i hi hp hne
  have he := rate hl hu i ⟨hi,hp⟩ hne
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by linarith)] at he
  rw [div_lt_div_iff₀ (by linarith [at596.1]) hp]
  linarith only [he]

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
