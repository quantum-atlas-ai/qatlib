/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.ExampleAngle
public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Search
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Measured probabilities at 804 iterations for one and four matches
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Overshoot

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Optimal

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SparseEvo.RowOracle
open Qatlib.Papers.QSearchBoyer96.MainResults.Table
open Qatlib.Concepts.SearchStopping.KnownCount

variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}


theorem floor804 : ⌊pi / (4*sample)⌋₊ = 804 := by
  have hp : 0 < sample := by linarith [sample_angle.1]
  rw [Nat.floor_eq_iff (by positivity),le_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  push_cast
  constructor <;> linarith [Real.pi_gt_d6,Real.pi_lt_d6,sample_angle.1,sample_angle.2]

/-- The angle for four marked rows. -/
def phi := Real.arcsin (1/512)

theorem range : (0.001953125:ℝ) < phi ∧ phi < 0.001953129 := by
  rw [phi,Real.lt_arcsin_iff_sin_lt'
    (by constructor <;> linarith [Real.pi_gt_three]),
    Real.arcsin_lt_iff_lt_sin' (by constructor <;> linarith [Real.pi_gt_three])]
  constructor
  · exact (Real.sin_lt (by norm_num)).trans_le (by norm_num)
  · exact lt_of_lt_of_le (by norm_num) (Real.sin_ge_sub_cube (by norm_num))

theorem millionth : prob phi 804 < 1/1000000 := by
  have hl : 0 < 1609*phi-pi := by linarith [range.1,Real.pi_lt_d6]
  have hu : 1609*phi-pi < 0.001 := by linarith [range.2,Real.pi_gt_d6]
  have hs := Real.sin_sq_le_sq (x := 1609*phi-pi)
  rw [Real.sin_sub_pi,neg_sq] at hs
  unfold prob
  norm_num
  exact hs.trans_lt (by nlinarith)

def readout (T : I → BitVec b) (v : BitVec b) :=
  MeasureProb (Run (fetch T) (search I v 804) (clean b (Uniform I)))
    (hits T v ×ˢ Finset.univ)

/-- A fixed circuit of exactly 1608 data reads gives both of these
marked-address probabilities before any classical verification. -/
theorem contrast (hn : Fintype.card I = 2^20) (v : BitVec b)
    (T U : I → BitVec b) (ht : (hits T v).card = 1) (hu : (hits U v).card = 4) :
    QueryCount (search I v 804) = 1608 ∧
      1 - readout T v < 0.00000025 ∧ readout U v < 1/1000000 := by
  have h : 0 < Fintype.card I := by rw [hn]; norm_num
  have hs : Real.sin phi = 1/512 := Real.sin_arcsin (by norm_num) (by norm_num)
  refine ⟨(search_counts h v 804).2.1,?_,?_⟩
  · rw [readout,search_success h T v sample (by rw [sample_sine,hn,ht]; norm_num)
      (by rw [sample_sine]; norm_num) (Real.cos_pos_of_mem_Ioo
        (by constructor <;> linarith [Real.pi_gt_three,sample_angle.1,sample_angle.2])).ne']
    exact near_certain
  · rw [readout,search_success h U v phi (by rw [hs,hn,hu]; norm_num)
      (by rw [hs]; norm_num) (Real.cos_pos_of_mem_Ioo
        (by constructor <;> linarith [Real.pi_gt_three,range.1,range.2])).ne']
    exact millionth

end Qatlib.Papers.QSearchBoyer98.MainResults.Overshoot
