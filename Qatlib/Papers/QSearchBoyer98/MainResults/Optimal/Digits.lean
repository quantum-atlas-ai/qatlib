/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Series
public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Unique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The first root and the printed precision of all three optimal constants
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw


variable {z : ℝ}

private theorem low : equation (2.3311223/2) < 0 := by
  have hs := (sine (x := 2.3311223/2) (by norm_num) (by norm_num)).2
  have hc := (cosine (x := 2.3311223/2) (by norm_num) (by norm_num)).1
  norm_num [partialSum,term,Finset.sum_range_succ] at hs hc
  unfold equation
  linarith only [hs,hc]

private theorem high : 0 < equation (2.3311225/2) := by
  have hs := (sine (x := 2.3311225/2) (by norm_num) (by norm_num)).1
  have hc := (cosine (x := 2.3311225/2) (by norm_num) (by norm_num)).2
  norm_num [partialSum,term,Finset.sum_range_succ] at hs hc
  unfold equation
  linarith only [hs,hc]

/-- A tighter interval than 2.33112 < z < 2.33113 is needed to determine
the fifth decimal of the expected cost coefficient. -/
theorem narrow (hz : Root z) : 2.3311223 < z ∧ z < 2.3311225 := by
  have ha : z/2 ∈ Set.Icc (pi/4) (pi/2) := ⟨(location hz).1.le,(location hz).2.1.le⟩
  have hl : (2.3311223:ℝ)/2 ∈ Set.Icc (pi/4) (pi/2) :=
    ⟨by linarith [Real.pi_lt_four],by linarith [Real.pi_gt_three]⟩
  have hu : (2.3311225:ℝ)/2 ∈ Set.Icc (pi/4) (pi/2) :=
    ⟨by linarith [Real.pi_lt_four],by linarith [Real.pi_gt_three]⟩
  have h₁ := (increasing.lt_iff_lt hl ha).mp (low.trans_eq (contact hz).symm)
  have h₂ := (increasing.lt_iff_lt ha hu).mp ((contact hz).trans_lt high)
  constructor <;> linarith only [h₁,h₂]

/-- Rational formulas remove the transcendental term at the root. -/
theorem values (hz : Root z) :
    Real.sin (z/2)^2 = z^2/(1+z^2) ∧ coefficient z = (1+z^2)/(4*z) := by
  have he := hz.1
  obtain ⟨_,_,hp,_,hc⟩ := location hz
  rw [Real.tan_eq_sin_div_cos,div_eq_iff hc.ne'] at he
  have h : Real.sin (z/2)^2 = z^2/(1+z^2) := by
    rw [eq_div_iff (by positivity)]
    have hu := Real.sin_sq_add_cos_sq (z/2)
    linarith only [congrArg (z^2 * ·) hu,congrArg (· ^ (2:ℕ)) he]
  rw [coefficient,h]
  refine ⟨rfl,?_⟩
  field_simp

/-- Open rounding intervals for 0.58278, 0.84458, 0.69003 and 88%. -/
theorem printed (hz : Root z) :
    z/4 ∈ Set.Ioo (0.582775:ℝ) 0.582785 ∧
    Real.sin (z/2)^2 ∈ Set.Ioo (0.844575:ℝ) 0.844585 ∧
    coefficient z ∈ Set.Ioo (0.690025:ℝ) 0.690035 ∧
    coefficient z / (pi/4) ∈ Set.Ioo (0.875:ℝ) 0.885 := by
  obtain ⟨hl,hu⟩ := narrow hz
  have hp : 0 < z := by linarith
  have hs : 2.3311223^2 < z^2 := by nlinarith
  have ht : z^2 < 2.3311225^2 := by nlinarith
  have hc : coefficient z ∈ Set.Ioo (0.690025:ℝ) 0.690035 := by
    rw [(values hz).2,Set.mem_Ioo,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith
  refine ⟨⟨by linarith,by linarith⟩,?_,hc,?_⟩
  · rw [(values hz).1,Set.mem_Ioo,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> linarith only [hs,ht]
  · rw [Set.mem_Ioo,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> linarith only [hc.1,hc.2,Real.pi_gt_d4,Real.pi_lt_d4]

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
