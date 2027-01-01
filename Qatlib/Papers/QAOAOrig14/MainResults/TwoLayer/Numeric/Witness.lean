/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Formula
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Optimum

@[expose] public section

/-!
# A rational circle witness for the reported two-layer value

The coordinates of each sine and cosine pair are rational. No rounded
trigonometric evaluation enters the lower bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

open Real

/-- Mixer angles in first-to-last order. -/
def mixerPoint : Fin 2 → ℝ := ![arctan (18/29), arctan (3/10)]

/-- Cost angles in first-to-last order. -/
def costPoint : Fin 2 → ℝ := ![2*arctan (1/4), 2*arctan (13/27)]

/-- The witness lies in the original four-angle domain. -/
theorem point_mem : (mixerPoint,costPoint) ∈ Optimization.box 2 := by
  constructor
  · constructor
    · intro i
      change 0 ≤ mixerPoint i
      fin_cases i <;> norm_num [mixerPoint,arctan_nonneg]
    · intro i
      change 0 ≤ costPoint i
      fin_cases i <;> norm_num [costPoint]
  · have h (x : ℝ) : arctan x ≤ π := by linarith [arctan_lt_pi_div_two x,Real.pi_pos]
    constructor
    · intro i
      change mixerPoint i ≤ π
      fin_cases i <;> exact h _
    · intro i
      change costPoint i ≤ 2*π
      fin_cases i <;> exact mul_le_mul_of_nonneg_left (h _) (by norm_num)

private theorem cosine (t : ℝ) : cos (2*arctan t) = (1-t^2)/(1+t^2) := by
  rw [Real.cos_two_mul,Real.cos_arctan,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

private theorem sine (t : ℝ) : sin (2*arctan t) = 2*t/(1+t^2) := by
  rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan,mul_assoc (2 : ℝ),div_mul_div_comm,
    ← pow_two,Real.sq_sqrt (by positivity),mul_one,mul_div_assoc]

/-- Exact value of the polynomial expression at the rational witness. -/
theorem at_witness : atAngles mixerPoint costPoint =
    (346297523072473690503298997220598721260097 : ℝ) /
      458125201275843295653218471371961782811650 := by
  change score (cos (2*arctan (18/29))) (sin (2*arctan (18/29)))
    (sin (2*arctan (1/4))) (cos (2*arctan (1/4)))
    (cos (2*arctan (13/27))) (sin (2*arctan (13/27)))
    (cos (2*arctan (3/10))) (sin (2*arctan (3/10))) = _
  simp only [cosine,sine]
  norm_num [score,zz,zy,yy,xDiagonal,xOff,yDiagonal,yOff]

/-- The terminating decimal in the text is strictly exceeded by these angles. -/
theorem witness_lower : 7559/10000 < atAngles mixerPoint costPoint := by
  rw [at_witness]
  norm_num

/-- Substituting a physical response identity transfers the exact witness
to the extremum on the compact box. -/
theorem lower_of_readout
    (h : response mixerPoint costPoint = atAngles mixerPoint costPoint) :
    7559/10000 < optimum := by
  have hv : response mixerPoint costPoint ≤ optimum :=
    le_optimum (a := (mixerPoint,costPoint)) point_mem
  rw [h] at hv
  exact witness_lower.trans_le hv

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
