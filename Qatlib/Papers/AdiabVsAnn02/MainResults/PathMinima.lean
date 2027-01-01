/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.GapContinuity
public import Qatlib.Papers.AdiabVsAnn02.MainResults.GapComparison

@[expose] public section

/-!
# Finite path minima

The infima used for the three problems in Sections 4–6 and the
modified driver of Eq. (49) are genuine minima. This statement is
independent of the choice of constant field in the spike problem.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix

/-- Continuous gap of the corrected symmetric path. -/
theorem symmetric_continuous (q n : ℕ) : Continuous (symGapAt q n) := by
  apply continuous_gap (symH_isHermitian q n)
  intro i j
  simp only [symH,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

/-- The corrected symmetric path attains its minimum. -/
theorem symmetric_attains (q n : ℕ) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, symGapAt q n s = symGap q n :=
  attains (symmetric_continuous q n)

/-- Continuous gap of a spike interpolation with any fixed field. -/
theorem spike_continuous (n : ℕ) (d : ℝ) : Continuous (spikeFieldGap n d) := by
  apply continuous_gap (spikeField_isHermitian n d)
  intro i j
  simp only [spikeField,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

/-- For every fixed field the spike path attains its minimum. -/
theorem spike_attains (n : ℕ) (d : ℝ) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, spikeFieldGap n d s =
      sInf (spikeFieldGap n d '' Set.Icc (0:ℝ) 1) :=
  attains (spike_continuous n d)

/-- The retained field convention also gives an attained minimum. -/
theorem original_spike_attains (n : ℕ) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, spikeGapAt n s = spikeGap n :=
  spike_attains n (((n:ℝ)-1)/2)

/-- Continuity for every real multiplier of the distinguished bit. -/
theorem bush_continuous (n : ℕ) (d : ℝ) : Continuous (bushLamGapAt n d) := by
  apply continuous_gap (bushHLam_isHermitian n d)
  intro i j
  simp only [bushHLam,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

/-- The path of Eq. (49) attains its minimum for every multiplier. -/
theorem bush_attains (n : ℕ) (d : ℝ) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, bushLamGapAt n d s = bushLamGap n d :=
  attains (bush_continuous n d)

/-- The path of Eq. (43) attains its minimum. -/
theorem original_bush_attains (n : ℕ) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, bushGapAt n s = bushGap n := by
  apply attains
  apply continuous_gap (bushH_isHermitian n)
  intro i j
  simp only [bushH,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
