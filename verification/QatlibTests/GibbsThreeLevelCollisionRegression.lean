/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionGap

@[expose] public section


/-! Strict complete-source collision consumers.
The positive gap and factor-twenty bound consume internally checked finite
certificates, with arbitrary probability clocks and no target PSD premise.
-/

set_option warningAsError true
set_option autoImplicit false

open MeasureTheory
open Qatlib.Papers.GibbsSampl26.FiniteModels
open ThreeLevelClockRayleighGap ThreeLevelCollisionGap

namespace GibbsThreeLevelCollisionRegression

/-- The low collision face has a positive actual complete-source gap for every probability clock. -/
example (β s : ℝ) (hs : 0 ≤ s) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < plainGap (Equiv.refl (Fin 3)) 0 s ∧
      plainGap (Equiv.refl (Fin 3)) 0 s ≤ clockGap (Equiv.refl (Fin 3)) β 0 s μ ∧
      clockGap (Equiv.refl (Fin 3)) β 0 s μ ≤
        20 * plainGap (Equiv.refl (Fin 3)) 0 s :=
  low_face_gap_comparison_twenty_all_beta β s hs μ

/-- The second collision face retains the same complete complex operator space. -/
example (β S : ℝ) (hS : 0 ≤ S) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < plainGap (Equiv.refl (Fin 3)) S 0 ∧
      plainGap (Equiv.refl (Fin 3)) S 0 ≤ clockGap (Equiv.refl (Fin 3)) β S 0 μ ∧
      clockGap (Equiv.refl (Fin 3)) β S 0 μ ≤
        20 * plainGap (Equiv.refl (Fin 3)) S 0 :=
  high_face_gap_comparison_twenty_all_beta β S hS μ

/-- A zero spectral clock parameter is admitted as its stated finite parameterization. -/
example (s : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    clockGap (Equiv.refl (Fin 3)) 0 0 s μ = plainGap (Equiv.refl (Fin 3)) 0 s :=
  spectral_clockGap_zero_beta _ 0 s μ

end GibbsThreeLevelCollisionRegression
