/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120Gap
public import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201Gap

@[expose] public section


/-! Strict consumers of the independent reordered collision certificates.
The complete complex source space is retained at both faces, including the
stronger order201 constant and the fully degenerate spacing endpoint.
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open Qatlib.Papers.GibbsSampl26.FiniteModels
open ThreeLevelClockRayleighGap

example (β s : ℝ) (hs : 0 ≤ s) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    clockGap ThreeLevelOrder120.order120 β 0 s μ ≤
      20 * plainGap ThreeLevelOrder120.order120 0 s :=
  (ThreeLevelOrder120Gap.low_face_gap_comparison β s hs μ).2.2

example (β S : ℝ) (hS : 0 ≤ S) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    clockGap ThreeLevelOrder120.order120 β S 0 μ ≤
      20 * plainGap ThreeLevelOrder120.order120 S 0 :=
  (ThreeLevelOrder120Gap.high_face_gap_comparison β S hS μ).2.2

example (β s : ℝ) (hs : 0 ≤ s) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    clockGap ThreeLevelOrder201.order201 β 0 s μ ≤
      (64/5 : ℝ) * plainGap ThreeLevelOrder201.order201 0 s :=
  (ThreeLevelOrder201Gap.low_face_gap_comparison β s hs μ).2.2

example (β S : ℝ) (hS : 0 ≤ S) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    clockGap ThreeLevelOrder201.order201 β S 0 μ ≤
      (64/5 : ℝ) * plainGap ThreeLevelOrder201.order201 S 0 :=
  (ThreeLevelOrder201Gap.high_face_gap_comparison β S hS μ).2.2

example (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < plainGap ThreeLevelOrder201.order201 0 0 ∧
      plainGap ThreeLevelOrder201.order201 0 0 ≤
        clockGap ThreeLevelOrder201.order201 0 0 0 μ ∧
      clockGap ThreeLevelOrder201.order201 0 0 0 μ ≤
        (64/5 : ℝ) * plainGap ThreeLevelOrder201.order201 0 0 :=
  ThreeLevelOrder201Gap.low_face_gap_comparison 0 0 (by norm_num) μ

example : (64/5 : ℝ) < 20 := by norm_num
