/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.NullRisk.PaidRational

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.SCWFNullComparatorRational
open Qatlib.Papers.SCWFPrep24.Estimation.NullRisk

/-- Positive public parameters actually produce a finite rational coefficient with both absolute accuracy and relative upper bound; no external coefficient certificate is supplied. -/
theorem complete_computed_scale (N : ℕ) (A β : ℚ) (hA : 0<A) (hβ : 0<β) :
    ∃ c, inverseSquareGeneratedQ N A β=some c ∧ 0≤c.value ∧
      |(c.value : ℝ)-1/(2*Real.pi/(N : ℝ))^2|≤(β : ℝ)/(A : ℝ) ∧
      (c.value : ℝ)≤2/(2*Real.pi/(N : ℝ))^2 := by
  obtain ⟨c,hc⟩ := inverseSquareGeneratedQ_total N A β hA hβ
  exact ⟨c,hc,inverseSquareGeneratedQ_nonneg N A β c hc,
    inverseSquareGeneratedQ_spec N A β c hc⟩

/-- The actual finite returned scalar has the advertised pointwise error on every outcome within its public envelope. -/
theorem complete_computed_output_error (N : ℕ) (A β : ℚ) (c : InverseSquareQ)
    (hc : inverseSquareGeneratedQ N A β=some c) (hA : 0<A) (hβ : 0≤β)
    (R : ℝ) (hR : |R|≤(A : ℝ)) :
    |(c.value : ℝ)*R-R/(2*Real.pi/(N : ℝ))^2|≤(β : ℝ) :=
  inverseSquareGeneratedQ_pointwise N A β c hc hA hβ R hR

/-- Squaring the same nonnegative computed coefficient gives the null-variance factor bound with no added beta-squared error. -/
theorem complete_computed_null_factor (N d M : ℕ) (A β : ℚ) (c : InverseSquareQ)
    (hc : inverseSquareGeneratedQ N A β=some c) :
    8*(d : ℝ)*(M : ℝ)*(c.value : ℝ)^2≤32*(d : ℝ)*(M : ℝ)/(2*Real.pi/(N : ℝ))^4 :=
  inverseSquareGeneratedQ_null_coefficient N d M A β c hc

/-- The actual successful precision of the doubled loop is bounded by the same finite target bit count. -/
theorem complete_computed_precision (N : ℕ) (A β : ℚ) (c : InverseSquareQ)
    (hc : inverseSquareGeneratedQ N A β=some c) :
    c.bits≤2*max 16 (inverseSquareBitsQ N A β) :=
  inverseSquareGeneratedQ_bits N A β c hc

end QatlibTests.SCWFNullComparatorRational
