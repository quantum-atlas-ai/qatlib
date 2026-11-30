/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.CanonicalField.EnergyCutoff
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Foundations.CanonicalField
open MeasureTheory
open scoped BigOperators ENNReal

/-- The shifted quartic bound can retain a positive quadratic term even when the initial
quadratic coefficient is negative. -/
example (x : ℝ) : x ^ 2 ≤ -x ^ 2 + x ^ 4 + 1 := by
  have h := quartic_quadratic_lower_bound (-1) 1 1 x (by norm_num)
  norm_num at h
  exact h

/-- Both readout laws contribute to the cutoff budget of a two-site lattice. -/
example {F P : Type} [MeasurableSpace F] [MeasurableSpace P]
    (μ : Measure F) (ν : Measure P) [IsProbabilityMeasure μ]
    (φ : F → Fin 2 → ℝ) (π : P → Fin 2 → ℝ)
    (L : LatticeEnergy (Fin 2)) (hdom : L.InFormDomain μ ν φ π)
    (ha : 0 < L.spacing) (hg : 0 < L.coupling) {E : ℝ} (hE : L.energy μ ν φ π ≤ E) :
    μ (cutoffEvent φ (fun _ => 1)) + ν (cutoffEvent π (fun _ => 1)) ≤
      2 * ENNReal.ofReal (L.shiftedBudget E (L.quarticShift 1)) +
      2 * ENNReal.ofReal (2 * L.shiftedBudget E (L.quarticShift 1)) := by
  have h := quartic_cutoff_budget L μ ν φ π hdom ha hg (δ := 1) (by norm_num)
    hE (fun _ => 1) (fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num)
  simpa [Fin.sum_univ_two, two_mul] using h
