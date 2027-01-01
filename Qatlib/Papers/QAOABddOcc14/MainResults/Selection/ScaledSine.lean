/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Selection.Optimum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Rational coefficients after removing the common square-root factor
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Selection

variable {n : ℕ}

open scoped BigOperators
open Incidence Readout

variable {A : E3Instance n} {p : Triple n} {D : ℕ}

open GridBound (width)
open Expansion
open scoped Nat

variable {N k : ℕ}

/-- Rational coefficient for the j-th power of y in the scaled
approximation of sqrt(D) sin(y/sqrt(D)). -/
def ratCoeff (D j : ℕ) : ℚ :=
  if Even j then 0 else (-1:ℚ)^(j/2) / ((j ! : ℚ) * D^(j/2))

/-- An odd Taylor truncation, evaluated on rationals only. -/
def sine (D k : ℕ) (y : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (k+1), ratCoeff D j * y^j

/-- Square-root cancellation term by term, including the vanishing powers. -/
theorem scaled_term (hd : 0 < D) (j : ℕ) (y : ℚ) :
    ((ratCoeff D j * y^j : ℚ) : ℝ) =
      Real.sqrt D * (sineCoeff j * ((y:ℝ) / Real.sqrt D)^j) := by
  rcases Nat.even_or_odd j with he|ho
  · simp [ratCoeff,he,even_coeff he]
  · rw [ratCoeff,ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    obtain ⟨i,rfl⟩ := ho
    rw [show (2*i+1)/2 = i by omega,odd_coeff]
    push_cast
    rw [div_pow,show Real.sqrt D ^ (2*i+1) = (D:ℝ)^i * Real.sqrt D by
      rw [pow_succ,pow_mul,Real.sq_sqrt (by positivity)]]
    field_simp

/-- The only transcendentals in the error analysis disappear from the
finite comparison rule. -/
theorem scaled_sine (hd : 0 < D) (k : ℕ) (y : ℚ) :
    (sine D k y : ℝ) = Real.sqrt D * approx k (y / Real.sqrt D) := by
  rw [sine,Rat.cast_sum,approx,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => scaled_term hd j y

end Qatlib.Papers.QAOABddOcc14.MainResults.Selection
