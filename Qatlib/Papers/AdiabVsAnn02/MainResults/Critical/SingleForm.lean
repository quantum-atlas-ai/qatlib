/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Discriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A positive quartic decomposition through the bifurcation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open Bifurcation
variable {x : ℝ}

/-- Coefficient of the quartic displacement of the unsplit minimum. -/
def fourth (z : ℝ) := (z^6+5*z^4+3*z^2+3)/(4*z^2*(1+z^2)^2)

/-- Remaining coefficient of the squared displacement before inserting the stiffness. -/
def second (z a b : ℝ) :=
  b*(2*(1+z^4)*a+z*(1-z^4)*b)/(4*z^3*(1+z^2)^2)

/-- Factorization before and at the critical point. The second term
vanishes identically at zero stiffness, leaving a fourth-order well. -/
theorem Single.quartic (h : Single s z) (a b : ℝ) :
    quarticForm (s/(1-s)) (symmetricValue z) a b =
      (a-z*b)^2*(fourth z*(a-z*b)^2+stiffness z*second z a b) := by
  have hz := h.pos
  have ht : s/(1-s) = (1-z^4)/(2*z^3) := by
    rw [eq_div_iff (by positivity : (2:ℝ)*z^3 ≠ 0)]
    linarith only [h.equation]
  rw [ht]
  unfold quarticForm symmetricValue fourth second stiffness
  field_simp
  ring

/-- The quartic coefficient is positive even at the bifurcation. -/
theorem fourth_pos (hz : 0 < z) : 0 < fourth z := by
  unfold fourth;positivity

/-- The residual second-order coefficient cannot be negative. -/
theorem second_nonneg (hz : z ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ second z a b := by
  have ht := sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2 (n := 4))
  have hp := hz.1
  unfold second;positivity

/-- At any strictly interior location the quadratic coefficient before
multiplying by stiffness is strictly positive. -/
theorem second_pos (hz : z ∈ Set.Ioc (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < second z a b := by
  have ht := sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2 (n := 4))
  have hp := hz.1
  unfold second;positivity

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
