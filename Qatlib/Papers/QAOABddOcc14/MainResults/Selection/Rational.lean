/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Selection.ScaledSine
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A rational objective computed from local frequencies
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

/-- Evaluate one local phase frequency by adding at most 3D+1 signed
integers. Only the bits of the corresponding truth table are accessed. -/
def localFreq (x : Row A p) : ℤ :=
  ∑ q ∈ group (presentTriples A) p, A.d q * E3Instance.clauseSign (extend x) q

/-- One marked row of the rational evaluation at a relative angle y. -/
def summand (D k : ℕ) (y : ℚ) (x : Row A p) : ℚ :=
  (A.d p * E3Instance.clauseSign (extend x) p : ℤ) *
    sine D k (y * localFreq x / 10)

/-- Average over a local truth table. -/
def entry (A : E3Instance n) (D k : ℕ) (y : ℚ) (p : Triple n) :=
  (∑ x : Row A p, summand D k y x) / (Fintype.card (Row A p) : ℚ)

/-- Full rational score. Its common normalization is positive for D ≥ 1. -/
def rate (A : E3Instance n) (D k : ℕ) (y : ℚ) : ℚ :=
  1/2 * ∑ p ∈ presentTriples A, entry A D k y p

/-- Relate a single rational summand to the signed, truncated wave. -/
theorem term_eq (hd : 0 < D) (hp : p ∈ presentTriples A) (k : ℕ) (y : ℚ) (x : Row A p) :
    (summand D k y x : ℝ) =
      Real.sqrt D * (term A p (extend x) * approx k
        (width D * y * changeAt A p (extend x))) := by
  rw [summand,Rat.cast_mul,scaled_sine hd,localFreq,← local_frequency hp]
  push_cast
  rw [cast_frequency]
  have he : (y:ℝ) * changeAt A p (extend x) / 10 / Real.sqrt D =
      width D * y * changeAt A p (extend x) := by unfold width;field_simp
  rw [he,term,spin]
  ring

/-- Locality on the exterior variables is exact for the truncated waves
as well as for the cost itself. -/
theorem entry_eq (hd : 0 < D) (hp : p ∈ presentTriples A) (k : ℕ) (y : ℚ) :
    (entry A D k y p : ℝ) =
      Real.sqrt D * truncated A p k (width D * y) := by
  rw [entry,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,truncated_eq,
    restrict hp (fun t z => t * approx k (width D * y * z))]
  simp_rw [term_eq hd hp,← Finset.mul_sum,Fintype.expect_eq_sum_div_card,mul_div_assoc]

/-- Ranking by the exact rational rule ranks the controlled Taylor model
at the corresponding physical angles. -/
theorem rate_eq (A : E3Instance n) (hd : 0 < D) (hk : Odd k) (y : ℚ) :
    (rate A D k y : ℝ) = Real.sqrt D * model A k (width D * y) := by
  rw [rate,Rat.cast_mul,Rat.cast_sum,model_eq A hk,
    Finset.sum_congr rfl (fun _ hp => entry_eq hd hp k y),← Finset.mul_sum]
  push_cast
  ring

end Qatlib.Papers.QAOABddOcc14.MainResults.Selection
