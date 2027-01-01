/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency.Address
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Controlling the deviation from a target spin frequency
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound (Table)

variable {n k d : ℕ}

/-- An integer multiple of every diagonal frequency. -/
def base (k : ℕ) := 16*(k^2+1)

/-- Transverse coupling in cycles per unit time. -/
def transverse (k : ℕ) := Real.sqrt (2*base k*k)

/-- Positive eigenfrequency divided by 2π. -/
def cycles (k d : ℕ) := Real.sqrt (((base k:ℝ)*d)^2 + transverse k ^ 2)

/-- Rational approximation used only to locate a cosine. -/
def target (k d : ℕ) : ℝ := (base k:ℝ)*d + (k:ℝ)/d

theorem base_bound (k : ℕ) : 16*((k:ℝ)^2+1) = base k := by
  rw [base]
  push_cast
  rfl

theorem cycles_pos (k : ℕ) (hd : 0 < d) : 0 < cycles k d := by
  have hb : 0 < base k := by unfold base; positivity
  unfold cycles
  positivity

theorem cycles_sq (k d : ℕ) : cycles k d ^ 2 = ((base k:ℝ)*d)^2 + transverse k ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem distance_sq (k : ℕ) (hd : 0 < d) :
    target k d ^ 2 = cycles k d ^ 2 + ((k:ℝ)/d)^2 := by
  rw [target,cycles_sq,transverse,Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- Every address has the same absolute error bound in turns,
irrespective of the selected table and its coefficient magnitudes. -/
theorem deviation (k : ℕ) (hd : 0 < d) :
    0 ≤ target k d - cycles k d ∧ target k d - cycles k d ≤ 1/16 := by
  have hp := cycles_pos k hd
  have ht : 0 ≤ target k d := by unfold target; positivity
  have he := distance_sq k hd
  have ha : ((k:ℝ)/d)^2 ≤ k^2 :=
    pow_le_pow_left₀ (by positivity)
      (div_le_self (Nat.cast_nonneg k) (by exact_mod_cast hd)) 2
  have hb : 16*((k:ℝ)^2+1) ≤ target k d := by
    rw [base_bound,target]
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hd)).trans
      (le_add_of_nonneg_right (by positivity))
  have hc := sq_nonneg ((k:ℝ)/d)
  refine ⟨sub_nonneg.mpr ((sq_le_sq₀ hp.le ht).mp (by linarith only [he,hc])),?_⟩
  apply le_of_mul_le_mul_right _ (add_pos_of_nonneg_of_pos ht hp)
  nlinarith only [he,hb,hp,ha]

end Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency
