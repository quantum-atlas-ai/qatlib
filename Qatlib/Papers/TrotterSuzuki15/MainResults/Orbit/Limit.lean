/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An elementary passage from fixed orders to subpolynomial cost

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- An exponent in the even-order sequence lies below every prescribed
positive exponent. -/
theorem small_exponent {α : ℝ} (ha : 0 < α) :
    ∃ k : ℕ, (((2*(k+1):ℕ):ℝ)⁻¹) < α := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt ha
  rw [one_div] at hk
  refine ⟨k, lt_of_le_of_lt ?_ hk⟩
  apply inv_anti₀ (by positivity)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- The constant for each order may be arbitrarily large. Each limit
uses just one sufficiently high fixed order. -/
theorem subpower {f : ℝ → ℕ}
    (hf : ∀ k : ℕ, ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (f ε:ℝ) * ε^(((2*(k+1):ℕ):ℝ)⁻¹) ≤ K)
    {α : ℝ} (ha : 0 < α) :
    Tendsto (fun ε => (f ε:ℝ) * ε^α) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨k,hk⟩ := small_exponent ha
  let b := (((2*(k+1):ℕ):ℝ)⁻¹)
  have hp : 0 < α-b := sub_pos.mpr hk
  obtain ⟨K,hK⟩ := hf k
  have hl : Tendsto (fun ε : ℝ => K * ε^(α-b)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => K * ε^(α-b)) :=
      continuous_const.mul (Real.continuous_rpow_const hp.le)
    simpa only [ContinuousWithinAt,Real.zero_rpow hp.ne',mul_zero]
      using! hc.continuousWithinAt (x := 0) (s := Ioi 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
    have := hε.1
    positivity
  · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
    have hn := mul_le_mul_of_nonneg_right (hK ε hε.1 hε.2)
      (Real.rpow_nonneg hε.1.le (α-b))
    rwa [mul_assoc, ← Real.rpow_add hε.1, add_sub_cancel] at hn

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
