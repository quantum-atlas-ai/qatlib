/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CliqueLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A small signed detuning at the actual top value

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {n k r m : ℕ} {f g : ℕ → unitInterval} {p : unitInterval} {a b c d x t ε : ℝ}

/-- Positive characteristic mismatch 1−γλ₁ on the complete graph
with the rate still calibrated to p. -/
def mismatch (n : ℕ) := 1-((n:ℝ)-1)/scale n (almostClique n)

/-- The normalized top value lies within distance 1/n of one. -/
theorem mismatch_bounds (hn : 1 < n) :
    0 ≤ mismatch n ∧ mismatch n ≤ 1/(n:ℝ) := by
  have hp : 0 < n := by omega
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  have hd : 0 < scale n (almostClique n) := mul_pos (by positivity) (interior hn).1
  have hs : 1/(n:ℝ)^3 ≤ 1/(n:ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact le_self_pow₀ hx (by decide)
  have hl : (n:ℝ)-1 ≤ scale n (almostClique n) := by
    have ha := almostClique_eq n
    rw [← ha,le_div_iff₀ (by positivity : 0 < (n:ℝ))] at hs
    unfold scale
    linarith
  have hu : scale n (almostClique n) ≤ (n:ℝ) :=
    mul_le_of_le_one_right (by positivity) (almostClique n).2.2
  constructor
  · exact sub_nonneg.mpr ((div_le_one hd).mpr hl)
  have he := div_le_div_of_nonneg_left (sub_nonneg.mpr hx) hd hu
  have hv : ((n:ℝ)-1)/n = 1-1/(n:ℝ) := by field_simp
  unfold mismatch
  linarith

/-- This signed mismatch is in the corrected window. -/
theorem mismatch_window (hn : 1 < n) : |mismatch n| ≤ ρ n := by
  have hp : 0 < n := by omega
  obtain ⟨hl,hu⟩ := mismatch_bounds hn
  rw [abs_of_nonneg hl]
  rw [← rho_sq,sq] at hu
  exact hu.trans (mul_le_of_le_one_right (rho_pos hp).le (rho_le hp))

/-- The n-scaled square tends to zero, so the frequency error in
equation 57 survives taking large orders. -/
theorem mismatch_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*mismatch n^2) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  filter_upwards [eventually_gt_atTop 1] with n hn
  obtain ⟨hl,hu⟩ := mismatch_bounds hn
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 2) (Nat.cast_nonneg _))
  have hp : 0 < n := by omega
  exact le_of_eq (by field_simp)

/-- The frequency in the proposed time units is computed by an
ordinary positive square root. -/
theorem frequency_units (hn : 0 < n) (δ : ℝ) :
    frequency n δ * Real.sqrt n = Real.sqrt (1+(n:ℝ)*δ^2/4) := by
  have hu := frequency_pos hn δ
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,frequency_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith [rho_square hn]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
