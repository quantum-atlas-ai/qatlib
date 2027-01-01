/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An energy scale and the corresponding width through the quartic regime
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
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}

/-- The inverse cube root of the full size, the critical energy scale. -/
def core (n : ℕ) := (1/N n)^(((3:ℕ):ℝ)⁻¹)

/-- Use the critical scale until a larger intrinsic splitting is available. -/
def level (n : ℕ) (r : ℝ) := max (core n) r

/-- Physical width for the trial function. -/
def width (n : ℕ) (d : ℝ) := √(1/(5*N n*d))

/-- Ratio of physical width to the chosen energy scale. -/
def relative (n : ℕ) (d : ℝ) := width n d/d

/-- Critical scale is strictly positive. -/
theorem core_pos (n : ℕ) : 0 < core n := rpow_pos_of_pos (one_div_pos.mpr (size_pos n)) _

/-- Exact cubic equation. -/
theorem core_cube (n : ℕ) : N n*core n^3 = 1 := by
  have hn := size_pos n
  rw [core,rpow_inv_natCast_pow (by positivity : 0 ≤ 1/N n) (by decide : (3:ℕ) ≠ 0),
    mul_div_cancel₀ _ hn.ne']

/-- All physical sizes have critical energy scale at most one. -/
theorem core_le_one (n : ℕ) : core n ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) zero_le_one
  rw [one_pow,← core_cube n]
  exact le_mul_of_one_le_left (pow_nonneg (core_pos n).le _) (one_le_size n)

/-- At a positive energy scale the comparison width is positive. -/
theorem width_pos (n : ℕ) (hd : 0 < d) : 0 < width n d := by
  have hn := size_pos n
  unfold width;positivity

/-- Exact balance of kinetic and potential terms in the trial width. -/
theorem width_identity (n : ℕ) (hd : 0 < d) : 5*N n*d*width n d^2 = 1 := by
  have hn := size_pos n
  rw [width,sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]

/-- The dimensionless ratio of width to splitting stays bounded through the split. -/
theorem relative_bound (hd : core n ≤ d) : relative n d ∈ Set.Icc (0:ℝ) 1 := by
  have hn := size_pos n
  have hp := (core_pos n).trans_le hd
  have hw := width_pos n hp
  refine ⟨div_nonneg hw.le hp.le,(div_le_one hp).mpr ?_⟩
  apply (sq_le_sq₀ hw.le hp.le).mp
  apply le_of_mul_le_mul_left _ (show 0 < 5*N n*d by positivity)
  rw [width_identity n hp]
  linarith only [core_cube n,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (core_pos n).le hd 3) hn.le]

/-- Either the intrinsic parameter sets the scale or the ratio of width to
scale assumes its exact critical value. -/
theorem transition (n : ℕ) (r : ℝ) :
    r/level n r = 1 ∨ 5*relative n (level n r)^2 = 1 := by
  rcases le_total (core n) r with hr|hr
  · rw [level,max_eq_right hr]
    exact Or.inl (div_self ((core_pos n).trans_le hr).ne')
  rw [level,max_eq_left hr]
  right
  have hc := core_pos n
  rw [relative,div_pow,← mul_div_assoc,div_eq_iff (by positivity)]
  apply mul_left_cancel₀ (mul_pos (size_pos n) hc).ne'
  linarith only [width_identity n hc,core_cube n]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
