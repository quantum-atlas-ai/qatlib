/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Coefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dimensionless quartic and quadratic energy terms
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
open Bifurcation

/-- The intrinsic precritical scale is the square root of stiffness. -/
def spring (Z : ℕ → ℝ) (n : ℕ) := √(stiffness (Z n))

/-- Coefficient of squared displacement on the scaled single-well grid. -/
def restoring (S Z : ℕ → ℝ) (I : ℕ → ℕ) (n : ℕ) :=
  (quarticScale (S n) (Z n) (pos n (I n))*
      (coord (unitScale (spring Z)) (origin Z) I n*aspect (spring Z) n)^2+
    quadraticScale (S n) (Z n) (pos n (I n))*proportion (spring Z) n^2)/5

private theorem algebra (n : ℕ) (hd : 0 < d) (A B h x : ℝ) :
    N n*(A*x^4+B*h^2*x^2)/d =
      (A*(x/width n d*relative n d)^2+B*(h/d)^2)/5*(x/width n d)^2 := by
  have hw := width_pos n hd
  have hv : x/width n d*relative n d = x/d := by
    rw [relative,← mul_div_assoc,div_mul_cancel₀ _ hw.ne']
  rw [hv]
  field_simp
  linarith only [congrArg (fun t => t*(A*x^4+B*h^2*x^2)) (width_identity n hd)]

/-- Exact scaled difference from the symmetric minimum at any physical layer. -/
theorem symmetric_shape (h : Single (S n) (Z n)) (hi : I n ≤ n) :
    potential S (unitScale (spring Z)) (origin Z) I n =
      restoring S Z I n*coord (unitScale (spring Z)) (origin Z) I n^2+
      (slope (S n) (origin Z n) (pos n (I n))*aspect (spring Z) n)*
        coord (unitScale (spring Z)) (origin Z) I n := by
  have hd : 0 < unitScale (spring Z) n := (core_pos n).trans_le (le_max_left _ _)
  have hh : stiffness (Z n) = spring Z n^2 := (sq_sqrt h.stable).symm
  rw [potential,scaled_energy n hd,origin,h.difference (Set.Ioo_subset_Icc_self (pos_range hi)),
    hh,algebra n hd]
  simp only [restoring,coord,scaled,origin,aspect,proportion,unitScale]
  ring

/-- Boundedness of both normalized scale ratios, needed at and before the split. -/
theorem spring_bounds (hz : Tendsto Z U (𝓝 z)) (hU : (U : Filter ℕ) ≤ atTop) :
    Scale U (unitScale (spring Z)) ∧ Limited U (proportion (spring Z)) :=
  ⟨level_scale hU (limited (stiffness_limit hz).sqrt),
    proportion_bound (Eventually.of_forall fun _ => sqrt_nonneg _)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
