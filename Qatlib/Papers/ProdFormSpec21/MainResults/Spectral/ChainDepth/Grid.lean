/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical cost at any nontrivial phase resolution

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D n w m r L : ℕ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)}
variable {i k : Fin n} {j q : Fin (n+1)} {x y : Fin D}
variable {us vs : List (Fin n)} {gs : List (List (Fin n))}
variable {v u : Fin D → ℂ} {A B : Matrix (Fin D) (Fin D) ℂ}
variable {t a E : ℝ}

/-- At resolution 1/m the unrounded step scale is exactly N√m. -/
theorem grid_scale (N m : ℕ) : stepsScale N 1 (1/(m:ℝ)) 1 = N*Real.sqrt m := by
  simp [stepsScale]

/-- Depth factor at the same resolution, including the charge m from phase estimation. -/
theorem grid_depth (N : ℕ) (hm : 0 < m) :
    depthScale N 1 (1/(m:ℝ)) 1 = Real.sqrt N * (N*Real.sqrt m) * m := by
  rw [depth_factor N 1 1 (by positivity), grid_scale, div_div_eq_mul_div, div_one]

/-- A necessary segment count if one enforces the same sufficient step restriction. -/
theorem grid_count (hm : 0 < m) (hL : 0 < L)
    (ht : 1/(L:ℝ) ≤ Real.sqrt (1/(m:ℝ)/1)*min 1 1/(10*64*(↑(n+1):ℝ))) :
    (↑(n+1):ℝ)*Real.sqrt m ≤ L := by
  have hq : 0 < Real.sqrt (m:ℝ) := by positivity
  rw [div_one, Real.sqrt_div (by norm_num), Real.sqrt_one, min_self, mul_one] at ht
  field_simp at ht
  linarith only [ht, show (0:ℝ) ≤ (↑(n+1):ℝ)*Real.sqrt m by positivity]

/-- For two or more phase bins at least half the bin count contributes
a full controlled product, even before work-register costs. -/
theorem grid_work (hm : 2 ≤ m) (ht : n ≤ r) (L w : ℕ) :
    m*(L*n) ≤ 2*parallelCost m w L r := by
  have hh := Nat.mul_le_mul (show m ≤ 2*(m-1) by omega) (Nat.mul_le_mul_left L ht)
  rw [mul_assoc] at hh
  have hx := Nat.mul_le_mul_left (m-1) (show L*r ≤ 2*w+L*r by omega)
  unfold parallelCost
  omega

/-- Quadratic in the number of sites and of order m to the power 3/2 in
the bin count, in the repeated identical pass model. -/
theorem grid_lower (hm : 2 ≤ m) (hL : 0 < L)
    (ht : 1/(L:ℝ) ≤ Real.sqrt (1/(m:ℝ)/1)*min 1 1/(10*64*(↑(n+1):ℝ)))
    (hd : DisjointGroups ends w gs)
    (he : productStep (1/L) (labelledLayers (bond σ) gs) =
      productStep (1/L) (labelledLayers (bond σ) (sweep n))) :
    (m:ℝ) * ((↑(n+1):ℝ)*Real.sqrt m*n) ≤ 2*(parallelCost m w L gs.length:ℝ) := by
  have h := grid_count (by omega : 0 < m) hL ht
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))
    (Nat.cast_nonneg m)).trans
    (by exact_mod_cast grid_work hm (exact_unit_time hL hd he) L w)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
