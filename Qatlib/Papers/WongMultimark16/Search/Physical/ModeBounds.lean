/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CountingNorms
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distances to the initial and intermediate physical states

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- Bound on the unscaled correction to the active-row state. -/
def rowCap (p k : ℕ) :=
  2 * Real.sqrt ((p:ℝ)*k) + (Real.sqrt p + correctionCap p k)

/-- The bridge correction to the intermediate mode has bounded norm. -/
theorem Layout.row_change (h : Layout R F k) (hm : 0 < m) (hb : Near k β) :
    ‖outgoing R F β - indicator (rows R)‖ ≤ rowCap R.card k := by
  rw [outgoing,add_assoc,add_sub_cancel_left,rowCap]
  refine (norm_add_le _ _).trans (add_le_add (h.weighted_size hb) ?_)
  rw [rho2_norm]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add le_rfl (h.correction_bound hm hb).1)) (sq_nonneg _)).trans ?_
  rw [mul_add,sq,mul_assoc,scaled_back hm]
  have hr := rho_le hm
  have hz : 0 ≤ correctionCap R.card k := by unfold correctionCap; positivity
  have h₀ := (rho_pos hm).le
  exact add_le_add (mul_le_of_le_one_left (Real.sqrt_nonneg _) hr)
    (mul_le_of_le_one_left hz ((mul_le_of_le_one_left h₀ hr).trans hr))

/-- Distance from the normalized initial state. -/
theorem Layout.input_bound (h : Layout R F k) (hm : 0 < m) (hb : Near k β) :
    ‖start m - initialMode F β‖ ≤ (ρ m)^2*(1 + 2*Real.sqrt ((R.card:ℝ)*k)) := by
  rw [mul_add,mul_one]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (flat m) _).trans
    (add_le_add (flat_error hm) ?_)
  rw [initialMode,incoming,smul_add,scaled_whole,norm_sub_rev,add_sub_cancel_left,rho2_norm]
  exact mul_le_mul_of_nonneg_left (h.weighted_size hb) (sq_nonneg _)

/-- Distance to the exact normalized superposition of active cliques. -/
theorem Layout.output_bound (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card) (hb : Near k β) :
    ‖rowMode R F β - uniform (rows R)‖ ≤ ρ R.card * ρ m * rowCap R.card k := by
  rw [rowMode,uniform_rows,Complex.ofReal_mul,← smul_sub,norm_smul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (rho_pos hp),abs_of_pos (rho_pos hm)]
  exact mul_le_mul_of_nonneg_left (h.row_change hm hb)
    (mul_nonneg (rho_pos hp).le (rho_pos hm).le)

end Qatlib.Papers.WongMultimark16.Search.Physical
