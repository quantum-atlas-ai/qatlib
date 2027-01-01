/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.AffineDuration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equation (82) with a dimension-independent numerical constant

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

/-- The reciprocal gap scale of (80). -/
def scale (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (W : V → ℝ) :=
  144*(G.maxDegree:ℝ)^2*width W*(Fintype.card V:ℝ)^2

/-- The graph, energy-range and vertex dependence printed in (82). -/
def price (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (W : V → ℝ) :=
  (G.maxDegree:ℝ)^6*width W^3*(Fintype.card V:ℝ)^6*(width W+G.maxDegree)^2

variable [Nontrivial V]

omit [DecidableEq V] in
/-- This instance has a valid reciprocal gap scale at least one. -/
theorem scale_one (hc : G.Connected) (hx : AtLeast W x 1) : 1 ≤ scale G W := by
  have hn : 1 ≤ (Fintype.card V:ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := V)).le
  unfold scale
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (degree_one hc)))
      (lower_width hx)) (one_le_pow₀ hn)

/-- Collect all constants in the linear-time estimate without suppressing the units. -/
theorem price_bound (hc : G.Connected) (hx : AtLeast W x 1) :
    Data.cost (1/scale G W) ‖velocity G (relative W x)‖ ≤ (208*144^3)*price G W := by
  have hs := scale_one hc hx
  have hu : 0 < scale G W := by linarith
  have hm := lower_width hx
  have hd := degree_one hc
  have h := cubic_cost (one_div_pos.mpr hu) ((one_div_le_one_div_of_le zero_lt_one hs).trans
    (by norm_num)) (norm_nonneg (velocity G (relative W x)))
    (show 1 ≤ 2*(width W+G.maxDegree) by linarith)
    ((velocity_norm G zero_le_one hx).trans (by linarith))
  refine h.trans_eq ?_
  rw [one_div,inv_inv,scale,price]
  ring

/-- The linear schedule reaches probability at least 1 − ε² after a fixed multiple
of d⁶ B³ N⁶ (B+d)²/ε. The statement measures the original unshifted dynamics. -/
theorem equation_82 (hc : G.Connected) (hx : AtLeast W x 1)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, PeakedAt G W r)
    (hT : 0 < T) (ht : (208*144^3)*price G W ≤ ε*T) :
    1-ε^2 ≤ success G W id T x := by
  have hs : 0 < scale G W := lt_of_lt_of_le zero_lt_one (scale_one hc hx)
  exact linear_success (one_div_pos.mpr hs) (fun _ h => equation_80 hc hx hp h)
    zero_lt_one hx hT ((price_bound hc hx).trans ht)

/-- A concrete positive elapsed time for any fixed positive amplitude tolerance. -/
theorem sufficient (hc : G.Connected) (hx : AtLeast W x 1)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, PeakedAt G W r) (he : 0 < ε) :
    let T := (208*144^3/ε)*price G W
    0 < T ∧ 1-ε^2 ≤ ‖physical G W id T T x‖^2 := by
  have hm : 0 < width W := zero_lt_one.trans_le (lower_width hx)
  have hd : 0 < (G.maxDegree:ℝ) := zero_lt_one.trans_le (degree_one hc)
  let T := (208*144^3/ε)*price G W
  have ht : 0 < T := by unfold T price; positivity
  refine ⟨ht,?_⟩
  change 1-ε^2 ≤ ‖physical G W id T T x‖^2
  rw [← (execution G W continuous_id ht).2.2.2 x]
  apply equation_82 hc hx hp ht
  unfold T
  rw [← mul_assoc,mul_div_cancel₀ _ he.ne']

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
