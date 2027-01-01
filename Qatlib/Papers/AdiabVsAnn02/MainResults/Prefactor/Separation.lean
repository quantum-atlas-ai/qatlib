/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.SignedPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A first-order lower bound for the phase in distance from the wells
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

open ActionValues

/-- Distance from the closer of the two contact points. -/
def nearest (a b u : ℝ) := min |u-a| |u-b|

/-- The distance is nonnegative at every weight, inside or outside the two wells. -/
theorem nearest_nonneg (a b u : ℝ) : 0 ≤ nearest a b u :=
  le_min (abs_nonneg _) (abs_nonneg _)

/-- At least one factor is separated from zero by half the distance
between the contacts. -/
theorem nearest_pair (a b u : ℝ) :
    ((b-a)/2)*nearest a b u ≤ |pair a b u| := by
  have hl := (abs_le.mp (le_refl |u-a|)).2
  have hr := (abs_le.mp (le_refl |u-b|)).1
  unfold nearest pair
  rw [abs_mul]
  rcases le_total |u-a| |u-b| with ht|ht
  · rw [min_eq_left ht,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hl,hr,ht]) (abs_nonneg _)
  rw [min_eq_right ht]
  exact mul_le_mul_of_nonneg_right (by linarith only [hl,hr,ht]) (abs_nonneg _)

/-- A positive multiple of the distance to either well is a lower
bound for the hyperbolic sine of the phase throughout the band. -/
theorem sine_lower (hw : Wells q t θ φ) (hq : 3 ≤ q) (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ u ∈ band c,
      D*nearest (weight θ) (weight φ) u ≤ sinh (momentum q t u) := by
  let a := weight θ
  let b := weight φ
  let P := auxiliary q t
  let d := √(2*P.A*P.secant a b)
  have ha : 0 < P.A := leading hq hw.1
  have hk : 0 < P.secant a b := secant_pos hq hw
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d*((b-a)/2),mul_pos hd (half_pos (sub_pos.mpr (locations hw).2.2)),?_⟩
  intro u hu
  have he : d ≤ P.radius a b u :=
    sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hy := root_range hc hu
  rw [hyperbolic hw hq (interior hc hu),hyperbola,abs_div,abs_mul,abs_neg,
    abs_of_pos (Cubic.radius_pos ha hk u),abs_of_nonneg (sqrt_nonneg _),mul_assoc d]
  apply (mul_le_mul_of_nonneg_left (nearest_pair a b u) hd.le).trans
  rw [mul_comm d]
  apply (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
  exact le_div_self (mul_nonneg (abs_nonneg _) (hd.le.trans he)) (hc.trans_le hy.1) hy.2

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
