/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.PairCost
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A phase primitive with only logarithmic loss in lattice units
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

variable {L d σ H : ℝ}

/-- The physical momentum with either sign of the turning-point correction. -/
def incline (q : ℕ) (t a b d σ u : ℝ) := momentum q t u+σ*shield d a b u

/-- Primitive of the corrected momentum. -/
def adjusted (q : ℕ) (t a b d σ u : ℝ) := primitive q t u+σ*weightCost d a b u

/-- Exponent sampled at successive lattice points. -/
def travel (q : ℕ) (t a b d σ : ℝ) (n i : ℕ) :=
  (n:ℝ)*adjusted q t a b d σ (position n i)

/-- The modified primitive is differentiable including at both wells. -/
theorem adjusted_deriv (q : ℕ) (ht : t < 1) (a b : ℝ) (hd : 0 < d)
    (σ : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (adjusted q t a b d σ) (incline q t a b d σ u) u :=
  (primitive_deriv q ht hu).add ((weightCost_deriv hd a b u).const_mul σ)

/-- Every two points in the physical interval have distance at most one. -/
theorem unit_distance (hu : u ∈ Set.Ioo (0:ℝ) 1) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    |u-v| ≤ 1 :=
  abs_le.mpr ⟨by linarith only [hu.1,hv.2],by linarith only [hu.2,hv.1]⟩

/-- The size-dependent correction contributes at most a logarithm
to the lattice exponent, with an explicit coefficient. -/
theorem travel_loss (q : ℕ) (t : ℝ) (h : Scale H n d) (hσ : |σ| = 1)
    (hc : Admissible a b c) (hu : position n i ∈ band c) :
    |travel q t a b d σ n i-n*primitive q t (position n i)| ≤ 4*H*log n := by
  have h₁ := unit_distance (interior hc.1 hu) (interior hc.1 hc.wells.1)
  have h₂ := unit_distance (interior hc.1 hu) (interior hc.1 hc.wells.2)
  have ht := weightCost_bound h.1 h.2.2.2.2.1 h₁ h₂
  rw [travel,adjusted,mul_add,add_sub_cancel_left,abs_mul,abs_mul,hσ,one_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans_eq
  rw [← mul_assoc,h.cancel]
  ring

/-- A scale-independent upper bound for the two corrected slopes. -/
theorem incline_bound (ht : t < 1) (hc : 0 < c) (hr : Regularity q t a b c L)
    (h : Scale H n d) (hσ : |σ| = 1) (hu : u ∈ band c) :
    |incline q t a b d σ u| ≤ L+2 := by
  have he := shield_bounds h.2.2.1 a b u
  apply (abs_add_le _ _).trans
  rw [abs_mul,hσ,one_mul,abs_of_pos he.1,
    abs_of_nonneg (momentum_nonneg q ht (interior hc hu))]
  exact add_le_add (hr.2.1 _ hu) (by linarith only [he.2,h.2.2.2.1])

/-- The Lipschitz loss due to both corrections is at most two. -/
theorem incline_lip (hr : Regularity q t a b c L) (hd : 0 < d) (hσ : |σ| = 1)
    (hu : u ∈ band c) (hv : v ∈ band c) :
    |incline q t a b d σ u-incline q t a b d σ v| ≤ (L+2)*|u-v| := by
  unfold incline
  rw [add_sub_add_comm,← mul_sub,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,hσ,one_mul]
  exact add_le_add (hr.2.2.2 u hu v hv) (shield_lip hd a b u v)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
