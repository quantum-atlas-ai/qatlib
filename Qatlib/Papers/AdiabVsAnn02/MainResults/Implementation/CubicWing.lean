/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.SignedPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed characteristics from either minimum of the cubic cost

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open ActionValues

/-- Affine distance to the opposite well, positive on the side containing a. -/
def turn (a b x : ℝ) := if a < b then b-x else x-b

/-- Continue the phase past its own turning point and stop at the other one. -/
def lane (a b : ℝ) := {x | x ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < turn a b x}

/-- Signed sinh of the momentum divided by distance from the starting well. -/
def incline (q : ℕ) (t a b x : ℝ) :=
  turn a b x*(auxiliary q t).radius a b x/√(arc x)

/-- The derivative of the action directed away from a. -/
def pitch (q : ℕ) (t a b x : ℝ) := arsinh ((x-a)*incline q t a b x)

/-- Conditions shared by the two orientations of the physical pair of wells. -/
structure Wing (q : ℕ) (t a b : ℝ) : Prop where
  time : t ∈ Set.Ioo (0:ℝ) 1
  start : a ∈ Set.Ioo (0:ℝ) 1
  stop : b ∈ Set.Ioo (0:ℝ) 1
  sep : a ≠ b
  lead : 0 < (auxiliary q t).A
  chord : 0 < (auxiliary q t).secant a b
  phase : ∀ x ∈ Set.Ioo (0:ℝ) 1, momentum q t x = |pitch q t a b x|

private theorem interchange (P : Cubic) (a b : ℝ) : P.secant a b = P.secant b a := by
  unfold Cubic.secant Cubic.bend
  ring

private theorem reflect (P : Cubic) (a b x : ℝ) : P.radius a b x = P.radius b a x := by
  rw [Cubic.radius,Cubic.radius,Cubic.residual,Cubic.residual,interchange P a b]
  unfold Cubic.axis Cubic.bend
  rw [add_comm a b]

/-- The physical wells define both orientations using the same discriminant. -/
theorem wings (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    Wing q t (weight θ) (weight φ) ∧ Wing q t (weight φ) (weight θ) := by
  obtain ⟨hl,hr,hs⟩ := locations hw
  have he := leading hq hw.1
  have hc := secant_pos hq hw
  refine ⟨⟨hw.1,hl,hr,hs.ne,he,hc,?_⟩,⟨hw.1,hr,hl,hs.ne',he,?_,?_⟩⟩
  · intro x hx
    rw [Prefactor.signed_phase hw hq hx,pitch]
    congr 2
    unfold Prefactor.hyperbola pair incline turn
    rw [ite_eq_left hs]
    ring
  · rwa [interchange]
  intro x hx
  rw [Prefactor.signed_phase hw hq hx,pitch,← abs_neg (arsinh _),← arsinh_neg]
  congr 2
  unfold Prefactor.hyperbola pair incline turn
  rw [ite_eq_right hs.not_gt,reflect _ (weight φ)]
  ring

/-- The starting well lies in its own interval. -/
theorem Wing.center (hw : Wing q t a b) : a ∈ lane a b := by
  refine ⟨hw.start,?_⟩
  unfold turn
  split
  · exact sub_pos.mpr ‹a < b›
  exact sub_pos.mpr (lt_of_le_of_ne (not_lt.mp ‹¬a < b›) hw.sep.symm)

/-- The distance function is continuous also at the excluded endpoint. -/
theorem turn_cont (a b : ℝ) : Continuous (turn a b) := by
  unfold turn
  by_cases h : a < b <;> simp only [h,ite_true,ite_false] <;> fun_prop

/-- Each side is open. -/
theorem lane_open (a b : ℝ) : IsOpen (lane a b) :=
  isOpen_Ioo.inter (isOpen_lt continuous_const (turn_cont a b))

/-- Each side is an interval. -/
theorem lane_convex (a b : ℝ) : Set.OrdConnected (lane a b) := by
  constructor
  intro x hx y hy z hz
  refine ⟨Set.ordConnected_Ioo.1 hx.1 hy.1 hz,?_⟩
  have h₁ := hx.2
  have h₂ := hy.2
  unfold turn at *
  by_cases h : a < b <;> simp only [h,ite_true,ite_false] at h₁ h₂ ⊢ <;>
    linarith only [h₁,h₂,hz.1,hz.2]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
