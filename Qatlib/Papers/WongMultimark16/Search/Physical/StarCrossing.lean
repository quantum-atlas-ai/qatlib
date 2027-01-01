/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.SplitRoots
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact crossing omitted by the polynomial rate truncation

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

/-- Eliminate the background quadratic from the cubic. -/
theorem eliminate (d g b t : ℝ) :
    cubic d g b t - (t+1)*(t^2+g*t-d*b) = (t+2)*b := by
  unfold cubic
  ring

/-- The exact crossing of the two scalar equations necessarily has
energy −2. Conversely the indicated rate condition realizes it. -/
theorem simultaneous (hb : b ≠ 0) :
    t^2+g*t-d*b = 0 ∧ cubic d g b t = 0 ↔ t = -2 ∧ 2*g+d*b = 4 := by
  constructor
  · rintro ⟨hu,hv⟩
    have hs := eliminate d g b t
    rw [hu,hv,mul_zero,sub_zero] at hs
    have ht : t = -2 := by linarith [(mul_eq_zero.mp hs.symm).resolve_right hb]
    subst t
    exact ⟨rfl,by linarith⟩
  · rintro ⟨rfl,h⟩
    constructor
    · linarith
    · unfold cubic
      linarith

/-- Dimensionless rate at the exact crossing. -/
def exactRate (d x : ℝ) := 4/(1+Real.sqrt (1+4*d*x))

/-- In unscaled units the radical equals (√(1+4d/M)−1)/d. -/
theorem exact_rate (hd : 0 < d) (hx : 0 < x) :
    x*exactRate d x = (Real.sqrt (1+4*d*x)-1)/d ∧
    (-2:ℝ)^2+exactRate d x*(-2)-d*((exactRate d x)^2*x) = 0 ∧
    cubic d (exactRate d x) ((exactRate d x)^2*x) (-2) = 0 := by
  have he := Real.sq_sqrt (by positivity : 0 ≤ 1+4*d*x)
  have hg : 0 < exactRate d x := by unfold exactRate; positivity
  refine ⟨?_,(simultaneous (by positivity)).mpr ⟨rfl,?_⟩⟩
  · unfold exactRate
    field_simp
    rw [show x*4*d = 4*d*x by ring]
    linarith
  · unfold exactRate
    field_simp
    linarith

/-- For every positive size the printed truncation fails the exact
crossing test. This rules out coincidence with *any* marked root. -/
theorem disjoint (hd : 0 < d) (hx : 0 < x) :
    marked d x (backgroundRoot d x) ≠ 0 := by
  intro h
  have hg := rate_pos d x
  have hu := background_zero hd hx
  unfold background at hu
  rw [mul_assoc d] at hu
  have hs := ((simultaneous (d := d) (b := (rate d x)^2*x) (by positivity)).mp ⟨hu,h⟩).2
  have he : 2*rate d x+d*((rate d x)^2*x)-4 = 4*d^3*x^3*((2*d*x-1)^2+4) := by
    unfold rate
    ring
  linarith [show 0 < 4*d^3*x^3*((2*d*x-1)^2+4) by positivity]

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
