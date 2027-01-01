/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.RetainedRoots
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two retained roots for the fully marked clique and one extra mark

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

/-- Radical in the background (d=2) and the fully marked (d=1) star. -/
def radicalRoot (d x : ℝ) := Real.sqrt (1+4*d*x)

/-- The positive correction, rationalized at x=0. -/
def adjust (d x : ℝ) := 2*d/(1+radicalRoot d x)

/-- The B.2 jumping rate after rationalization. -/
def packedRate (x : ℝ) := (radicalRoot 2 x+radicalRoot 1 x)/2

/-- The two retained equations at a common unscaled rate. -/
def rootEnergy (d x γ : ℝ) := -(γ/x)*(1+radicalRoot d x)/2

/-- The rationalization gives exactly the displayed crossing. -/
theorem radical_difference (hx : 0 < x) :
    packedRate x * (radicalRoot 2 x-radicalRoot 1 x) = 2*x := by
  unfold packedRate radicalRoot
  linear_combination Real.sq_sqrt (by positivity : 0 ≤ 1+4*2*x) / 2 -
    Real.sq_sqrt (by positivity : 0 ≤ 1+4*1*x) / 2

/-- The background and shifted fully marked branches coincide at
exactly the rate in B.2. -/
theorem packed_crossing (hx : 0 < x) :
    rootEnergy 2 x γ = rootEnergy 1 x γ - 1 ↔ γ = packedRate x := by
  have he := radical_difference hx
  have hn : radicalRoot 2 x - radicalRoot 1 x ≠ 0 :=
    fun h => by rw [h,mul_zero] at he; linarith
  unfold rootEnergy
  constructor
  · intro h
    field_simp at h
    apply mul_right_cancel₀ hn
    linarith
  rintro rfl
  field_simp
  linarith

/-- First-order radical identity. -/
theorem adjust_eq (hd : 0 < d) (hx : 0 < x) :
    radicalRoot d x = 1+2*x*adjust d x := by
  unfold adjust radicalRoot
  field_simp
  linarith [Real.sq_sqrt (by positivity : 0 ≤ 1+4*d*x)]

/-- The correction obeys its own scalar quadratic. -/
theorem adjust_quad (hd : 0 < d) (hx : 0 < x) :
    adjust d x = d-x*(adjust d x)^2 := by
  have he : (radicalRoot d x)^2 = 1+4*d*x := Real.sq_sqrt (by positivity)
  rw [adjust_eq hd hx] at he
  apply mul_left_cancel₀ hx.ne'
  linarith

/-- Exact remainder of the critical rate in B.2 after the term 3/M. -/
theorem packed_expansion (hx : 0 < x) :
    packedRate x = 1+3*x-x^2*((adjust 2 x)^2+(adjust 1 x)^2) := by
  rw [packedRate,adjust_eq (by norm_num) hx,adjust_eq (by norm_num) hx]
  linear_combination x * adjust_quad (by norm_num : (0:ℝ) < 2) hx +
    x * adjust_quad (by norm_num : (0:ℝ) < 1) hx

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
