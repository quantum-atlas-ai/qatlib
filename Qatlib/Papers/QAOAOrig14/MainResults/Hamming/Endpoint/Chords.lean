/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapLevels
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Concavity of the two adjacent spin couplings
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

/-- Extend the lower coupling by zero at weight zero. -/
def lower (n w : ℕ) := √((w:ℝ)*((n:ℝ)+1-w))

/-- Sum of the two incident edge weights, before the driver prefactor. -/
def spanEdge (n w : ℕ) := lower n w + edge n w

/-- Concavity of the square root of a nonnegative concave quadratic, in chord form. -/
private theorem root_chord {x y z u v p q : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : 0 ≤ (x+u)*(v-x)) (hz : 0 ≤ (z+u)*(v-z))
    (hp : p = √((x+u)*(v-x))) (hq : q = √((z+u)*(v-z))) :
    (z-y)*p+(y-x)*q ≤ (z-x)*√((y+u)*(v-y)) := by
  have ha := sub_nonneg.mpr hyz
  have hb := sub_nonneg.mpr hxy
  have hc := sub_nonneg.mpr (hxy.trans hyz)
  have hr : p^2 = (x+u)*(v-x) := hp ▸ sq_sqrt hx
  have hs : q^2 = (z+u)*(v-z) := hq ▸ sq_sqrt hz
  have h : ((z-y)*p+(y-x)*q)^2 ≤ ((z-x)*√((y+u)*(v-y)))^2 := by
    rw [mul_pow]
    calc
      _ ≤ (z-x)*((z-y)*p^2+(y-x)*q^2) := by
        linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p-q))]
      _ = (z-x)^2*((y+u)*(v-y)) - (z-y)*(y-x)*(z-x)^2 := by rw [hr,hs]; ring
      _ ≤ (z-x)^2*(√((y+u)*(v-y)))^2 := by
        apply (sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))).trans
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rcases le_total ((y+u)*(v-y)) 0 with h|h
        · exact h.trans (sq_nonneg _)
        · exact (sq_sqrt h).ge
  exact le_of_sq_le_sq h (by positivity)

/-- The kinetic contribution to the row sum has the right sign for convexity. -/
theorem span_chord {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcn : c ≤ n) :
    ((c:ℝ)-b)*spanEdge n a+((b:ℝ)-a)*spanEdge n c ≤ ((c:ℝ)-a)*spanEdge n b := by
  have hx : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hy : (b:ℝ) ≤ c := by exact_mod_cast hbc
  have hz : (c:ℝ) ≤ n := by exact_mod_cast hcn
  have h₁ := root_chord (u := 0) (v := (n:ℝ)+1) hx hy
    (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) (by linarith)) rfl rfl
  have h₂ := root_chord (u := 1) (v := (n:ℝ)) hx hy
    (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) (by linarith)) rfl rfl
  simp only [add_zero] at h₁
  unfold spanEdge lower edge
  linarith only [h₁,h₂]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
