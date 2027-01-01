/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed separation threshold for the two analytic branches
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
open Bifurcation
variable {x : ℝ}

/-- Sum of the physical well positions in terms of the cotangent product. -/
theorem Twin.sum (h : Twin s x y) : home x+home y = (1-x*y)/2 := by
  have he := h.circle
  rw [home,home]
  field_simp
  linarith only [he,congrArg (fun a => x*y*a) he]

/-- Useful compact bounds on the asymmetric solutions, including the
critical and one-sided terminal limits. -/
theorem Twin.bounds (h : Twin s x y) :
    x*y ≤ 6/25 ∧ 97/100 ≤ x+y ∧ x ≤ 1/2 := by
  have hx := h.pos
  have hy := hx.trans_le h.order
  have hv : x*y ≤ 6/25 := by
    by_contra! hv
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6/25) hv.le 2
    linarith only [ht,h.circle,sq_nonneg (x-y),hv]
  refine ⟨hv,?_,by linarith only [h.total,h.order]⟩
  apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 97/100) (add_pos hx hy).le).mp
  linarith only [h.circle,pow_le_pow_left₀ (mul_pos hx hy).le hv 2]

/-- Small separation keeps both cotangents in a compact critical neighborhood. -/
theorem Twin.close (h : Twin s x y) (hd : home y-home x ≤ 1/8) :
    3/8 ≤ x ∧ y ≤ 5/8 ∧ 1/8 ≤ home x := by
  have ha : 1/8 ≤ home x := by linarith only [h.bounds.1,h.sum,hd]
  have hx : 3/8 ≤ x := by
    rw [home,le_div_iff₀ (by positivity)] at ha
    apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 3/8) h.pos.le).mp
    linarith only [ha]
  exact ⟨hx,by linarith only [hx,h.total],ha⟩

/-- Away from the critical neighborhood, the lower position is small enough
for a strict comparison with the other well. -/
theorem Twin.far (h : Twin s x y) (hd : 1/8 ≤ home y-home x) : home x ≤ 27/200 := by
  by_contra! ha
  have hb : 26/100 < home y := by linarith only [ha,hd]
  have hx : 39/100 < x := by
    rw [home,lt_div_iff₀ (by positivity)] at ha
    apply (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 39/100) h.pos.le).mp
    linarith only [ha]
  have hy : 58/100 < y := by
    rw [home,lt_div_iff₀ (by positivity)] at hb
    apply (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 58/100) (h.pos.le.trans h.order)).mp
    linarith only [hb]
  linarith only [h.sum,ha,hb,mul_lt_mul_of_pos_right hx (h.pos.trans_le h.order),
    mul_lt_mul_of_pos_left hy (by norm_num : (0:ℝ) < 39/100)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
