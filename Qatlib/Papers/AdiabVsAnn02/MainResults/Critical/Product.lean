/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Alignment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact two-angle trial bound in the corrected potential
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

/-- Exact trigonometric coordinates of the physical coherent state. -/
theorem angle_probabilities (hz : 0 ≤ z) :
    cos (angle z/2)^2 = home z ∧ sin (angle z/2)^2 = 1-home z ∧
    sin (angle z) = 2*span (home z) := by
  have he := cos_sq_add_sin_sq (angle z/2)
  rw [angle_ratio,mul_pow] at he
  have hp : sin (angle z/2)^2 = 1/(1+z^2) := by
    rw [eq_div_iff (by positivity : 1+z^2 ≠ 0)]
    linarith only [he]
  have ht := sin_two_mul (angle z/2)
  rw [mul_div_cancel₀ _ two_ne_zero,angle_ratio] at ht
  have hq : sin (angle z) = 2*z*sin (angle z/2)^2 := by linarith only [ht]
  rw [span_home hz,hq,hp,angle_ratio,mul_pow,hp,home]
  refine ⟨by ring,?_,by ring⟩
  field_simp
  ring

/-- The aligned projection attains the full local field. -/
theorem Align.resolution (h : Align s a b) (hs : s < 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    radial s a = s*a*(1-2*b)+2*(1-s)*span b := by
  have hd := (sub_pos.mpr hs).trans_le (radial_lower s a)
  have ht := h.bias_eq hs hb
  rw [bias,div_eq_iff hd.ne'] at ht
  apply mul_right_cancel₀ hd.ne'
  linarith only [radial_sq s a,congrArg (fun v => s*a*v) ht,
    congrArg (fun v => (1-s)*v) (h.splitting hs hb)]

/-- The minimized potential agrees with the two-spin product expectation per site. -/
theorem Align.energy (h : Align s a b) (hs : s < 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    valley s a = (1-s)*(1-span a-span b)+s*a*b := by
  rw [valley,h.resolution hs hb]
  ring

/-- The coherent state in Eq. (44) at any aligned pair has an explicit
finite excess above the two-term scalar minimum. -/
theorem product_energy (n : ℕ) (hs : s < 1) (hx : 0 < x) (hy : 0 < y)
    (ha : Align s (home x) (home y)) (hb : Align s (home y) (home x)) :
    mean (joint n (angle y) (angle x)) (bushHLam n 1 s) =
      expanded n s (home x)+radial s (home y)/2 := by
  have hu := angle_probabilities hx.le
  have hv := angle_probabilities hy.le
  rw [bushHLam,bushH0Lam_one,mean_add,mean_smul,mean_smul,bush_initial,bush_problem,
    hu.1,hv.1,hv.2.1,hv.2.2,hu.2.2,expanded,N,ha.energy hs (home_open hy),shift,
    ha.bias_eq hs (home_open hy),hb.resolution hs (home_open hx)]
  ring

/-- Ground energy comparison using the smaller of the exchanged leaf positions. -/
theorem Twin.upper (h : Twin s x y) {v : Site n → ℝ} (hv : Ground (bushHLam n 1 s) v) :
    mean v (bushHLam n 1 s) ≤ expanded n s (home x)+radial s (home y)/2 :=
  (hv.2 _ (joint_norm n (angle y) (angle x))).trans_eq
    (product_energy n h.stop h.pos (h.pos.trans_le h.order) h.align.1 h.align.2)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
