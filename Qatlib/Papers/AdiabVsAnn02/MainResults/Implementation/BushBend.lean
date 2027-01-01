/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushResponse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform control of the variation of second divided differences

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {P : Doublet n a} {Q : Doublet n b} {D : Doublet n c}

/-- Applying the centered quadratic perturbation to the response is controlled
by a single energy test, independently of the size of the matrix. -/
theorem Regular.weighted_response (h : Regular P) (h' : Regular Q) (hne : b ≠ a) (q : Bool) :
    mass₁ n (change n (response P Q q)) ≤ 3^2 := by
  have ht := h.solve h' hne q (response P Q q)
  rw [mix_self,dot_self,response_orth,mul_zero] at ht
  have hx : Q.val q-0.25*(b-a) ≤ 0.491 := by
    linarith only [h'.ceiling q,(abs_le.mp (band_diameter h.band h'.band)).1]
  have hw := h.response_bound h' hne q
  have hy := dot_le (by norm_num) (by norm_num) (h.source_bound h' hne q) hw
  linarith only [change_bound h.size h.band (response P Q q),ht,
    mul_le_mul_of_nonneg_right hx (mass_nn n (response P Q q)),hw,(abs_le.mp hy).1]

/-- Each second divided difference is bounded even as its arguments coalesce. -/
theorem Regular.bend_bound (h : Regular P) (h' : Regular Q) (hne : b ≠ a) (q : Bool) :
    |curvature P Q q| ≤ 3 := by
  exact (dot_le (by norm_num) (by norm_num) (h.probe_bound q)
    (h.response_bound h' hne q)).trans (by norm_num)

/-- Subtracting two exact response equations cancels the large common part. -/
theorem Regular.bend_change (h : Regular P) (h' : Regular Q) (h'' : Regular D)
    (hb : b ≠ a) (hc : c ≠ a) (q : Bool) :
    curvature P Q q-curvature P D q =
      (D.val q-Q.val q-0.25*(c-b))*dot n (response P Q q) (response P D q) +
        (b-c)*dot n (change n (response P Q q)) (response P D q) := by
  have ht := h.solve h' hb q (response P D q)
  have hu := h.solve h'' hc q (response P Q q)
  rw [response_orth,source,add_dot,scale_dot] at ht hu
  rw [mix_comm,exchange n (response P D q),change_swap n (response P D q)] at hu
  rw [curvature,curvature]
  linarith only [ht,hu]

/-- Quantitative oscillation bound for the second divided difference of either
individual level on the whole band. -/
theorem Regular.bend_variation (h : Regular P) (h' : Regular Q) (h'' : Regular D)
    (hb : b ≠ a) (hc : c ≠ a) (q : Bool) :
    |curvature P Q q-curvature P D q| ≤ 0.0053 := by
  have hd := band_diameter h'.band h''.band
  have ht := abs_le.mp ((h'.close h'' q).trans hd)
  have he : |D.val q-Q.val q-0.25*(c-b)| ≤ 0.000252 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    exact abs_le.mpr ⟨by linarith only [ht.1,hl,hu],by linarith only [ht.2,hl,hu]⟩
  have hx := dot_le (by norm_num) (by norm_num)
    (h.response_bound h' hb q) (h.response_bound h'' hc q)
  have hy := dot_le (by norm_num) (by norm_num)
    (h.weighted_response h' hb q) (h.response_bound h'' hc q)
  rw [h.bend_change h' h'' hb hc q]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm b c]
  exact (add_le_add (mul_le_mul he hx (abs_nonneg _) (by norm_num))
    (mul_le_mul hd hy (abs_nonneg _) (by norm_num))).trans (by norm_num)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
