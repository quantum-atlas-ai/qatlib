/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A physical-time bound for linear adiabatic evolution

The estimate applies to an actual solution of the time-dependent
Schrödinger equation in a nonzero complex Hilbert space. The two
endpoint terms and the integral error are kept separate.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Filter Set
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]

namespace Data
variable (D : Data E) {s t : ℝ}

open Evolution
variable {T : ℝ}

/-- Numerator of a uniform bound on leakage amplitude for the exact
affine evolution, in terms of the velocity norm and spectral gap. -/
def cost (g v : ℝ) := 4*g⁻¹^2*v+48*g⁻¹^3*v^2

/-- The transported ground projection stays close to the true
one at every normalized time. No endpoint smoothness is imposed. -/
theorem projection_error (hs : s ∈ Icc (0:ℝ) 1) (hT : 0 < T) :
    ‖D.raw T s-D.P 0‖ ≤ cost D.g ‖D.B‖/T := by
  have he : D.raw T 0 = D.P 0 := by
    rw [raw,initial D.smooth.continuous,star_one,one_mul,mul_one]
  have h := D.endpoint (s := 0) (left_mem_Icc.mpr zero_le_one) hT
  rw [norm_sub_rev,he] at h
  calc
    _ ≤ ‖D.raw T s-D.frame T s‖+‖D.frame T s-D.P 0‖ := by
      simpa only [dist_eq_norm] using dist_triangle (D.raw T s) (D.frame T s) (D.P 0)
    _ ≤ ‖D.raw T s-D.frame T s‖+(‖D.frame T s-D.frame T 0‖+
        ‖D.frame T 0-D.P 0‖) := add_le_add le_rfl (by
          simpa only [dist_eq_norm] using dist_triangle (D.frame T s) (D.frame T 0) (D.P 0))
    _ ≤ _ := by
      rw [cost,div_eq_inv_mul]
      linarith only [h,D.endpoint hs hT,D.motion hs hT]

/-- The exact evolution of a normalized initial ground vector
has a uniform state-space error bound for all times. -/
theorem state_error (hs : s ∈ Icc (0:ℝ) 1) (hT : 0 < T)
    {v : E} (hv : D.P 0 v = v) (hn : ‖v‖ = 1) :
    ‖D.P s (state D.H T v s)-state D.H T v s‖ ≤ cost D.g ‖D.B‖/T := by
  have hu := unitary_U D.smooth.continuous D.self T s
  have he : U D.H T s*(D.raw T s-D.P 0) =
      D.P s*U D.H T s-U D.H T s*D.P 0 := by
    rw [mul_sub,raw,← mul_assoc,← mul_assoc,hu.2,one_mul]
  have h := (U D.H T s*(D.raw T s-D.P 0)).le_opNorm v
  rw [CStarRing.norm_mem_unitary_mul _ hu,hn,mul_one] at h
  apply le_trans _ (h.trans (D.projection_error hs hT))
  rw [he,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,hv]
  exact le_rfl

/-- A sufficient elapsed physical time for any requested uniform
accuracy on the whole affine path. -/
theorem duration (hs : s ∈ Icc (0:ℝ) 1) (hT : 0 < T) {ε : ℝ}
    (ht : cost D.g ‖D.B‖ ≤ ε*T) {v : E} (hv : D.P 0 v = v) (hn : ‖v‖ = 1) :
    ‖D.P s (state D.H T v s)-state D.H T v s‖ ≤ ε :=
  (D.state_error hs hT hv hn).trans ((div_le_iff₀ hT).mpr ht)

end Data

end Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
