/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearFrame
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# From the interior derivative to the whole interval

The mean-value bound applies first on the open interval. Continuity
at both ends gives the same estimate on the closed interval.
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

variable {T : ℝ}

/-- The corrected quantity changes by at most the residual over
the entire physical schedule, including the two boundary points. -/
theorem motion (hs : s ∈ Icc (0:ℝ) 1) (hT : 0 < T) :
    ‖D.frame T s-D.frame T 0‖ ≤ T⁻¹*(48*D.g⁻¹^3*‖D.B‖^2) := by
  let K := T⁻¹*(48*D.g⁻¹^3*‖D.B‖^2)
  have hg := D.positive
  have hk : 0 ≤ K := by unfold K; positivity
  have hc : ContinuousOn (D.frame T) (closure (Ioo (0:ℝ) 1)) := by
    rw [closure_Ioo zero_ne_one]
    exact D.frame_continuous _
  have h (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
      ‖D.frame T y-D.frame T x‖ ≤ K := by
    have hd := (convex_Ioo (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (D.frame_derivative ht hT).differentiableAt) (fun _ ht => D.frame_bound ht hT)
      hx hy
    refine hd.trans (mul_le_of_le_one_right hk ?_)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hh (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ‖D.frame T s-D.frame T x‖ ≤ K := by
    apply le_on_closure (h x hx) (hc.sub continuousOn_const).norm continuousOn_const
    rwa [closure_Ioo zero_ne_one]
  apply le_on_closure hh (continuousOn_const.sub hc).norm continuousOn_const
  rw [closure_Ioo zero_ne_one]
  exact left_mem_Icc.mpr zero_le_one

/-- Projection in the moving frame, with no correction. -/
def raw (T s : ℝ) := star (Evolution.U D.H T s)*D.P s*Evolution.U D.H T s

omit [Nontrivial E] in
/-- The moving projection and its corrected version differ only by
the size of the explicit correction. -/
theorem endpoint (hs : s ∈ Icc (0:ℝ) 1) (hT : 0 < T) :
    ‖D.raw T s-D.frame T s‖ ≤ T⁻¹*(2*D.g⁻¹^2*‖D.B‖) := by
  have hu := Evolution.unitary_U D.smooth.continuous D.self T s
  rw [raw,frame,← sub_mul,← mul_sub,CStarRing.norm_mul_mem_unitary _ hu,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu),corrected,
    show D.P s-(D.P s+weight T • D.X s) = -(weight T • D.X s) by abel,
    norm_neg,norm_smul,weight_norm hT]
  exact mul_le_mul_of_nonneg_left (D.bound_X hs) (by positivity)

end Data

end Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
