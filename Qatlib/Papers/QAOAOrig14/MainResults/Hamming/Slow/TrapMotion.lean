/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapMoving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integrating the two moving-frame errors
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral Evolution
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]
variable {H J : ℝ → (E →L[ℂ] E)} {Q : E →L[ℂ] E} {s T : ℝ}


open scoped Topology

omit [Nontrivial E] [CompleteSpace E] in
private theorem integrate {F : ℝ → (E →L[ℂ] E)} {K : ℝ} (hk : 0 ≤ K)
    (hc : ContinuousOn F (Icc (0:ℝ) 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ F x ∧ ‖deriv F x‖ ≤ K) :
    ‖F 1-F 0‖ ≤ K := by
  have ht : ContinuousOn F (closure (Ioo (0:ℝ) 1)) := by rwa [closure_Ioo zero_ne_one]
  have h (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
      ‖F y-F x‖ ≤ K := by
    have hh := (convex_Ioo (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t hh => (hd t hh).1) (fun _ hh => (hd _ hh).2) hx hy
    refine hh.trans (mul_le_of_le_one_right hk ?_)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hh (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ‖F 1-F x‖ ≤ K := by
    apply le_on_closure (h x hx) (ht.sub continuousOn_const).norm continuousOn_const
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  apply le_on_closure hh (continuousOn_const.sub ht).norm continuousOn_const
  rw [closure_Ioo zero_ne_one]
  exact left_mem_Icc.mpr zero_le_one

variable (D : Data E)
variable {L M : ℝ}

/-- Uniform mismatch bounds for the two components of the corrected
operator imply an endpoint estimate in the moving frame. -/
theorem motion (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t))
    (hq : ‖Q‖ ≤ 1) (hT : 0 < T) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hp : ∀ t ∈ Ioo (0:ℝ) 1, ‖(H t*Q-Q*D.H t)*D.P t‖ ≤ L)
    (hx : ∀ t ∈ Ioo (0:ℝ) 1, ‖(H t*Q-Q*D.H t)*D.X t‖ ≤ M) :
    ‖moving D H Q T 1-moving D H Q T 0‖ ≤
      T*L + M + T⁻¹*(48*D.g⁻¹^3*‖D.B‖^2) := by
  have hg := D.positive
  apply integrate (by positivity) (moving_continuous D hc _ _)
  intro t ht
  have h := moving_bound D hc hh hq hT ht
  refine ⟨h.1,h.2.trans (add_le_add ?_ le_rfl)⟩
  rw [Data.corrected,mul_add,mul_smul_comm]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hT.le).trans ?_
  rw [norm_smul,Data.weight_norm hT]
  have he := add_le_add (hp t ht) (mul_le_mul_of_nonneg_left (hx t ht) (inv_nonneg.mpr hT.le))
  refine (mul_le_mul_of_nonneg_left he hT.le).trans_eq ?_
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ hT.ne',one_mul]

omit [Nontrivial E] in
/-- Removing the correction at one endpoint costs its explicit
norm estimate and preserves the interface. -/
theorem endpoint_error (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t))
    (hq : ‖Q‖ ≤ 1) (hT : 0 < T) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖star (U H T s)*Q*D.P s*U D.H T s-moving D H Q T s‖ ≤
      T⁻¹*(2*D.g⁻¹^2*‖D.B‖) := by
  have he : star (U H T s)*Q*D.P s*U D.H T s = link H D.H Q T s * D.raw T s := by
    have hu := unitary_U D.smooth.continuous D.self T s
    rw [link,Data.raw,mul_assoc _ (U D.H T s),
      ← mul_assoc (U D.H T s),← mul_assoc (U D.H T s),hu.2,one_mul,mul_assoc]
  rw [he,moving,← mul_sub]
  refine ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)).trans
    (D.endpoint hs hT)
  rwa [link_norm hc hh D.smooth.continuous D.self]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
