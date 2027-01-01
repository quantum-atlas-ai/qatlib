/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Frame

@[expose] public section

/-!
# Physical time and rescaled subintervals

Use a constant overlap of two fundamental solutions to concatenate
runs with a common endpoint. This applies even to a kink in the path.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral Evolution

variable {H : ℝ → (E →L[ℂ] E)}

/-- A propagator run on a rescaled segment equals the physical evolution
over that segment. A preceding evolution remains on the right. -/
theorem subinterval (hc : Continuous H) {K : ℝ → (E →L[ℂ] E)}
    (hk : Continuous K) (hh : ∀ s, IsSelfAdjoint (K s))
    {a τ : ℝ} (he : ∀ s ∈ Icc (0 : ℝ) 1, H (a + s*τ) = K s) :
    U H 1 (a+τ) = U K τ 1 * U H 1 a := by
  let F := fun t : ℝ => U H 1 (a+t*τ)
  let V := U K τ
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F (generator K τ s * F s) s := by
    have h := (derivative hc 1 (a+s*τ)).scomp s
      (((hasDerivAt_id' s).mul_const τ).const_add a)
    have hz : τ • generator H 1 (a+s*τ) = generator K τ s := by
      rw [generator,he s hs,generator,Complex.ofReal_one,mul_one,
        ← Complex.coe_smul,smul_smul,mul_comm]
    rw [one_mul,← smul_mul_assoc,hz] at h
    exact h
  have hc' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => star (V t) * F t) 0 s := by
    have h := (derivative_adjoint hk hh τ s).fun_mul (hd _ hs)
    rw [neg_mul,mul_assoc,neg_add_cancel] at h
    exact h
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := 0)
    (fun s hs => (hc' s hs).hasDerivWithinAt) (by simp)
  have h := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have eq : star (U K τ 1) * U H 1 (a+τ) = U H 1 a := by
    simpa only [V,F,zero_mul,one_mul,add_zero,initial hk,star_one] using h
  rw [← eq,← mul_assoc,(unitary_U hk hh τ 1).2,one_mul]

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
