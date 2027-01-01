/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapSharpen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The energy-curvature bound for an actual input state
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


variable (D : Data E)
variable {L M a : ℝ}

/-- Physical-time estimate using the ground-energy curvature.
Here g is the common gap, v the norm of the affine slope and a
an arbitrary positive scale. -/
def sharpCost (g v a : ℝ) := 4*g⁻¹^2*v+36*g⁻¹^2*v*(a+g⁻¹*a⁻¹*v)

private theorem sharp_transfer (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t))
    (hq : ‖Q‖ ≤ 1) (hT : 0 < T) (ha : 0 < a) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hp : ∀ t ∈ Ioo (0:ℝ) 1, ‖(H t*Q-Q*D.H t)*D.P t‖ ≤ L)
    (hx : ∀ t ∈ Ioo (0:ℝ) 1, ‖(H t*Q-Q*D.H t)*D.X t‖ ≤ M) :
    ‖Q*D.P 1*U D.H T 1-U H T 1*(Q*D.P 0)‖ ≤
      T*L + M + sharpCost D.g ‖D.B‖ a/T := by
  let F := moving D H Q T
  let A := star (U H T 1)*Q*D.P 1*U D.H T 1
  have h₁ : ‖A-F 1‖ ≤ T⁻¹*(2*D.g⁻¹^2*‖D.B‖) :=
    endpoint_error D hc hh hq hT (right_mem_Icc.mpr zero_le_one)
  have h₂ := sharp_motion D hc hh hq hT ha hl hm hp hx
  have h₀ := endpoint_error D hc hh hq hT (left_mem_Icc.mpr zero_le_one)
  rw [initial hc,initial D.smooth.continuous,star_one,one_mul,mul_one,norm_sub_rev] at h₀
  have hu := unitary_U hc hh T 1
  have he : U H T 1*A = Q*D.P 1*U D.H T 1 := by
    unfold A
    simp only [← mul_assoc,hu.2,one_mul]
  rw [← he,← mul_sub,CStarRing.norm_mem_unitary_mul _ hu]
  have hstep : ‖F 1-F 0‖ ≤ T*L + M +
      T⁻¹*(36*D.g⁻¹^2*‖D.B‖*(a+D.g⁻¹*a⁻¹*‖D.B‖)) := h₂
  have hstart : ‖F 0-Q*D.P 0‖ ≤ T⁻¹*(2*D.g⁻¹^2*‖D.B‖) := h₀
  have hi : ‖A-Q*D.P 0‖ ≤ ‖A-F 1‖+(‖F 1-F 0‖+‖F 0-Q*D.P 0‖) := by
    simp only [← dist_eq_norm]
    exact (dist_triangle A (F 1) _).trans (add_le_add le_rfl (dist_triangle (F 1) (F 0) _))
  rw [sharpCost,div_eq_inv_mul]
  linarith only [hi,h₁,hstep,hstart]

/-- A bound for the actual state with explicit dependence on the
auxiliary gap and slope. At a comparable to the square root of v/g,
the main numerator scales as the three-halves power of the slope. -/
theorem sharp_state (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t))
    (hq : ‖Q‖ ≤ 1) (hT : 0 < T) (ha : 0 < a) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hp : ∀ t ∈ Ioo (0:ℝ) 1, ‖(H t*Q-Q*D.H t)*D.P t‖ ≤ L)
    (hx : ∀ t ∈ Ioo (0:ℝ) 1, ‖(H t*Q-Q*D.H t)*D.X t‖ ≤ M)
    {v : E} (hv : ‖v‖ = 1) (h₀ : D.P 0 v = v) :
    ‖Q (D.P 1 (state D.H T v 1))-state H T v 1‖ ≤
      T*L + M + sharpCost D.g ‖D.B‖ a/T + ‖Q v-v‖ := by
  have he := sharp_transfer D hc hh hq hT ha hl hm hp hx
  have ht := (Q*D.P 1*U D.H T 1-U H T 1*(Q*D.P 0)).le_opNorm v
  rw [hv,mul_one] at ht
  change ‖Q (D.P 1 (state D.H T v 1))-U H T 1 (Q (D.P 0 v))‖ ≤ _ at ht
  rw [h₀] at ht
  refine (show ‖Q (D.P 1 (state D.H T v 1))-state H T v 1‖ ≤
    ‖Q (D.P 1 (state D.H T v 1))-U H T 1 (Q v)‖ + ‖U H T 1 (Q v)-U H T 1 v‖ by
      simp only [state,← dist_eq_norm]
      exact dist_triangle _ _ _).trans (add_le_add (ht.trans he) ?_)
  rw [← map_sub]
  exact (state_norm hc hh T _ 1).le

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
