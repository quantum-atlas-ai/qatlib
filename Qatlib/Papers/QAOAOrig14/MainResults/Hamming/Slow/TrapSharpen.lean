/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapDerivative
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapIntegrate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Mixed-frame motion charged to the decrease of the energy slope
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]
variable (D : Data E) {s : ℝ}


variable {H : ℝ → (E →L[ℂ] E)} {Q : E →L[ℂ] E} {a T : ℝ}

private theorem speed_linear (hs : s ∈ Ioo (0:ℝ) 1) (ha : 0 < a) :
    ‖coupling D s‖ ≤ a-D.g⁻¹*a⁻¹/2*deriv (deriv (level D)) s := by
  have hg := D.positive
  have hh : D.g*‖coupling D s‖^2 ≤ -deriv (deriv (level D)) s/2 := speed_square D hs
  field_simp
  linarith only [hh,mul_nonneg hg.le (sq_nonneg (‖coupling D s‖-a)),
    mul_nonneg hg.le (sq_nonneg a),mul_nonneg hg.le (sq_nonneg ‖coupling D s‖)]

private theorem frame_speed (hs : s ∈ Ioo (0:ℝ) 1) (hT : 0 < T) :
    ‖deriv (D.frame T) s‖ ≤ T⁻¹*(36*D.g⁻¹^2*‖D.B‖*‖coupling D s‖) := by
  have hu := Evolution.unitary_U D.smooth.continuous D.self T s
  rw [(D.frame_derivative hs hT).deriv,CStarRing.norm_mul_mem_unitary _ hu,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu),norm_smul,Data.weight_norm hT]
  exact mul_le_mul_of_nonneg_left (correction_speed D hs) (by positivity)

open Evolution

private theorem moving_speed (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t))
    (hq : ‖Q‖ ≤ 1) (hT : 0 < T) (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖deriv (moving D H Q T) s‖ ≤ T*‖(H s*Q-Q*D.H s)*D.corrected T s‖ +
      T⁻¹*(36*D.g⁻¹^2*‖D.B‖*‖coupling D s‖) := by
  have h := (link_derivative hc hh D.smooth.continuous Q T s).fun_mul
    (D.frame_derivative hs hT).differentiableAt.hasDerivAt
  unfold moving
  rw [h.deriv]
  apply (norm_add_le _ _).trans
  have hu := unitary_U D.smooth.continuous D.self T s
  apply add_le_add
  · rw [Data.frame,mul_assoc _ (U D.H T s),
      ← mul_assoc (U D.H T s),← mul_assoc (U D.H T s),hu.2,one_mul]
    simp only [mul_assoc,smul_mul_assoc]
    rw [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (unitary_U hc hh T s)),
      norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,
      ← mul_assoc,CStarRing.norm_mul_mem_unitary _ hu]
  · refine ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)).trans
      (frame_speed D hs hT)
    rwa [link_norm hc hh D.smooth.continuous D.self]

/-- A free positive scale a allows integration against the decrease
of the ground-energy slope instead of taking a worst-case estimate
of the off-diagonal coupling. -/
theorem sharp_motion (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t))
    (hq : ‖Q‖ ≤ 1) (hT : 0 < T) (ha : 0 < a) {L M : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hp : ∀ t ∈ Ioo (0:ℝ) 1, ‖(H t*Q-Q*D.H t)*D.P t‖ ≤ L)
    (hx : ∀ t ∈ Ioo (0:ℝ) 1, ‖(H t*Q-Q*D.H t)*D.X t‖ ≤ M) :
    ‖moving D H Q T 1-moving D H Q T 0‖ ≤ T*L + M +
      T⁻¹*(36*D.g⁻¹^2*‖D.B‖*(a+D.g⁻¹*a⁻¹*‖D.B‖)) := by
  let k := T⁻¹*(36*D.g⁻¹^2*‖D.B‖)
  have hg := D.positive
  have hk : 0 ≤ k := by unfold k;positivity
  apply le_trans (b := (T*L+M+k*a)+2*(k*(D.g⁻¹*a⁻¹/2))*‖D.B‖)
  · apply accumulated (q := deriv (level D)) (by positivity) (by positivity)
      (moving_continuous D hc Q T)
    intro t ht
    refine ⟨(moving_bound D hc hh hq hT ht).1,(level_smooth D ht).2,level_slope D ht,?_⟩
    have hi : T*‖(H t*Q-Q*D.H t)*D.corrected T t‖ ≤ T*L+M := by
      rw [Data.corrected,mul_add,mul_smul_comm]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hT.le).trans ?_
      rw [norm_smul,Data.weight_norm hT]
      have he := add_le_add (hp t ht) (mul_le_mul_of_nonneg_left (hx t ht) (inv_nonneg.mpr hT.le))
      refine (mul_le_mul_of_nonneg_left he hT.le).trans_eq ?_
      rw [mul_add,← mul_assoc,mul_inv_cancel₀ hT.ne',one_mul]
    refine (moving_speed D hc hh hq hT ht).trans ?_
    rw [← mul_assoc T⁻¹]
    change _+k*‖coupling D t‖ ≤ _
    linarith only [hi,mul_le_mul_of_nonneg_left (speed_linear D ht ha) hk]
  · unfold k
    exact le_of_eq (by ring)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
