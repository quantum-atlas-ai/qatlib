/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearGuarantee
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing a physical propagator with the projected auxiliary one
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


/-- Two exact propagators with a fixed interface between them. -/
def link (H J : ℝ → (E →L[ℂ] E)) (Q : E →L[ℂ] E) (T s : ℝ) :=
  star (U H T s)*Q*U J T s

omit [Nontrivial E] in
/-- The moving interface has the norm of the original spatial cut. -/
theorem link_norm (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t))
    (jc : Continuous J) (jh : ∀ t, IsSelfAdjoint (J t)) (Q : E →L[ℂ] E) (T s : ℝ) :
    ‖link H J Q T s‖ = ‖Q‖ := by
  rw [link,CStarRing.norm_mul_mem_unitary _ (unitary_U jc jh T s),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (unitary_U hc hh T s))]

omit [Nontrivial E] in
/-- A derivative sees the mismatch of the two generators on the
fixed interface, with no assumption on either spectrum. -/
theorem link_derivative (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t))
    (jc : Continuous J) (Q : E →L[ℂ] E) (T s : ℝ) :
    HasDerivAt (link H J Q T)
      (star (U H T s)*((Complex.I*(T:ℂ)) • (H s*Q-Q*J s))*U J T s) s := by
  convert ((derivative_adjoint hc hh T s).mul_const Q).fun_mul
    (Evolution.derivative jc T s) using 1
  · rfl
  unfold generator
  simp only [neg_mul,neg_smul,smul_mul_assoc,mul_smul_comm,smul_sub,mul_neg,neg_neg]
  noncomm_ring

variable (D : Data E)

/-- The cutoff correction in a mixed moving frame. -/
def moving (D : Data E) (H : ℝ → (E →L[ℂ] E)) (Q : E →L[ℂ] E) (T s : ℝ) :=
  link H D.H Q T s*D.frame T s

/-- The mixed product is continuous including both endpoints. -/
theorem moving_continuous (hc : Continuous H) (Q : E →L[ℂ] E) (T : ℝ) :
    ContinuousOn (moving D H Q T) (Icc (0:ℝ) 1) := by
  have hu := continuous_U hc T
  have hv := continuous_U D.smooth.continuous T
  exact ((hu.star.mul continuous_const).mul hv).continuousOn.mul (D.frame_continuous T)

/-- The time derivative of the mixed product splits into an
interface term and a uniform adiabatic residual. -/
theorem moving_bound (hc : Continuous H) (hh : ∀ t, IsSelfAdjoint (H t))
    (hq : ‖Q‖ ≤ 1) (hT : 0 < T) (hs : s ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (moving D H Q T) s ∧
    ‖deriv (moving D H Q T) s‖ ≤ T*‖(H s*Q-Q*D.H s)*D.corrected T s‖ +
      T⁻¹*(48*D.g⁻¹^3*‖D.B‖^2) := by
  have h := (link_derivative hc hh D.smooth.continuous Q T s).fun_mul
    (D.frame_derivative hs hT).differentiableAt.hasDerivAt
  refine ⟨h.differentiableAt,?_⟩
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
      (D.frame_bound hs hT)
    rwa [link_norm hc hh D.smooth.continuous D.self]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
