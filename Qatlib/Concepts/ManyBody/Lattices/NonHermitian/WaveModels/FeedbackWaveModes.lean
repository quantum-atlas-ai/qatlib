/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
public import Mathlib.Data.Matrix.Block

/-!
# Finite wave modes with linear velocity feedback

With identity mass, stiffness `K`, damping `D`, and a feedback matrix `F`,
the displacement and velocity satisfy `u' = v` and
`v' = -K u + (F - D) v`. Multiplication of this first-order generator by
`i` uses the convention `i z' = H z`. The mode identity compares damping
and amplification in the energy of this finite model.
-/

@[expose] public section

namespace Qatlib.Concepts.NonHermitian.WaveModels

open Matrix
open Qatlib.Foundations.PureStateMath (QState Inner inner_apply inner_self inner_mulVec_left_rect)
open Qatlib.Foundations.PureStateMath.BornBridge (inner_conj_symm)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An actuator, gain, and sensor give a closed-loop velocity feedback matrix. -/
def velocityFeedback {J L : Type*} [Fintype J] [Fintype L]
    (actuator : Matrix I J ℂ) (gain : Matrix J L ℂ) (sensor : Matrix L I ℂ) : Matrix I I ℂ :=
  actuator * gain * sensor

/-- First-order displacement and velocity generator with identity mass. -/
def waveGenerator (stiffness damping feedback : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks 0 1 (-stiffness) (feedback - damping)

/-- The Schrödinger convention `i z' = H z` sends the evolution generator to `i A`. -/
def effectiveGenerator (stiffness damping feedback : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Complex.I • waveGenerator stiffness damping feedback

omit [Fintype I] in
/-- A nonzero real diagonal net damping or gain makes the effective generator non-Hermitian. -/
theorem effective_generator_nonhermitian_of_diagonal_work (K D F : Matrix I I ℂ) (i : I)
    (hne : ((F - D) i i).re ≠ 0) : ¬ (effectiveGenerator K D F).IsHermitian := by
  intro h
  have hmat : (effectiveGenerator K D F)ᴴ = effectiveGenerator K D F := h
  have hi := congrArg (fun M : Matrix (I ⊕ I) (I ⊕ I) ℂ => (M (Sum.inr i) (Sum.inr i)).im) hmat
  change ((starRingEnd ℂ) (Complex.I * (F - D) i i)).im = (Complex.I * (F - D) i i).im at hi
  apply hne
  have hre : -((F - D) i i).re = ((F - D) i i).re := by simpa [Complex.mul_im] using hi
  linarith

/-- The two blocks implement the displacement and acceleration equations. -/
theorem wave_generator_action (K D F : Matrix I I ℂ) (u v : QState I) :
    waveGenerator K D F *ᵥ Sum.elim u v =
      Sum.elim v ((F - D) *ᵥ v - K *ᵥ u) := by
  rw [waveGenerator, Matrix.fromBlocks_mulVec]
  have hl : Sum.elim u v ∘ Sum.inl = u := rfl
  have hr : Sum.elim u v ∘ Sum.inr = v := rfl
  simp [hl, hr, Matrix.neg_mulVec, sub_eq_add_neg, add_comm]

/-- The wave energy of an eigenmode, without a conventional common factor of one half. -/
noncomputable def waveEnergy (K : Matrix I I ℂ) (u v : QState I) : ℝ :=
  (Inner u (K *ᵥ u)).re + (Inner v v).re

/-- The real quadratic form of the net velocity feedback. -/
noncomputable def velocityWork (D F : Matrix I I ℂ) (v : QState I) : ℝ :=
  (Inner v ((F - D) *ᵥ v)).re

/-- The energy-weighted real part of a generator eigenvalue equals its velocity work. -/
theorem wave_mode_energy_identity {K D F : Matrix I I ℂ}
    (hK : K.IsHermitian) {u v : QState I} {rate : ℂ}
    (he : waveGenerator K D F *ᵥ Sum.elim u v = rate • Sum.elim u v) :
    rate.re * waveEnergy K u v = velocityWork D F v := by
  rw [wave_generator_action] at he
  have hv : v = rate • u := by
    funext i
    exact congrFun he (Sum.inl i)
  have ha : (F - D) *ᵥ v - K *ᵥ u = rate • v := by
    funext i
    exact congrFun he (Sum.inr i)
  have hstar : Kᴴ = K := hK
  have hherm : (Inner u (K *ᵥ u)).im = 0 := by
    have h : Inner (K *ᵥ u) u = Inner u (K *ᵥ u) := by
      rw [inner_mulVec_left_rect, hstar]
    have him := congrArg Complex.im (h.symm.trans (inner_conj_symm _ _))
    have hc : (Inner u (K *ᵥ u)).im = -(Inner u (K *ᵥ u)).im := by simpa using him
    linarith
  have hnorm : (Inner v v).im = 0 := by rw [inner_self, ← Complex.ofReal_sum, Complex.ofReal_im]
  have hleft : Inner v (K *ᵥ u) = (starRingEnd ℂ) rate * Inner u (K *ᵥ u) := by
    rw [hv, inner_apply, inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  have hright : Inner v (rate • v) = rate * Inner v v := by
    rw [inner_apply, inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  have hsub :
      Inner v (((F - D) *ᵥ v) - K *ᵥ u) = Inner v ((F - D) *ᵥ v) - Inner v (K *ᵥ u) := by
    change star v ⬝ᵥ (((F - D) *ᵥ v) - K *ᵥ u) = _
    exact dotProduct_sub _ _ _
  have h := congrArg (fun z : QState I => Inner v z) ha
  rw [hsub, hleft, hright] at h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    hherm, hnorm, mul_zero, sub_zero] at hre
  unfold waveEnergy velocityWork
  linarith

/-- For the effective generator the imaginary part controls growth, with the sign
determined by the convention `i z' = H z`. -/
theorem effective_mode_energy_identity {K D F : Matrix I I ℂ}
    (hK : K.IsHermitian) {u v : QState I} {ω : ℂ}
    (he : effectiveGenerator K D F *ᵥ Sum.elim u v = ω • Sum.elim u v) :
    ω.im * waveEnergy K u v = velocityWork D F v := by
  have hmode : waveGenerator K D F *ᵥ Sum.elim u v = (-Complex.I * ω) • Sum.elim u v := by
    have h := congrArg (fun x : QState (I ⊕ I) => (-Complex.I) • x) he
    simpa [effectiveGenerator, Matrix.smul_mulVec, smul_smul, Complex.I_mul_I] using h
  simpa [Complex.mul_re] using wave_mode_energy_identity hK hmode

/-- Bounds on the net velocity work give dissipative or amplifying spectral bounds
after division by the positive energy of the mode. -/
theorem effective_mode_spectral_bounds {K D F : Matrix I I ℂ}
    (hK : K.IsHermitian) {u v : QState I} {ω : ℂ}
    (he : effectiveGenerator K D F *ᵥ Sum.elim u v = ω • Sum.elim u v)
    (henergy : 0 < waveEnergy K u v) {lower upper : ℝ}
    (hl : lower ≤ velocityWork D F v) (hu : velocityWork D F v ≤ upper) :
    lower / waveEnergy K u v ≤ ω.im ∧ ω.im ≤ upper / waveEnergy K u v := by
  have hbalance := effective_mode_energy_identity hK he
  rw [← hbalance] at hl hu
  exact ⟨(div_le_iff₀ henergy).2 hl, (le_div_iff₀ henergy).2 hu⟩

end Qatlib.Concepts.NonHermitian.WaveModels
