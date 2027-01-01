/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Bounds
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.PhaseExistence.Theorem4PCharacterizationGily
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact phase synthesis for the ring defect amplitude

The odd polynomial U₂ₚ₊₁/(2p+2) has the right parity and satisfies
the characterization of upper QSP responses. Hence there is a
single phase list of length 2p+1 realizing it for all real inputs.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Polynomial
open Polynomial.Chebyshev (U U_eval_neg degree_U_natCast complex_ofReal_eval_U)
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.PhaseGeometry.Phase (IsPhase)

/-- Normalized polynomial of odd order 2p+1. -/
def target (p : ℕ) : Polynomial ℂ :=
  C ((((2*p+1:ℕ):ℂ)+1)⁻¹) * U ℂ (↑(2*p+1:ℕ))

private theorem target_degree (p : ℕ) :
    (target p).degree ≤ ((2*p+1:ℕ) : WithBot ℕ) := by
  have h : ((2*p+1:ℕ):ℂ)+1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (2*p+1)
  rw [target,degree_C_mul (inv_ne_zero h),degree_U_natCast]

private theorem target_parity (p : ℕ) : HasResponseParity (2*p+1) (target p) := by
  apply Polynomial.funext
  intro z
  rw [eval_comp,eval_neg,eval_X,target,eval_mul,eval_C,U_eval_neg,
    Int.cast_negOnePow_natCast,eval_mul,eval_C,eval_mul,eval_C]
  ring

/-- Real evaluation of the normalized complex polynomial. -/
theorem target_eval (p : ℕ) (x : ℝ) :
    (target p).eval (x:ℂ) =
      (((U ℝ (↑(2*p+1:ℕ))).eval x / (((2*p+1:ℕ):ℝ)+1):ℝ):ℂ) := by
  rw [target,eval_mul,eval_C,Complex.ofReal_div,complex_ofReal_eval_U,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,div_eq_mul_inv,mul_comm]

private theorem target_norm (p : ℕ) (x : ℝ) :
    ‖(target p).eval (x:ℂ)‖ = |(U ℝ (↑(2*p+1:ℕ))).eval x| / (((2*p+1:ℕ):ℝ)+1) := by
  rw [target_eval,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos
    (show (0:ℝ) < ((2*p+1:ℕ):ℝ)+1 by positivity)]

/-- A simultaneous exact realization for all modes, with the
phase count needed for p cost rotations and p mixer rotations. -/
theorem phases (p : ℕ) :
    ∃ (b : ℂ) (zs : List ℂ), IsPhase b ∧ (∀ z ∈ zs, IsPhase z) ∧
      zs.length = 2*p+1 ∧ responseP b zs = target p := by
  have h : ∃ Q, CompletedPair (2*p+1) (target p) Q := by
    refine (theorem4PCharacterization _ _).mpr
      ⟨target_degree p,target_parity p,?_,?_,fun he => by omega⟩
    · intro x hx
      rw [Complex.normSq_eq_norm_sq]
      apply pow_le_one₀ (norm_nonneg _)
      rw [target_norm,div_le_one (by positivity)]
      exact inside _ hx
    · intro x hx
      rw [Complex.normSq_eq_norm_sq]
      apply one_le_pow₀
      rw [target_norm,one_le_div (by positivity)]
      exact outside p hx
  obtain ⟨Q,hQ⟩ := h
  obtain ⟨b,zs,hb,hz,hlen,hp,_⟩ := exists_response_of_completedPair hQ
  exact ⟨b,zs,hb,hz,hlen,hp⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
