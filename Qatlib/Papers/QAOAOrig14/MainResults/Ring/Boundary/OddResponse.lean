/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Angles
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Response for an odd ring with N = 2p+1

The size differs by one from the marked even ring. Multiplying
U₂ₚ/(2p+1) by the signal variable keeps its required zeros,
restores the odd parity, and preserves both real-axis bounds.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary

open Real Polynomial
open Polynomial.Chebyshev (U U_eval_neg U_real_cos degree_U_natCast complex_ofReal_eval_U)
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.PhaseGeometry.Phase (IsPhase)
open Optimization Signal

/-- Response polynomial for the nonzero loss modes of an odd ring. -/
def oddTarget (p : ℕ) : Polynomial ℂ :=
  C ((((2*p:ℕ):ℂ)+1)⁻¹) * U ℂ (↑(2*p:ℕ)) * X

private theorem degree_bound (p : ℕ) :
    (oddTarget p).degree ≤ ((2*p+1:ℕ) : WithBot ℕ) := by
  have h : ((2*p:ℕ):ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*p)
  rw [oddTarget,degree_mul_X,degree_C_mul (inv_ne_zero h),degree_U_natCast]
  norm_cast

private theorem parity (p : ℕ) : HasResponseParity (2*p+1) (oddTarget p) := by
  apply Polynomial.funext
  intro z
  rw [eval_comp,eval_neg,eval_X,oddTarget,eval_mul,eval_X,eval_mul,eval_C,U_eval_neg,
    Int.cast_negOnePow_natCast,eval_mul,eval_C,eval_mul,eval_X,eval_mul,eval_C,pow_succ]
  ring

private theorem even_lower (p : ℕ) {x : ℝ} (h : x ∉ Set.Ioo (-1:ℝ) 1) :
    ((2*p:ℕ):ℝ)+1 ≤ |(U ℝ (↑(2*p:ℕ))).eval x| := by
  by_cases hr : 1 ≤ x
  · exact (right_bound _ hr).1.trans (le_abs_self _)
  have hl : 1 ≤ -x := by
    by_contra! hh
    exact h ⟨by linarith,lt_of_not_ge hr⟩
  have hi : Even (↑(2*p:ℕ):ℤ) := ⟨p,by push_cast; ring⟩
  apply (right_bound _ hl).1.trans
  rw [U_eval_neg,Int.negOnePow_even _ hi]
  simpa using le_abs_self ((U ℝ (↑(2*p:ℕ))).eval x)

private theorem norm_target (p : ℕ) (x : ℝ) :
    ‖(oddTarget p).eval (x:ℂ)‖ =
      |(U ℝ (↑(2*p:ℕ))).eval x| / (((2*p:ℕ):ℝ)+1) * |x| := by
  rw [oddTarget,eval_mul,eval_X,eval_mul,eval_C,norm_mul,← complex_ofReal_eval_U,
    ← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_inv,
    ← Complex.ofReal_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_mul,abs_inv,abs_of_pos (show (0:ℝ) < ((2*p:ℕ):ℝ)+1 by positivity),div_eq_mul_inv]
  ring

private theorem complete (p : ℕ) : ∃ Q, CompletedPair (2*p+1) (oddTarget p) Q := by
  refine (theorem4PCharacterization _ _).mpr
    ⟨degree_bound p,parity p,?_,?_,fun he => by omega⟩
  · intro x hx
    rw [Complex.normSq_eq_norm_sq]
    apply pow_le_one₀ (norm_nonneg _)
    rw [norm_target]
    exact (mul_le_of_le_one_right (by positivity) (abs_le.mpr hx)).trans
      ((div_le_one (by positivity)).mpr (inside _ hx))
  · intro x hx
    rw [Complex.normSq_eq_norm_sq]
    apply one_le_pow₀
    rw [norm_target]
    exact one_le_mul_of_one_le_of_one_le ((one_le_div (by positivity)).mpr (even_lower p hx))
      (le_of_not_gt (fun h => hx (abs_lt.mp h)))

/-- The odd-ring target is exactly realizable on the physical angle box. -/
theorem odd_angles (p : ℕ) :
    ∃ a ∈ box p, ∃ b u : ℂ, IsPhase b ∧ IsPhase u ∧
      responseP b (u :: gates p a.1 a.2) = oddTarget p := by
  obtain ⟨Q,hQ⟩ := complete p
  obtain ⟨b,_|⟨u,zs⟩,hb,hz,hl,he,_⟩ := exists_response_of_completedPair hQ
  · simp at hl
  obtain ⟨a,ha,ht⟩ := fill_angles p zs (fun z h => hz z (List.mem_cons_of_mem u h))
    (by simpa using hl)
  exact ⟨a,ha,b,u,hb,hz u (by simp),by rw [ht,he]⟩

/-- The required Fourier zeros at N = 2p+1. -/
theorem odd_zeros {N p : ℕ} [NeZero N] (hn : N = 2*p+1) {k : Fin N} (hk : k ≠ 0) :
    (oddTarget p).eval (cos (theta k):ℂ) = 0 := by
  have hN : 0 < N := NeZero.pos _
  have hh : (((↑(2*p:ℕ):ℤ):ℝ)+1)*theta k = (k.val:ℝ)*π := by
    have he : (((↑(2*p:ℕ):ℤ):ℝ)+1) = N := by rw [hn]; push_cast; ring
    rw [he,theta]
    field_simp
  have he := U_real_cos (theta k) (↑(2*p:ℕ))
  rw [hh,sin_nat_mul_pi] at he
  have hs := sin_pos_of_mem_Ioo (theta_range hk)
  rw [oddTarget,eval_mul,eval_mul,← complex_ofReal_eval_U,
    (mul_eq_zero.mp he).resolve_right hs.ne',Complex.ofReal_zero,mul_zero,zero_mul]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Boundary
