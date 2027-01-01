/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Response
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Wave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Frequencies of the auxiliary ring

At size 2p+2 the defect response is zero at every nonzero
frequency. This uses the exact sine identity for U₂ₚ₊₁.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Real Polynomial.Chebyshev

variable {N : ℕ} [NeZero N]

/-- Half of a Fourier angle on the auxiliary ring. -/
def theta (k : Fin N) := (k.val : ℝ) * π / N

/-- All nonzero half angles are strictly between zero and π. -/
theorem theta_range {k : Fin N} (hk : k ≠ 0) : theta k ∈ Set.Ioo 0 π := by
  have hN : 0 < N := NeZero.pos _
  have hp : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk (Fin.ext h))
  unfold theta
  refine ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm π]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast k.isLt) pi_pos

/-- At the nonzero Fourier modes the synthesized response vanishes. -/
theorem vanishes {p : ℕ} (hn : N = 2*p+2) {k : Fin N} (hk : k ≠ 0) :
    (target p).eval (cos (theta k):ℂ) = 0 := by
  have hN : 0 < N := NeZero.pos _
  have hh : (((↑(2*p+1:ℕ):ℤ):ℝ)+1)*theta k = (k.val:ℝ)*π := by
    have he : (((↑(2*p+1:ℕ):ℤ):ℝ)+1) = N := by rw [hn]; push_cast; ring
    rw [he,theta]
    field_simp
  have he := U_real_cos (theta k) (↑(2*p+1:ℕ))
  rw [hh,sin_nat_mul_pi] at he
  have hs := sin_pos_of_mem_Ioo (theta_range hk)
  rw [target_eval,(mul_eq_zero.mp he).resolve_right hs.ne',zero_div,Complex.ofReal_zero]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
