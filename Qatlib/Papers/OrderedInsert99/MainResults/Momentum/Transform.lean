/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Momentum.Amplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized parity Fourier transform and its coefficient inverse
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Momentum

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)

variable {n k j : ℕ}


/-- A state on the doubled register vanishes off the active parity class. -/
def Supported (t : ℕ) (x : Idx n → ℂ) : Prop := ∀ p, p.val%2 ≠ t%2 → x p = 0

/-- Fourier transform of a coefficient vector on the two copies of the list. -/
def encode (t : ℕ) (a : Fin n → ℂ) (p : Idx n) : ℂ :=
  if p.val%2 = t%2 then (sqrt n:ℂ)⁻¹ * tiPolyEval a (tiMomentumRoot n p) else 0

/-- Inverse transform on either parity class. -/
def decode (x : Idx n → ℂ) (i : Fin n) : ℂ :=
  (sqrt n:ℂ)⁻¹ * ∑ q, x q * (tiMomentumRoot n q ^ i.val)⁻¹

theorem supported (t : ℕ) (a : Fin n → ℂ) : Supported t (encode t a) :=
  fun _ h => ite_eq_right h

variable [NeZero n]

theorem as_gate (t : ℕ) (a : Fin n → ℂ) :
    encode t a = ApplyGate (QFTMatrix (2*n))ᴴ (tiPolynomialState n t a) :=
  funext fun p => (ti_polynomial_fourier n t a p).symm

theorem parseval (t : ℕ) (a : Fin n → ℂ) :
    ∑ p, Complex.normSq (encode t a p) = ∑ i, Complex.normSq (a i) := by
  rw [as_gate]
  exact (sum_normSq_mulVec_of_mem_unitaryGroup
    (Unitary.star_mem (qftMatrix_unitary (by have := NeZero.pos n; omega : 0 < 2*n)))
    (tiPolynomialState n t a)).trans (ti_state_norm_sum _ _ _)

theorem injective (t : ℕ) : Function.Injective (encode (n := n) t) := by
  intro a b he
  rw [as_gate, as_gate] at he
  have hv := ti_fourier_injective _ _ _ he
  ext i : 1
  have hi := congrFun hv (⟨i.val,by omega⟩ : Idx n)
  rw [ti_state_first n t a i, ti_state_first n t b i] at hi
  exact mul_left_cancel₀ (by simp) hi

omit [NeZero n] in
theorem kernel (x : Idx n → ℂ) (p : Idx n) :
    (sqrt n:ℂ)⁻¹ * tiPolyEval (decode x) (tiMomentumRoot n p) =
    ∑ q, overlap p q * x q := by
  have hs : (sqrt n:ℂ) * (sqrt n:ℂ) = n := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
  unfold tiPolyEval decode overlap ratio
  simp only [mul_assoc, ← mul_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  simp only [div_eq_mul_inv, sum_mul, mul_pow, inv_pow]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc, ← mul_inv_rev, hs]
  ring

end Qatlib.Papers.OrderedInsert99.MainResults.Momentum
