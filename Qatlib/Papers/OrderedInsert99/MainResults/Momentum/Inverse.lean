/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Momentum.Transform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Inverse transforms and the parity-changing query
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


variable {t : ℕ} [NeZero n]

theorem encode_decode {x : Idx n → ℂ} (hx : Supported t x) : encode t (decode x) = x := by
  ext p : 1
  rw [encode]
  split
  next hp =>
    rw [kernel, sum_eq_single p]
    · simp [orthogonal p p rfl]
    · intro q _ hqp
      by_cases hq : q.val%2 = t%2
      · rw [orthogonal p q (hp.trans hq.symm), ite_eq_right hqp, zero_mul]
      · rw [hx _ hq, mul_zero]
    · simp
  next hp => exact (hx p hp).symm

theorem decode_encode (t : ℕ) (a : Fin n → ℂ) : decode (encode t a) = a :=
  injective t (encode_decode (supported t a))

theorem query_decode {x : Idx n → ℂ} (hx : Supported t x) :
    queryStep n x = encode (t+1) (decode x) := by
  ext p : 1
  rw [encode, queryStep]
  split
  next hp =>
    rw [kernel]
    apply sum_congr rfl
    intro q _
    by_cases hq : q.val%2 = t%2
    · rw [change_basis p q (by omega)]
    · simp [hx q hq]
  next hp =>
    apply sum_eq_zero
    intro q _
    by_cases hq : q.val%2 = t%2
    · rw [queryAmp, ite_eq_right (by omega), zero_mul]
    · simp [hx q hq]

theorem query_encode (t : ℕ) (a : Fin n → ℂ) :
    queryStep n (encode t a) = encode (t+1) a := by
  rw [query_decode (supported _ _), decode_encode]

theorem query_norm {x : Idx n → ℂ} (hx : Supported t x) :
    ∑ p, Complex.normSq (queryStep n x p) = ∑ p, Complex.normSq (x p) := by
  rw [query_decode hx, parseval, ← parseval t, encode_decode hx]

end Qatlib.Papers.OrderedInsert99.MainResults.Momentum
