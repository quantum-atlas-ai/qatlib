/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Polynomials.Evaluation
public import Qatlib.Papers.OrderedInsert99.MainResults.QEquivalence
public import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
public import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.LaurentCayleyTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Hermitian Laurent windows and the real symmetric specialization
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Window

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset Polynomial

variable {n k j : ℕ}


/-- Fill negative indices by reflection, with zero off the finite window. -/
def pack (v : Fin n → ℝ) : ℤ → ℂ := complexLaurentCoefficient (fun i => (v i:ℂ))

theorem evaluate (v : Fin n → ℝ) (z : ℂ) :
    laurentEvalWindow n (pack v) z = laurentEval v z :=
  complexLaurentEval_ofReal v z

theorem off_window (v : Fin n → ℝ) (r : ℤ)
    (h : r < -(n:ℤ)+1 ∨ (n:ℤ)-1 < r) : pack v r = 0 := by
  unfold pack complexLaurentCoefficient
  rw [dite_eq_right (by omega)]

theorem reflection (v : Fin n → ℝ) (r : ℤ) : pack v (-r) = star (pack v r) := by
  by_cases h : r.natAbs < n
  · simp [pack, complexLaurentCoefficient, h]
  · simp [pack, complexLaurentCoefficient, h]

theorem initial (n : ℕ) : pack (fejerCoeffs n) = Q0Coeff n := by
  ext r : 1
  by_cases h : r.natAbs < n
  · simp [pack, complexLaurentCoefficient, h, fejerCoeffs,
      Q0Coeff, Nat.cast_sub h.le]
  · simp [pack, complexLaurentCoefficient, h, Q0Coeff, Nat.sub_eq_zero_of_le (not_lt.mp h)]

theorem final (n : ℕ) [NeZero n] (r : ℤ) : pack (Circle.last n) r = if r = 0 then 1 else 0 := by
  have hn := NeZero.pos n
  by_cases hr : r = 0
  · simp [pack, complexLaurentCoefficient, Circle.last, hr, hn]
  · by_cases h : r.natAbs < n <;>
      simp [pack, complexLaurentCoefficient, Circle.last, h, hr]

theorem embed [NeZero n] (h : exactTIProgram n k) : QSeqExists n k := by
  obtain ⟨q, h₀, hk, _, hm, hp⟩ := h
  refine ⟨fun t => pack (q t), fun _ _ => off_window _, fun _ _ => reflection _, ?_, ?_, ?_, ?_⟩
  · intro t ht z hz
    simpa only [evaluate] using hp t (mem_Icc.mpr ⟨by omega, ht⟩) z hz
  · intro t hl hu z hz
    simpa only [evaluate] using hm t (mem_Icc.mpr ⟨hl,hu⟩) z hz
  · intro r
    simp only [h₀, initial]
  · intro r
    simp only [(Circle.terminal_iff _).mp hk, final]

end Qatlib.Papers.OrderedInsert99.MainResults.Window
