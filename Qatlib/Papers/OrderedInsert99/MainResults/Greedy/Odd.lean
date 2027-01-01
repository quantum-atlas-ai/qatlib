/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Four
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# No exact finite greedy stopping at odd sizes greater than one
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Greedy

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)
open Momentum

variable {n k j : ℕ}


variable [NeZero n]

theorem previous {t : ℕ} (p : Idx n) (hp : p ∈ modes n (t+1))
    (hr : reflect n 0 p = p) (hs : prob n (t+1) = 1) : prob n t = 1 := by
  have hv := (fixed_iff _ _).mp hs p
  rw [evolves, wave, targetAmp, ite_eq_left ((on_mode n (t+1) p).mp hp)] at hv
  have he := Complex.ofReal_injective hv
  rw [fixed_value t p hp hr] at he
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  have he' := congrArg (fun x : ℝ => x^2) he
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at he'
  rw [probability]
  field_simp at he' ⊢
  linarith only [he']

theorem even_time {t : ℕ} (ht : (t+1)%2 = 0) (h : prob n (t+1) = 1) :
    prob n t = 1 := by
  apply previous (0 : Idx n) _ _ h
  · rw [on_mode, ht]
    rfl
  · ext
    simp [reflect]

omit [NeZero n] in
theorem odd_previous {t : ℕ} (hn : n%2 = 1) (h : prob n (t+1) = 1) : prob n t = 1 := by
  have hn' : 0 < n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  by_cases ht : (t+1)%2 = 0
  · exact even_time ht h
  let p : Idx n := ⟨n, by omega⟩
  apply previous p _ _ h
  · rw [on_mode]
    change n%2 = _
    omega
  · ext
    rw [reflect_val]
    simp only [p, Fin.val_zero, zero_add]
    rw [show 2*n-n = n by omega, Nat.mod_eq_of_lt (by omega)]

omit [NeZero n] in
theorem never_odd (hn : n%2 = 1) (hu : 1 < n) (t : ℕ) :
    prob n t < 1 := by
  let : NeZero n := ⟨by omega⟩
  induction t with
  | zero => exact unattained_at_zero hu
  | succ t ih =>
    exact lt_of_le_of_ne (unit_bound n _) (fun h => ih.ne (odd_previous hn h))

omit [NeZero n] in
theorem not_exact_odd (hn : n%2 = 1) (hu : 1 < n) (t : ℕ) :
    ¬ ExactStage n t (schedule n) :=
  fun h => (never_odd hn hu t).ne (exactStage_prob n t (by omega) _ h)

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
