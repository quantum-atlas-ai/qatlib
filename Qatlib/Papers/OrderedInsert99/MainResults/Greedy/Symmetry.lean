/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Greedy.Reflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Symmetry of the greedy path under reversal of the momentum labels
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

theorem reflected_step (r : Idx n) (t : ℕ)
    (h : ∀ q, value n t (reflect n r q) = value n t q) (p : Idx n) :
    queryStep n (wave n t) (reflect n r p) = star (queryStep n (wave n t) p) := by
  let e := (reflect_involutive n r).toPerm
  unfold queryStep
  rw [← Equiv.sum_comp e, star_sum]
  apply sum_congr rfl
  intro q _
  change queryAmp n (reflect n r p) (reflect n r q) * wave n t (reflect n r q) = _
  rw [conjugate_query, wave, h, wave, star_mul]
  simp [mul_comm]

theorem reflected_value (r : Idx n) (t : ℕ)
    (h : ∀ q, value n t (reflect n r q) = value n t q) (p : Idx n) :
    value n (t+1) (reflect n r p) = value n (t+1) p := by
  rw [step, step, reflected_step r t h, norm_star]

theorem even (n t : ℕ) [NeZero n] (p : Idx n) :
    value n t (reflect n 0 p) = value n t p := by
  induction t generalizing p with
  | zero =>
    have he : (reflect n 0 p).val = 0 ↔ p.val = 0 := by
      have hn : (reflect n 0 (0 : Idx n)) = 0 := by
        ext
        simp [reflect]
      constructor
      · intro h
        have hp : reflect n 0 p = 0 := Fin.ext h
        exact congrArg Fin.val ((reflect_involutive n 0).injective (hp.trans hn.symm))
      · intro h
        rw [show p = 0 from Fin.ext h, hn]
        rfl
    simp [value, he]
  | succ t ih => exact reflected_value 0 t ih p

theorem fixed_value (t : ℕ) (p : Idx n) (hp : p ∈ modes n (t+1))
    (hr : reflect n 0 p = p) : value n (t+1) p = total n t / n := by
  have he := reflected_step 0 t (even n t) p
  rw [hr] at he
  have hi := congrArg Complex.im he
  rw [Complex.star_def, Complex.conj_im] at hi
  have hz : (queryStep n (wave n t) p).im = 0 := by linarith
  have hh : queryStep n (wave n t) p = ((total n t / n:ℝ):ℂ) :=
    Complex.ext (query_re t p hp) hz
  rw [step, hh, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (total_nonneg n t) (Nat.cast_nonneg _))]

end Qatlib.Papers.OrderedInsert99.MainResults.Greedy
