/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.BitDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlling a bounded-degree function by inputs of low weight

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
An independent bound for the query model used here. The cited lower bound in
reference [6] of v1 is attributed separately by the authors.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
variable [DecidableEq I] {u v : Finset I → ℂ}

namespace Degree

/-- Telescope by inserting the members of a set one at a time. -/
theorem walk {B : ℝ} (h : ∀ i T, ‖delta i u T‖ ≤ B) (S : Finset I) :
    ‖u S‖ ≤ ‖u ∅‖ + S.card * B := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have he : u (insert i s) = u s + delta i u s := by
      rw [delta,Finset.erase_eq_of_notMem hi]
      ring
    rw [he,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    refine (norm_add_le _ _).trans ?_
    linarith only [ih,h i s]

/-- Values through weight d control the whole cube by a factor polynomial
in its dimension N of degree d. This bound is uniform in the coefficients. -/
theorem growth [Fintype I] (hu : u ∈ level I n) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ T : Finset I, T.card ≤ n → ‖u T‖ ≤ B) (S : Finset I) :
    ‖u S‖ ≤ (1 + 2*(Fintype.card I:ℝ))^n * B := by
  induction n generalizing u B S with
  | zero =>
    rw [pow_zero,one_mul,trivial_level hu S]
    exact h ∅ (by simp)
  | succ n ih =>
    let c := 1 + 2*(Fintype.card I:ℝ)
    have ht : ∀ i T, ‖delta i u T‖ ≤ c^n * (2*B) := by
      intro i T
      refine ih (lower i hu) (by positivity) (fun s hs => ?_) T
      apply (norm_sub_le _ _).trans
      have h₁ := h (insert i s) ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs))
      have h₂ := h (s.erase i) ((Finset.card_le_card (Finset.erase_subset i s)).trans
        (Nat.le_succ_of_le hs))
      linarith only [h₁,h₂]
    have hp : 1 ≤ c := by unfold c; simp
    have h₀ := h ∅ (by simp)
    have hl := mul_le_mul_of_nonneg_right (one_le_pow₀ hp (n:=n)) hb
    have hw := mul_le_mul_of_nonneg_right
      (show (S.card:ℝ) ≤ Fintype.card I by exact_mod_cast S.card_le_univ)
      (show 0 ≤ c^n * (2*B) by unfold c; positivity)
    change ‖u S‖ ≤ c^(n+1)*B
    rw [pow_succ]
    have he : c^n*c*B = c^n*B + (Fintype.card I:ℝ)*(c^n*(2*B)) := by
      unfold c
      ring
    rw [he]
    linarith only [walk ht S,hw,h₀,hl]

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
