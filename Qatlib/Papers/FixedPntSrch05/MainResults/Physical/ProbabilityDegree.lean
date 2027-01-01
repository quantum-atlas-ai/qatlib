/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.BitDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Degree of amplitudes, Born weights and the unmarked output event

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

/-- A single input bit as a numeric function. -/
def bit (i : I) (T : Finset I) : ℂ := if i ∈ T then 1 else 0

/-- Each individual indicator has degree at most one. -/
theorem input (i : I) : bit i ∈ level I 1 := by
  have he : bit i = monomial {i} := by funext T; simp [bit,monomial]
  rw [he]
  exact basis _ (by simp)

/-- Complex conjugation fixes monomials and preserves the degree bound. -/
theorem conjugate (h : u ∈ level I n) :
    (fun S => star (u S)) ∈ level I n := by
  unfold level at h
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨A,ha,rfl⟩ := hv
    have he : (fun S => star (monomial A S)) = monomial A := by
      funext S
      by_cases hs : A ⊆ S <;> simp [monomial,hs]
    rw [he]
    exact basis _ ha
  | zero =>
    simp only [Pi.zero_apply,star_zero]
    exact (level I n).zero_mem
  | add x y _ _ ih jh =>
    simp only [Pi.add_apply,star_add]
    exact (level _ _).add_mem ih jh
  | smul c x _ ih =>
    have he : (fun S => star ((c • x) S)) = star c • fun S => star (x S) := by
      funext S
      simp only [Pi.smul_apply,smul_eq_mul,star_mul,mul_comm]
    rw [he]
    exact (level _ _).smul_mem _ ih

/-- The squared modulus of an amplitude of degree q has degree at most 2q. -/
theorem square (h : u ∈ level I q) :
    (fun S => ((‖u S‖ ^ 2 : ℝ) : ℂ)) ∈ level I (2*q) := by
  have he : (fun S => ((‖u S‖ ^ 2 : ℝ) : ℂ)) = (fun S => star (u S)) * u := by
    funext S
    simp only [Pi.mul_apply,Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]
  rw [he,two_mul]
  exact product (conjugate h) h

/-- One extra degree accounts for testing the label actually returned. -/
theorem unmarked (i : I) (h : u ∈ level I q) :
    (fun S => ((if i ∈ S then ‖u S‖ ^ 2 else 0 : ℝ) : ℂ)) ∈ level I (2*q+1) := by
  have ht := product (square h) (input i)
  convert ht using 1
  funext S
  by_cases hs : i ∈ S <;> simp [bit,hs]

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
