/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Factorial remainder control for skew conjugating words
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


variable {M : ℝ}

/-- A uniform norm bound for nested commutators seeded by B. -/
theorem nested_bound (w : List (Matrix I I ℂ)) (B : Matrix I I ℂ)
    (h : ∀ X ∈ w, ‖X‖ ≤ M) :
    ‖pfNestedCommList (B::w)‖ ≤ (2*M)^w.length * ‖B‖ := by
  induction w generalizing B with
  | nil => simp [pfNestedCommList]
  | cons X xs ih =>
    have hX := h X List.mem_cons_self
    have hm := (norm_nonneg X).trans hX
    change ‖pfNestedCommList (pfComm X B :: xs)‖ ≤ (2*M)^(xs.length+1) * ‖B‖
    rw [pow_succ,mul_assoc]
    exact (ih _ fun Y hy => h Y (List.mem_cons_of_mem X hy)).trans
      (mul_le_mul_of_nonneg_left (comm_bound B hX) (by positivity))

/-- Operator bound on a single coefficient. The trajectory estimate
will use the sharper readout version instead. -/
theorem coeff_norm (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ) (n : ℕ)
    (h : ∀ X ∈ xs, ‖X‖ ≤ M) :
    ‖pfConjCoeff xs B n‖ ≤ weight (xs.length * (2*M)) n * ‖B‖ := by
  have hm : ∀ w : List (Matrix I I ℂ), w.length = n → (∀ Y ∈ w, Y ∈ xs) →
      ‖pfNestedCommList (B::w)‖ ≤ (2*M)^n * ‖B‖ := by
    intro w hw hs
    rw [← hw]
    exact nested_bound w B fun X hx => h X (hs _ hx)
  refine (coefficient xs B n (LinearMap.id (R := ℝ)) hm).trans_eq ?_
  rw [weight,weight,mul_pow]
  ring

/-- Factorials from one exponential and the shorter conjugating
word both survive in the error at a fixed order split. -/
theorem split_bound (xs : List (Matrix I I ℂ)) (X B : Matrix I I ℂ)
    (hX : Xᴴ = -X) (hx : ‖X‖ ≤ M) (h : ∀ Y ∈ xs, ‖Y‖ ≤ M)
    (j l : ℕ) (t : ℝ) :
    ‖t^j • (pfConjExp X (pfConjCoeff xs B j) t -
      pfTaylorBefore (pfConjExp X (pfConjCoeff xs B j)) l t)‖ ≤
        weight (xs.length * (2*M*|t|)) j * weight (2*M*|t|) l * ‖B‖ := by
  have hm := (norm_nonneg X).trans hx
  have hd := (ad_bound (pfConjCoeff xs B j) l hx).trans
    (mul_le_mul_of_nonneg_left (coeff_norm xs B j h) (by positivity))
  rw [norm_smul,Real.norm_eq_abs,abs_pow]
  refine (mul_le_mul_of_nonneg_left
    (pf_conjugation_single_skew X (pfConjCoeff xs B j) l t hX) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ |t|^l))
    (by positivity : 0 ≤ (l.factorial:ℝ))) (by positivity : 0 ≤ |t|^j)).trans_eq ?_
  simp only [weight,mul_pow]
  ring

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
