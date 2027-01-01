/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adjoint Taylor coefficients and their exact finite-coordinate identities
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- Commuting with a fixed generator on the common domain is
real-linear, independent of any boundedness in the ambient norm. -/
def ad (A : Operator D) : Module.End ℝ (Operator D) where
  toFun B := A*B - B*A
  map_add' := by intro B C; simp only [mul_add,add_mul]; abel
  map_smul' := by intro c B; simp [smul_sub]

/-- The real-linear action of n successive brackets with A. -/
def iterate (A : Operator D) (n : ℕ) : Module.End ℝ (Operator D) :=
  (ad A)^n

/-- Adding an outer bracket increments the degree. -/
theorem iterate_succ (A B : Operator D) (n : ℕ) :
    iterate A (n+1) B = ad A (iterate A n B) := by
  rw [iterate,pow_succ']
  rfl

/-- Order-n coefficient in the adjoint Taylor series of a prefix.
The rightmost generator is the initial seed. -/
def jet : List (Operator D) → Operator D → ℕ → Operator D
  | [], B, 0 => B
  | [], _, _+1 => 0
  | A::xs, B, n => ∑ j : Fin (n+1),
      ((j.val.factorial:ℝ)⁻¹) • iterate A j.val (jet xs B (n-j.val))

/-- Finite sum over all degrees below q. -/
def truncation (xs : List (Operator D)) (B : Operator D) (q : ℕ) (u : ℝ) : Operator D :=
  ∑ n : Fin q, u^n.val • jet xs B n.val

/-- Finite truncation for the action of one pulse on a seed. -/
def single (A B : Operator D) (q : ℕ) (u : ℝ) : Operator D :=
  ∑ n : Fin q, weight u n.val • iterate A n.val B

/-- Iterated bracketing respects finite coordinates on the required
inputs. Its action need not preserve the entire finite subspace. -/
theorem Copies.iterated {B : Operator D} {F : (C : Chart D) → C.Mat}
    (h : Copies B F) (A : Operator D) (n : ℕ) :
    Copies (iterate A n B) (fun C => pfAdPower (C.matrix A) (F C) n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [iterate_succ,pfAdPower_succ]
    exact ((copies_letter A).mul ih).sub (ih.mul (copies_letter A))

/-- Each individual prefix coefficient has its original matrix
counterpart on an input-dependent finite set. -/
theorem copies_jet (xs : List (Operator D)) (B : Operator D) (n : ℕ) :
    Copies (jet xs B n) (fun C => pfConjCoeff (xs.map C.matrix) (C.matrix B) n) := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => exact copies_letter B
    | succ => exact copies_zero
  | cons A xs ih =>
    simp only [jet,List.map_cons,pfConjCoeff]
    exact copies_sum Finset.univ fun j _ =>
      ((ih (n-j.val)).iterated A j.val).smul _

/-- The Taylor polynomial is copied by taking a common finite set
over all its coefficients. -/
theorem copies_truncation (xs : List (Operator D)) (B : Operator D) (q : ℕ) (u : ℝ) :
    Copies (truncation xs B q u)
      (fun C => pfConjTrunc (xs.map C.matrix) (C.matrix B) q u) :=
  copies_sum Finset.univ fun j _ => (copies_jet xs B j.val).smul _

/-- Distribute the total degree between a pulse and its remaining
prefix. This identity is algebraic and makes no convergence claim. -/
theorem truncation_cons (A B : Operator D) (xs : List (Operator D)) (q : ℕ) (u : ℝ) :
    truncation (A::xs) B q u =
      ∑ j : Fin q, u^j.val • single A (jet xs B j.val) (q-j.val) u := by
  have aux (j : Fin q) :
      Copies (single A (jet xs B j.val) (q-j.val) u)
        (fun C => ∑ l : Fin (q-j.val),weight u l.val •
          pfAdPower (C.matrix A) (pfConjCoeff (xs.map C.matrix) (C.matrix B) j.val) l.val) :=
    copies_sum Finset.univ fun l _ => ((copies_jet xs B _).iterated A l.val).smul _
  refine (copies_truncation _ _ _ _).unique
    (copies_sum Finset.univ (fun j _ => (aux j).smul (u^j.val))) fun C => ?_
  simp only [List.map_cons,pfConjTrunc_cons,pfConjExp_taylor_ad_sum,weight]

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
