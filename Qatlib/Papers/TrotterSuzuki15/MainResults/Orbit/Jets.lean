/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Products
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite polynomial coefficients on the algebraic domain

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The coefficient of order j for a single exponential. -/
def letter (A : Operator D) (j : ℕ) : Operator D := (j.factorial:ℝ)⁻¹ • (A ^ j)

/-- Coefficients are defined by ordered convolution. No infinite
series of operators on the completion is used. -/
def jets : List (Operator D) → ℕ → Operator D
  | [], 0 => 1
  | [], _+1 => 0
  | A::xs, n => ∑ ij ∈ Finset.antidiagonal n, letter A ij.1 * jets xs ij.2

/-- Each coefficient belongs to the finite-family class. -/
theorem controlled_jets {xs : List (Operator D)} (h : ∀ A ∈ xs, ControlledBy X A) (n : ℕ) :
    ControlledBy X (jets xs n) := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => exact identity X
    | succ n => exact vanishing X
  | cons A xs ih =>
    rw [jets]
    apply controlled_sum
    intro ij _
    have ha := h A (List.mem_cons_self ..)
    exact ((ha.power ij.1).scale _).mul (ih (fun B hb => h B (List.mem_cons_of_mem A hb)) _)

/-- The chart encodes the identity without any side condition. -/
theorem copies_unit : Copies (1 : Operator D) (fun _ => 1) := by
  intro v
  refine ⟨∅,Set.finite_empty,?_⟩
  intro C _
  simp

/-- A finite power transfers under the pointwise chart comparison. -/
theorem copies_power {F : (C : Chart D) → C.Mat} (hc : Copies A F) (j : ℕ) :
    Copies (A^j) (fun C => (F C)^j) := by
  induction j with
  | zero => simp only [pow_zero]; exact copies_unit
  | succ j ih =>
    simp only [pow_succ]
    exact ih.mul hc

/-- Compression agrees with the matrix coefficient at every finite
degree if it fixes a suitable finite set for the specified vector. -/
theorem copies_jets (xs : List (Operator D)) (n : ℕ) :
    Copies (jets xs n) (fun C => suzukiSeries (xs.map C.matrix) n) := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => exact copies_unit
    | succ n => exact copies_zero
  | cons A xs ih =>
    simp only [jets,List.map_cons,suzukiSeries]
    exact copies_sum (Finset.antidiagonal n) fun ij _ =>
      ((copies_power (copies_letter A) ij.1).smul _).mul (ih ij.2)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
