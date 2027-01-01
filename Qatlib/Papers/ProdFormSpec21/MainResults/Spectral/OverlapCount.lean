/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.WeightedReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting overlapping local terms before assigning simultaneous gates
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {τ : Type*} {N : ℕ} {J₀ : ℝ}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs : List (List τ)} {a₀ b₀ : τ}
variable {c₀ W₀ r₀ : ℕ}


/-- The number of terms meeting the support of a given term,
with repetitions in the sum counted separately. -/
def overlapCount (sites : τ → Finset (Fin N)) (a : τ) : List τ → ℕ
  | [] => 0
  | b::us => (if Disjoint (sites a) (sites b) then 0 else 1) + overlapCount sites a us

/-- Count the terms incident to a specified site. -/
def incidence (sites : τ → Finset (Fin N)) (j : Fin N) : List τ → ℕ
  | [] => 0
  | b::us => (if j ∈ sites b then 1 else 0) + incidence sites j us

/-- The overlap count is additive over order-preserving
concatenation. This identity applies to the flattening of layers. -/
theorem overlap_append (sites : τ → Finset (Fin N)) (a : τ) (us vs : List τ) :
    overlapCount sites a (us++vs) = overlapCount sites a us + overlapCount sites a vs := by
  induction us with
  | nil => simp [overlapCount]
  | cons b us ih => rw [List.cons_append,overlapCount,overlapCount,ih,add_assoc]

/-- A zero overlap count is exactly the absence of support intersections. -/
theorem overlap_zero :
    overlapCount sites a₀ us = 0 ↔ ∀ b ∈ us, Disjoint (sites a₀) (sites b) := by
  induction us with
  | nil => simp [overlapCount]
  | cons b us ih =>
    by_cases h : Disjoint (sites a₀) (sites b) <;> simp [overlapCount,h,ih]

/-- A permutation of the terms leaves the overlap count unchanged. -/
theorem overlap_perm (sites : τ → Finset (Fin N)) (a : τ) (hp : us.Perm vs) :
    overlapCount sites a us = overlapCount sites a vs := by
  induction hp with
  | nil => rfl
  | cons b _ ih => rw [overlapCount,overlapCount,ih]
  | swap b c l => simp only [overlapCount];omega
  | trans _ _ ih ih' => exact ih.trans ih'

/-- The same permutation invariance for the weighted site strength. -/
theorem strength_perm (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (sites : τ → Finset (Fin N)) (j : Fin N) (hp : us.Perm vs) :
    strength op sites j us = strength op sites j vs := by
  induction hp with
  | nil => rfl
  | cons a _ ih => rw [strength,strength,ih]
  | swap a b l => simp only [strength];abel
  | trans _ _ ih ih' => exact ih.trans ih'

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
