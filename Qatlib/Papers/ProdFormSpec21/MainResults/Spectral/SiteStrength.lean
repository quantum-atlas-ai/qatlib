/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LocalScale
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ProjectionSecond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interaction strengths for arbitrary labelled local Hamiltonian terms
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


/-- One contribution to the interaction strength at site j.
Labels need not be distinct, and each occurrence is charged. -/
def contribution (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (sites : τ → Finset (Fin N)) (a : τ) (j : Fin N) :=
  if j ∈ sites a then ‖op a‖ else 0

/-- Sum of the norms of the operators incident to the specified site. -/
def strength (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (sites : τ → Finset (Fin N)) (j : Fin N) : List τ → ℝ
  | [] => 0
  | a::us => contribution op sites a j + strength op sites j us

/-- The physical locality assumption. Every nonzero term has
support, and terms on disjoint supports commute. -/
def Supported (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (sites : τ → Finset (Fin N)) (us : List τ) :=
  (∀ a ∈ us, op a ≠ 0 → (sites a).Nonempty) ∧
  ∀ a ∈ us, ∀ b ∈ us, Disjoint (sites a) (sites b) → Commute (op a) (op b)

/-- Each site's contribution is a nonnegative real weight. -/
theorem contribution_nonneg (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (sites : τ → Finset (Fin N)) (a : τ) (j : Fin N) :
    0 ≤ contribution op sites a j := by
  unfold contribution
  split
  · exact norm_nonneg _
  exact le_rfl

/-- The interaction strength includes only nonnegative contributions. -/
theorem strength_nonneg (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (sites : τ → Finset (Fin N)) (j : Fin N) (us : List τ) :
    0 ≤ strength op sites j us := by
  induction us with
  | nil => exact le_rfl
  | cons a us ih => exact add_nonneg (contribution_nonneg _ _ _ _) ih

/-- A site's total weight is additive across layers. -/
theorem strength_append (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (sites : τ → Finset (Fin N)) (j : Fin N) (us vs : List τ) :
    strength op sites j (us++vs) = strength op sites j us + strength op sites j vs := by
  induction us with
  | nil => simp [strength]
  | cons a us ih => rw [List.cons_append,strength,strength,ih,add_assoc]

/-- Restricting to any subcollection of the original labels
preserves the support and disjointness properties. -/
theorem Supported.restrict (h : Supported op sites us) (hs : ∀ a ∈ vs, a ∈ us) :
    Supported op sites vs :=
  ⟨fun a ha => h.1 a (hs a ha),fun a ha b hb => h.2 a (hs a ha) b (hs b hb)⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
