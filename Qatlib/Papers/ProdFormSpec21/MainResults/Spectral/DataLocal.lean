/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SharedFlag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Data-wire support for each local controlled exponential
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
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU


/-- Embed an arbitrary single-qubit matrix on site j of an
N-qubit data register with the specified basis labelling. -/
def siteMatrix (σ : Fin D ≃ (Fin N → Bool)) (j : Fin N)
    (B : Matrix Bool Bool ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun x y =>
    if ∀ k : Fin N, k ≠ j → σ x k = σ y k then B (σ x j) (σ y j) else 0

/-- Operator-algebraic support on a specified set of data sites.
The operator commutes with every one-site observable outside
that set, in the given tensor-product basis. -/
def LocalOn (σ : Fin D ≃ (Fin N → Bool)) (S : Finset (Fin N))
    (F : Matrix (Fin D) (Fin D) ℂ) :=
  ∀ j ∉ S, ∀ B, Commute F (siteMatrix σ j B)

/-- The identity has empty support and may be assigned to any set. -/
theorem local_identity (σ : Fin D ≃ (Fin N → Bool)) (S : Finset (Fin N)) :
    LocalOn σ S 1 := fun _ _ _ => Commute.one_left _

/-- The exponential of a supported local generator acts on the
same data sites. This applies to every actual pulse duration. -/
theorem LocalOn.evolution {σ : Fin D ≃ (Fin N → Bool)} {S : Finset (Fin N)}
    (h : LocalOn σ S F) (δ : ℝ) : LocalOn σ S (HamiltonianEvolution F δ) :=
  fun j hj B => ((h j hj B).smul_left _).exp_left

/-- Each computational branch of a work-bit controlled
exponential acts locally on the advertised data set. -/
theorem LocalOn.controlled {σ : Fin D ≃ (Fin N → Bool)} {S : Finset (Fin N)}
    (h : LocalOn σ S F) (δ : ℝ) (b : Bool) :
    LocalOn σ S (if b then HamiltonianEvolution F δ else 1) := by
  cases b
  · exact local_identity _ _
  exact h.evolution δ

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
