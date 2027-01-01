/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SiteStrength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual grouped layers from labelled terms with arbitrary support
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


/-- The physical matrix list obtained by summing each group
of labels in the written product order. -/
def labelledLayers (op : τ → Matrix (Fin D) (Fin D) ℂ) (gs : List (List τ)) :=
  grouped (gs.map (List.map op))

/-- Taking the first layer out of the labelled list preserves
the specified formula order and all later terms. -/
theorem labelled_cons (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (us : List τ) (gs : List (List τ)) :
    labelledLayers op (us::gs) = (us.map op).sum :: labelledLayers op gs := rfl

/-- The total generator is the sum of the actual terms with
their multiplicities, independently of the chosen grouping. -/
theorem labelled_sum (op : τ → Matrix (Fin D) (Fin D) ℂ) (gs : List (List τ)) :
    (labelledLayers op gs).sum = (gs.flatten.map op).sum := by
  induction gs with
  | nil => rfl
  | cons us gs ih =>
    rw [labelled_cons,List.sum_cons,ih,List.flatten_cons,List.map_append,List.sum_append]

/-- Hermitian local terms yield Hermitian grouped layers. -/
theorem labelled_hermitian (h : ∀ a ∈ gs.flatten, (op a).IsHermitian) :
    HermitianLayers (labelledLayers op gs) := by
  apply grouped_hermitian
  intro F hf
  obtain ⟨xs,hxs,hf⟩ := List.mem_flatten.mp hf
  obtain ⟨us,hu,rfl⟩ := List.mem_map.mp hxs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  exact h a (List.mem_flatten.mpr ⟨us,hu,ha⟩)

/-- The square of a sum of site strengths covers both the
crossing estimate and the squared strength of the suffix. -/
theorem strength_square (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (sites : τ → Finset (Fin N)) (us vs : List τ) :
    2*(∑ j, strength op sites j us * strength op sites j vs) +
      (∑ j, (strength op sites j vs)^2) ≤ ∑ j, (strength op sites j (us++vs))^2 := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [strength_append]
  linarith only [sq_nonneg (strength op sites j us)]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
