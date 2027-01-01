/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LocalTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical mesh data and the variation of the local correction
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
variable {Y₀ P₁ R₁ : ℕ → Matrix (Fin D) (Fin D) ℂ} {b₀ : ℕ → ℂ}


/-- The right endpoint of cell n is sample n+1.
The quantitative data involve only the unitaries and
their phase labels. Projection and resolvent variations
will be derived. -/
def MeshData (Y P R : ℕ → Matrix (Fin D) (Fin D) ℂ) (b : ℕ → ℂ)
    (M : ℕ) (g α : ℝ) :=
  (∀ n ≤ M, Sample (Y n) (P n) (R n) (b n) g) ∧
  (∀ n, n+1 ≤ M → ‖Y (n+1)-Y n‖ ≤ g*α ∧ ‖b (n+1)-b n‖ ≤ g*α) ∧
  (∀ n, n+2 ≤ M → ‖(Y (n+2)-Y (n+1))-(Y (n+1)-Y n)‖ ≤ g*α^2)

/-- Projection and resolvent variations on each edge
are consequences of the physical input mesh. -/
theorem MeshData.edge (h : MeshData Y₀ P₁ R₁ b₀ M g α) (hg : 0 < g)
    (hn : n+1 ≤ M) :
    ‖P₁ (n+1)-P₁ n‖ ≤ 4*α ∧ ‖R₁ (n+1)-R₁ n‖ ≤ 10*α/g := by
  have h₁ := (h.1 _ hn).2
  have h₂ := (h.1 n (by omega)).2
  have he := centered_step (h.2.1 _ hn).1 (h.2.1 _ hn).2
  exact ⟨projection_step h₁ h₂ hg he,resolvent_step h₁ h₂ hg he⟩

/-- The correction associated to edge n is evaluated at
its right endpoint. -/
def edgeCorrection (Y P R : ℕ → Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :=
  corrector (Y (n+1)) (P (n+1)) (R (n+1)) (P (n+1)-P n)

/-- A uniform norm bound for every edge correction. -/
theorem MeshData.correction (h : MeshData Y₀ P₁ R₁ b₀ M g α) (hg : 0 < g)
    (hn : n+1 ≤ M) : ‖edgeCorrection Y₀ P₁ R₁ n‖ ≤ 8*α/g :=
  (h.1 _ hn).correction_bound (h.edge hg hn).1

/-- The variation of the correction over two consecutive
edges is controlled by the same sample data. -/
theorem MeshData.variation (h : MeshData Y₀ P₁ R₁ b₀ M g α)
    (hg : 0 < g) (hg' : g ≤ 1) (hn : n+2 ≤ M) :
    ‖edgeCorrection Y₀ P₁ R₁ (n+1) - edgeCorrection Y₀ P₁ R₁ n‖ ≤ 384*α^2/g := by
  have hi : n+1 ≤ M := by omega
  have hu := h.1 _ hi
  have hv := h.1 n (by omega)
  have hw := h.1 _ hn
  obtain ⟨hp,hr⟩ := h.edge hg hn
  have hd := (h.edge hg hi).1
  have he := (h.2.1 _ hn).1
  have hs := projection_second hu hv hw hg he (h.2.1 _ hi).1 (h.2.2 _ hn) hd hp
  exact correction_change hw hu hg hg' he hp hr hp hd hs

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
