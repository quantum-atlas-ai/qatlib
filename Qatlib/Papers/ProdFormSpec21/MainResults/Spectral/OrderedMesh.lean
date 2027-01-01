/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Discrete
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LocalInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Conversion from the sampled Hamiltonian gap to discrete mesh data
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


/-- The inverse associated with a selected eigenstate
in the step spectrum at duration δ. -/
def levelInverse (hf : F.IsHermitian) (i : Fin D) (δ : ℝ) :=
  reduced hf.eigenvectorBasis (phases hf.eigenvalues δ) i

/-- A real energy gap supplies an isolated phase sample
at the selected index throughout the short-step regime. -/
theorem ordered_sample (hf : F.IsHermitian) (hδ : 0 < δ)
    (ha : δ*‖F‖ ≤ 5/12) (hg : 0 < gap) (hs : EnergyGap hf.eigenvalues {i} gap) :
    Sample (HamiltonianEvolution F δ) (level hf i) (levelInverse hf i δ)
      (phases hf.eigenvalues δ i) (δ*gap/2) := by
  have h := hermitian_basis hf
  exact ⟨hamiltonianEvolution_unitary hf δ,complement_data (h.evolution δ)
    (by positivity) (h.phase_separated hδ (ha.trans (by norm_num)) hs)⟩

/-- Ordered labels at all samples have the required
phase regularity as a consequence of step variations.
No gauge or smooth eigenbasis is assumed. -/
theorem ordered_mesh {F : ℕ → Matrix (Fin D) (Fin D) ℂ}
    (hf : ∀ n, (F n).IsHermitian) (hδ : 0 < δ)
    (ha : ∀ n ≤ M, δ*‖F n‖ ≤ 5/12)
    (hg : 0 < gap) (hs : ∀ n ≤ M, EnergyGap (hf n).eigenvalues {i} gap)
    (he : ∀ n ≤ M, HamiltonianEvolution (F n) δ = Y₀ n)
    (h₁ : ∀ n, n+1 ≤ M → 6*‖Y₀ (n+1)-Y₀ n‖ ≤ δ*gap/2*α)
    (h₂ : ∀ n, n+2 ≤ M →
      ‖(Y₀ (n+2)-Y₀ (n+1))-(Y₀ (n+1)-Y₀ n)‖ ≤ δ*gap/2*α^2) :
    MeshData Y₀ (fun n => level (hf n) i) (fun n => levelInverse (hf n) i δ)
      (fun n => phases (hf n).eigenvalues δ i) M (δ*gap/2) α := by
  refine ⟨fun n hn => ?_,fun n hn => ?_,h₂⟩
  · rw [← he n hn]
    exact ordered_sample (hf n) hδ (ha n hn) hg (hs n hn)
  have hh := ordered_phase (hf (n+1)) (hf n) hδ (ha _ hn) (ha n (by omega)) i
  rw [he _ hn,he n (by omega)] at hh
  exact ⟨by linarith only [h₁ n hn,norm_nonneg (Y₀ (n+1)-Y₀ n)],hh.trans (h₁ n hn)⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
