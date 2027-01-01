/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LastGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quadratic one-cell error for the continuous comparison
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
variable {i j : Fin D} {J : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set Filter
open scoped Topology
variable {K K₁ K₂ P₁ R₁ A₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {η : ℝ → ℝ}


/-- Freezing the generator at the right endpoint of a cell incurs a
quadratic error in the nondimensional cell length. -/
theorem continuous_cell (h : ControlledPath K) (hu : Propagates K U₁ t)
    (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    ‖U₁ y-HamiltonianEvolution (K y) (t*(y-x))*U₁ x‖ ≤ 12*t*(y-x)^2 := by
  have hi (s : ℝ) (hs : s ∈ Icc x y) : s ∈ Icc (0:ℝ) 1 :=
    ⟨hx.1.trans hs.1,hs.2.trans hy.2⟩
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (finish_derivative hu (hi s hs) (K y) y).hasDerivWithinAt)
    (C := 12*t*(y-x))
    (fun s (hs : s ∈ Ico x y) => finish_rate h hu ht (hi s ⟨hs.1,hs.2.le⟩) hy
      hs.1 hs.2.le) y ⟨hxy,le_rfl⟩
  simp only [finishCell,sub_self,mul_zero,hamiltonianEvolution_zero,one_mul] at hh
  exact hh.trans_eq (by ring)

/-- Transfer to the actual grid parameters of (24), with the
integer sample count kept independent of the path. -/
theorem grid_cell (h : ControlledPath K) (hu : Propagates K U₁ t)
    (ht : 0 ≤ t) (hm : 0 < M) (hn : n+1 ≤ M) :
    ‖U₁ (sampleAt M (n+1)) -
      HamiltonianEvolution (K (sampleAt M (n+1))) (t/M) * U₁ (sampleAt M n)‖ ≤
      12*t*(1/(M:ℝ))^2 := by
  have hs : sampleAt M (n+1)-sampleAt M n = 1/(M:ℝ) := by
    rw [sample_next,add_sub_cancel_left]
  have hxy : sampleAt M n ≤ sampleAt M (n+1) := by
    rw [← sub_nonneg,hs]
    positivity
  have hh := continuous_cell h hu ht (sample_interval hm (by omega)) (sample_interval hm hn) hxy
  rwa [hs,mul_one_div] at hh

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
