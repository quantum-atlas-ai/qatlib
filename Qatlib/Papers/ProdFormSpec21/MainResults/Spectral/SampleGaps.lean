/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SampleGenerators
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PhysicalVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two actual DAS products and their ordered spectral assumptions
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


/-- Energy separation at a fixed ordered label of the
actual ideal Hamiltonian samples. A gap along the whole
interpolation in particular supplies this hypothesis. -/
def DriveGap (hf : F.IsHermitian) (hg : G.IsHermitian) (M : ℕ) (i : Fin D) (gap : ℝ) :=
  ∀ n ≤ M, EnergyGap (drive_hermitian hf hg (sampleAt M n)).eigenvalues {i} gap

/-- The corresponding gap of the generated principal
Hamiltonian at the same rank and all sampling points. -/
def SplitGap (hf : F.IsHermitian) (hg : G.IsHermitian) (hδ : 0 < δ)
    (M : ℕ) (i : Fin D) (gap : ℝ) :=
  ∀ n ≤ M, EnergyGap (sample_hermitian hf hg hδ M n).eigenvalues {i} gap

/-- The unsplit discretization in (23), using the original
total time t and integer number M of samples. -/
def idealSweep (F G : Matrix (Fin D) (Fin D) ℂ) (t : ℝ) (M : ℕ) :=
  sweep (exactStep F G (t/M) M) M

/-- The physical product of two-pulse cells in (25)–(26). -/
def splitSweep (F G : Matrix (Fin D) (Fin D) ℂ) (t : ℝ) (M : ℕ) :=
  sweep (splitStep F G (t/M) M) M

/-- At the two endpoints the affine path gives precisely
the original Hamiltonians. -/
theorem drive_endpoints (F G : Matrix (Fin D) (Fin D) ℂ) (hm : 0 < M) :
    drive F G (sampleAt M 0) = F ∧ drive F G (sampleAt M M) = G := by
  simp [sampleAt,drive,hm.ne']

/-- The initial and target spectral lines of the ideal
discretization are the endpoint spectral lines. -/
theorem drive_levels (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hm : 0 < M) (i : Fin D) :
    level (drive_hermitian hf hg (sampleAt M 0)) i = level hf i ∧
    level (drive_hermitian hf hg (sampleAt M M)) i = level hg i :=
  ⟨level_agrees _ _ (drive_endpoints _ _ hm).1 i,level_agrees _ _ (drive_endpoints _ _ hm).2 i⟩

/-- The split evolution begins and ends with the very same
spectral lines as the unsplit evolution. -/
theorem split_levels (hf : F.IsHermitian) (hg : G.IsHermitian) (hδ : 0 < δ)
    (hs : ShortPulse F G δ) (hm : 0 < M) (i : Fin D) :
    level (sample_hermitian hf hg hδ M 0) i = level hf i ∧
    level (sample_hermitian hf hg hδ M M) i = level hg i := by
  obtain ⟨ha,hb⟩ := drive_levels hf hg hm i
  have h₁ := generator_agreement hf hg hδ hs hm (n := 0) (Or.inl rfl)
  have h₂ := generator_agreement hf hg hδ hs hm (n := M) (Or.inr rfl)
  exact ⟨(level_agrees _ _ h₁ i).trans ha,(level_agrees _ _ h₂ i).trans hb⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
