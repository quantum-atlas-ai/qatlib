/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PulseCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Principal effective sample generators and shared endpoints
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


/-- The principal effective Hamiltonian of an actual
two-pulse sample. Every sample exists, including points
where the phases have multiplicity. -/
def sampleGenerator (hf : F.IsHermitian) (hg : G.IsHermitian) (hδ : 0 < δ)
    (M n : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Classical.choose (effective_exists (pulse_unitary hf hg δ (δ*sampleAt M n)) hδ)

/-- The chosen generator exactly produces the physical
sample and is on the principal phase branch. -/
theorem sample_effective (hf : F.IsHermitian) (hg : G.IsHermitian) (hδ : 0 < δ)
    (M n : ℕ) :
    Effective (splitStep F G δ M n) (sampleGenerator hf hg hδ M n) δ :=
  Classical.choose_spec (effective_exists (pulse_unitary hf hg δ (δ*sampleAt M n)) hδ)

/-- Hermiticity of the generated sample Hamiltonian. -/
theorem sample_hermitian (hf : F.IsHermitian) (hg : G.IsHermitian) (hδ : 0 < δ)
    (M n : ℕ) : (sampleGenerator hf hg hδ M n).IsHermitian :=
  (sample_effective hf hg hδ M n).1

/-- The small-step regime uniformly controls the principal
generator at every point, with no logarithm-series assumption. -/
theorem generator_sample_bound (hf : F.IsHermitian) (hg : G.IsHermitian) (hδ : 0 < δ)
    (hs : ShortPulse F G δ) (hm : 0 < M) (hn : n ≤ M) :
    δ*‖sampleGenerator hf hg hδ M n‖ ≤ 5/12 :=
  (sample_effective hf hg hδ M n).quarter hδ (hs.split hδ hf hg hm hn)

/-- The sampled ideal and split unitaries coincide exactly
at both endpoints. -/
theorem common_endpoints (F G : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) (hm : 0 < M) :
    exactStep F G δ M 0 = splitStep F G δ M 0 ∧
    exactStep F G δ M M = splitStep F G δ M M := by
  simp [exactStep,drive,sampleAt,splitStep,pulse,hm.ne']

/-- The two endpoint matrices match at the generator
level as well, ruling out a hidden mismatch of energy
order caused by phase wrapping. -/
theorem generator_agreement (hf : F.IsHermitian) (hg : G.IsHermitian) (hδ : 0 < δ)
    (hs : ShortPulse F G δ) (hm : 0 < M) (hn : n = 0 ∨ n = M) :
    sampleGenerator hf hg hδ M n = drive F G (sampleAt M n) := by
  have hnm : n ≤ M := by omega
  apply inverse_equal (sample_hermitian hf hg hδ _ _) (drive_hermitian hf hg _) hδ
    (generator_sample_bound hf hg hδ hs hm hnm)
    ((hs.drive hδ hm hnm).trans (by norm_num))
  rw [(sample_effective hf hg hδ _ _).2.1]
  rcases hn with rfl|rfl
  · exact (common_endpoints F G δ hm).1.symm
  exact (common_endpoints F G δ hm).2.symm

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
