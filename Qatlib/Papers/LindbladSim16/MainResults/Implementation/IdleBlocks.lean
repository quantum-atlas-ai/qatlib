/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.TunedFailure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A gate algebra for control-only circuits and harmless rotations of the environment

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Corrections
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
variable {U P : Matrix H H ℂ} {V Y Z : Matrix H I ℂ} {c : ℝ} {n : ℕ}
variable {D : ℕ} {A B : Type} {F G : Gate A D}


namespace Indication

/-- Every ancillary block is scalar on the data, also on the rejecting branches. -/
def Idle (U : Gate A D) : Prop := ∀ a b, ∃ z : ℂ, entry U a b = z • (1 : Operator D)

/-- Any ancillary matrix tensored with the identity is idle. -/
theorem idle_tensor (D : ℕ) (Q : Matrix A A ℂ) : Idle (Q ⊗ₖ (1 : Operator D)) := by
  intro a b
  exact ⟨Q a b,rfl⟩

/-- The two-block product rule sums over all intermediate controls. -/
theorem block_product [Fintype A] (F G : Gate A D) (a b : A) :
    entry (F*G) a b = ∑ j, entry F a j * entry G j b := by
  ext i k
  simp only [entry,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]

/-- Multiplying two gates of this form cannot couple the system. -/
theorem Idle.mul [Fintype A] (hf : Idle F) (hg : Idle G) : Idle (F*G) := by
  intro a b
  choose u hu using fun i => hf a i
  choose v hv using fun i => hg i b
  refine ⟨∑ i, u i*v i,?_⟩
  rw [block_product,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu,hv,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]

/-- Uncomputation of an idle gate. -/
theorem Idle.adjoint (hf : Idle F) : Idle Fᴴ := by
  intro a b
  obtain ⟨z,h⟩ := hf b a
  refine ⟨star z,?_⟩
  change (entry F b a)ᴴ = _
  rw [h,conjTranspose_smul,conjTranspose_one]

/-- The identity has no nontrivial control blocks. -/
theorem idle_one (A : Type) [DecidableEq A] (D : ℕ) :
    Idle (1 : Gate A D) := by
  intro a b
  refine ⟨if a = b then 1 else 0,?_⟩
  ext i j
  by_cases h : a = b <;> simp [entry,Matrix.one_apply,h]

/-- Negating the circuit as in Equation (84) only changes the ancillary factor. -/
theorem Idle.neg (hf : Idle F) : Idle (-F) := by
  intro a b
  obtain ⟨z,h⟩ := hf a b
  refine ⟨-z,?_⟩
  change -entry F a b = _
  rw [h,neg_smul]

end Indication

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
