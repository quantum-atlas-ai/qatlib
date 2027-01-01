/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ZeroFlow
public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.SideCost
public import Qatlib.Papers.LindbladSim16.MainResults.SparseData.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common family of public scales and unknown sparse inputs

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.SlotDevice (Input)
open Padding
variable {Ω I J : Type} {D n d m q l b a k h g : ℕ} {t ε S : ℝ}


namespace LocalSimulation

/-- One Hamiltonian followed by m jump operators in independently ordered slots. -/
abbrev Family (Ω : Type) (D m d : ℕ) := Ω → Option (Fin m) → Input D d

/-- Public scales guarantee the available value precision. They can be chosen from
a single bound for Equation (12), or supplied separately for the individual operators. -/
structure Bound (M : Option (Fin m) → ℝ) (T : Family Ω D m d) : Prop where
  /-- The Hamiltonian is self-adjoint for each instance. -/
  energy : ∀ ω, (T ω none).matrix.IsHermitian
  /-- All public row scales are positive, including for possibly zero rows. -/
  pos : ∀ i, 0 < M i
  /-- These scales are promised spectral norm bounds. -/
  bound : ∀ ω i, ‖(T ω i).matrix‖ ≤ M i

/-- Total public scale in the form of Equation (12). -/
def budget (M : Option (Fin m) → ℝ) := M none + ∑ j : Fin m, M (some j)^2

variable {M : Option (Fin m) → ℝ} {T : Family Ω D m d}

/-- The original data, without the extra bit. -/
def target (P : Bound M T) (ω : Ω) : Spec D m :=
  ⟨(T ω none).matrix,P.energy ω,fun i => (T ω (some i)).matrix⟩

theorem positive (P : Bound M T) : 0 < budget M :=
  add_pos_of_pos_of_nonneg (P.pos none) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The public row bound also covers each entry, including in nonnormal jumps. -/
theorem covers (P : Bound M T) (ω : Ω) (i : Option (Fin m)) (r c : Fin D) :
    ‖(T ω i).matrix r c‖ ≤ M i :=
  (SparseLists.entry _ r c).trans (P.bound ω i)

/-- No hidden table of operator bounds is required when using the single-budget choice. -/
theorem single (D m d : ℕ) (hS : 0 < S) :
    Bound (SparseData.scale (m:=m) S) (SparseData.input (D:=D) (d:=d) (S:=S)) :=
  ⟨fun ω => ω.spec.hermitian,SparseData.scale_pos hS,SparseData.bound⟩

/-- The single-budget choice displays its m dependence explicitly. -/
theorem single_scale (m : ℕ) (hS : 0 < S) :
    budget (SparseData.scale (m:=m) S) = ((m:ℝ)+1)*S := by
  simp only [budget,SparseData.scale,Real.sq_sqrt hS.le,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
