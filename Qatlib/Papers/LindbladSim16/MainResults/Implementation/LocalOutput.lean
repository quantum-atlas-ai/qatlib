/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.LocalRegroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All ancilla outcomes and the physical data channel on the original register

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
open Qatlib.Papers.LindbladSim16.MainResults.Circuit (slice)
open Qatlib.Papers.LindbladSim16.MainResults.Implementation.TwoSides (wires)
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Plan Legal run place output Realized)
open Qatlib.Papers.LindbladSim16.MainResults.Native (layout pack prefix_read suffix_read)
open Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation (shift shift_place)
variable {w : ℕ} {Q : Relative.Device Ω}


namespace LocalSimulation

/-- Kraus expansion of the unconditional data output. -/
theorem discard_sum {A : Type} [Fintype A]
    (V : Matrix (A × Fin D) (Fin D) ℂ) (X : Operator D) :
    Circuit.discard V X = ∑ u, slice V u * X * (slice V u)ᴴ := by
  simp only [Circuit.discard,MatrixMap.of_kraus,LinearMap.sum_apply,
    LinearMap.coe_mk,AddHom.coe_mk]

/-- Splitting the final register into a work value and flag gives precisely the
two diagonal contributions. Both outcomes are counted. -/
theorem physical (v : Fin D ≃ Reg n) {gs : Plan Q (w+(n+1))}
    (hl : Legal gs) (ω : Ω) (X : Operator D) :
    Circuit.discard (output v (w+1) (regroup gs) ω) X =
      (leave D).map (Circuit.discard (output (wires v) w gs ω) ((enter D).map X)) := by
  rw [discard_sum,enter_apply,discard_sum,leave_apply,←Equiv.sum_comp (frame w),
    Fintype.sum_prod_type]
  simp only [Matrix.mul_sum,Matrix.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fin.sum_univ_two]
  simp only [slice_eq v hl ω,conjTranspose_mul,conjTranspose_conjTranspose,
    sector,Matrix.mul_assoc]

/-- No additional call, gate, or wire beyond the already counted leading flag. -/
theorem realize (v : Fin D ≃ Reg n) (N : Ω → QuantumChannel (2*D) (2*D))
    (hr : Realized Q (wires v) w (fun ω => (N ω).map) g) :
    Realized Q v (w+1) (fun ω => (decode (N ω)).map) g := by
  obtain ⟨gs,hl,hg,he⟩ := hr
  refine ⟨regroup gs,regroup_legal hl,?_,?_⟩
  · rw [(prices gs).1,(prices gs).2]
    exact hg
  · intro ω
    apply LinearMap.ext
    intro X
    rw [physical v hl,he]
    rfl

end LocalSimulation

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
