/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Probe
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Independent local dephasing on every data bit

The Hamiltonian is zero and each of the n jump terms is a single Z,
normalized by 1/√n. Both the operator-list size and the local size are
one, regardless of the number of wires.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath.BornBridge

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound

/-- Local sign pattern, with a single Z at i. -/
def site (i : Fin n) : SignCube (Fin n) := fun j => decide (j ≠ i)

theorem site_local (i : Fin n) (j : Fin n) :
    (if site i j then (1 : Matrix Bool Bool ℂ) else PauliZ) =
      if j = i then PauliZ else 1 := by
  by_cases h : j = i <;> simp [site,h]

theorem site_norm (i : Fin n) :
    ‖(input site).spec.jump i‖ = factor n := by
  let : Nonempty (Fin (dim (Fin n))) := ⟨basis _ ∅⟩
  rw [input_jump,norm_smul,Complex.norm_of_nonneg (factor_nonneg _),
    l2_norm_unitary_eq_one (string_unitary _),mul_one]

/-- Eq. (10) using one zero Hamiltonian term and the n single-site jumps. -/
theorem local_size (hn : 0 < n) :
    (input (site (n := n))).spec.size = 1 := by
  rw [Spec.size,input_ham,norm_zero,zero_add]
  simp only [site_norm,factor_square,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ (show (n:ℝ) ≠ 0 by positivity)]

theorem local_bias (i : Fin n) : bias site {i} = 1-2/(n:ℝ) := by
  have hn : 0 < n := i.pos
  have he (j : Fin n) : character {i} (site j) =
      1 - (if i = j then 2 else 0) := by
    by_cases hi : i = j <;> norm_num [character,site,boolSign,hi]
    exact Ne.symm hi
  rw [bias,Finset.sum_congr rfl (fun j _ => he j),Finset.sum_sub_distrib,
    Fintype.sum_ite_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  field_simp

/-- The intended time-one channel for the local input. -/
def localTarget (n : ℕ) := (input (site (n := n))).spec.flow 1 zero_le_one

theorem local_response (i : Fin n) :
    localTarget n (probe {i}) = (Real.exp (-(2/(n:ℝ))) : ℂ) • probe {i} := by
  rw [localTarget,probe_flow _ i.pos,local_bias,show 1-2/(n:ℝ)-1 = -(2/(n:ℝ)) by ring]

end Qatlib.Papers.LindbladSim16.MainResults.LocalBound
