/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Words

@[expose] public section

/-!
# Truncating before the amplification step

The compressed rows carry only the low-weight purifier addresses and
joint labels. A padded view allows comparison to the original words in
the same output space.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Truncation

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {n h : ℕ}

variable [DecidableEq J] (R : Rows D J A)

/-- Coefficient of a joint word on one particular purifier row. -/
def component (j : Fin n → J) (a : Fin n → J × A) :=
  if labels a = j then scalar R a else 0

variable [Fintype A]

theorem component_op [Fintype J] (j : Fin n → J) :
    ∑ a, component R j a • action R a = word R.op j := by
  simp only [component,ite_smul,zero_smul]
  rw [sum_address (fun a => scalar R a • action R a) j,product_op]

theorem component_mass [Fintype J] (j : Fin n → J) :
    ∑ a, ‖component R j a‖ = ∏ i, R.mass (j i) := by
  simp only [component,apply_ite norm,norm_zero]
  rw [sum_address (fun a => ‖scalar R a‖) j,product_mass]

variable [Fintype J] [DecidableEq A] (z : J × A)

/-- Rows on the two compressed label spaces. Each selected gate needs
only the occupied positions of a single joint word. -/
def compressed (n h : ℕ) : Rows D (Small z.1 n h) (Small z n h) where
  coeff j a := component R j.val a.val
  gate _ a := action R a.val
  unitary _ a := action_unitary R a.val

/-- The same retained row sum, padded to the uncompressed purifier space. -/
def retained (h : ℕ) (j : Fin n → J) :=
  ∑ a : Small z n h, component R j a.val • action R a.val

theorem retained_op (j : Small z.1 n h) :
    retained R z h j.val = (compressed R z n h).op j := rfl

theorem absent {j : Fin n → J} (hj : ¬ count z.1 j ≤ h) :
    retained R z h j = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  have he : labels a.val ≠ j := by
    rintro rfl
    exact hj ((fst_count _ _).trans a.property)
  simp [component,he]

/-- Restoring the zero purifier rows does not change the compiled map. -/
theorem retained_map (n h : ℕ) :
    MatrixMap.of_kraus (retained R z h (n := n)) (retained R z h) =
      MatrixMap.of_kraus (compressed R z n h).op (compressed R z n h).op := by
  apply LinearMap.ext
  intro X
  simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin n → J => count z.1 j ≤ h)]
  have he : (∑ j : {j : Fin n → J // ¬ count z.1 j ≤ h},
      retained R z h j.val * X * (retained R z h j.val)ᴴ) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [absent R z j.property,Matrix.zero_mul,Matrix.zero_mul]
  rw [he,add_zero]
  rfl

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
