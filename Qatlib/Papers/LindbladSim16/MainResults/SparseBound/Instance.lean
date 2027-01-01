/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Corrections.Drift
public import Qatlib.Papers.LindbladSim16.MainResults.Reset.Damping

@[expose] public section

/-!
# A one-sparse family with a hidden large jump

All operators are diagonal. The large jump is either √m I or √m Z,
with all other jumps equal to the identity. The total input size and
every global norm bound are independent of the location and the bit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {m q : ℕ}

/-- The Hamiltonian is I. The hidden row carries the only possible
nontrivial jump. -/
def model (j : Fin m) (b : Bool) : Spec 2 m where
  ham := 1
  hermitian := Matrix.isHermitian_one
  jump i := if i = j then (Real.sqrt m : ℂ) • (if b then pauliZ else 1) else 1

/-- Use label none for the Hamiltonian and some i for jump i. -/
def operator (j : Fin m) (b : Bool) : Option (Fin m) → Operator 2
  | none => 1
  | some i => (model j b).jump i

/-- The sole entry of row or column x is at position x. Its value
depends only on the queried label and whether it is marked. -/
def value (j : Fin m) (b : Bool) (i : Option (Fin m)) (x : Fin 2) : ℝ :=
  if i = some j then (if b = true ∧ x = 1 then -Real.sqrt m else Real.sqrt m) else 1

theorem value_ne (j : Fin m) (b : Bool) (i : Option (Fin m)) (x : Fin 2) :
    value j b i x ≠ 0 := by
  have hm := j.pos
  unfold value
  split
  · have hs : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    split
    · exact neg_ne_zero.mpr hs
    · exact hs
  · exact one_ne_zero

theorem sparse_entry (j : Fin m) (b : Bool) (i : Option (Fin m)) (x y : Fin 2) :
    operator j b i x y = if x = y then (value j b i x : ℂ) else 0 := by
  cases i with
  | none => simp [operator,value,Matrix.one_apply]
  | some a =>
    by_cases ha : a = j
    · subst a
      cases b <;> fin_cases x <;> fin_cases y <;>
        simp [operator,value,model,pauliZ]
    · simp [operator,value,model,ha,Matrix.one_apply]

theorem one_sparse (j : Fin m) (b : Bool) (i : Option (Fin m)) (x y : Fin 2) :
    operator j b i x y ≠ 0 ↔ x = y := by
  rw [sparse_entry]
  by_cases h : x = y <;> simp [h,value_ne]

theorem jump_norm (j : Fin m) (b : Bool) (i : Fin m) :
    ‖(model j b).jump i‖ = if i = j then Real.sqrt m else 1 := by
  by_cases h : i = j
  · have he : ‖(if b then pauliZ else (1 : Operator 2))‖ = 1 := by
      cases b
      · exact l2_norm_one_eq
      · exact l2_norm_unitary_eq_one QubitPauli.pauliZ_unitary
    simp only [model,ite_eq_left h,norm_smul,Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      he,mul_one]
  · simp [model,h]

theorem norm_floor (j : Fin m) (b : Bool) (i : Option (Fin m)) :
    1 ≤ ‖operator j b i‖ := by
  cases i with
  | none => exact l2_norm_one_eq.ge
  | some i =>
    rw [operator,jump_norm]
    split
    · exact Real.one_le_sqrt.mpr (by exact_mod_cast j.pos)
    · exact le_rfl

/-- Every nonzero entry attains the operator norm of its matrix. -/
theorem value_norm (j : Fin m) (b : Bool) (i : Option (Fin m)) (x : Fin 2) :
    |value j b i x| = ‖operator j b i‖ := by
  cases i with
  | none => simp [value,operator]
  | some i =>
    rw [operator,jump_norm]
    by_cases h : i = j
    · simp only [value,Option.some.injEq,ite_eq_left h]
      split <;> simp [Real.sqrt_nonneg]
    · simp [value,h]

/-- Both the Eq. (12) size and the sum of the corresponding entrywise
maxima have the same value in this family. -/
theorem size (j : Fin m) (b : Bool) : (model j b).size = 2*m := by
  have he (i : Fin m) :
      ‖(model j b).jump i‖^2 = 1 + (if i = j then (m:ℝ)-1 else 0) := by
    rw [jump_norm]
    by_cases h : i = j <;> simp [h,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hh : ‖(model j b).ham‖ = 1 := l2_norm_one_eq
  rw [Spec.size,hh,Finset.sum_congr rfl (fun i _ => he i),Finset.sum_add_distrib,
    Fintype.sum_ite_eq',Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Qatlib.Papers.LindbladSim16.MainResults.SparseBound
