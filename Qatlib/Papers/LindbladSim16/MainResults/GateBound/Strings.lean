/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Lists
public import Qatlib.Papers.LindbladSim16.MainResults.Reset.Damping
public import Qatlib.Foundations.Math.Boolean.BooleanFourier.CubeExpansion.WalshExpansion

@[expose] public section

/-!
# Products of single-qubit I and Z gates

The computational basis is indexed by subsets of occupied wires. The
numbering of basis states is fixed across all Pauli strings and input
tables.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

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

/-- System dimension, with basis states indexed by their occupied wires. -/
abbrev dim (W : Type) [Fintype W] := Fintype.card (Finset W)

theorem dimension (W : Type) [Fintype W] : dim W = 2^Fintype.card W :=
  Fintype.card_finset

/-- Fixed basis numbering of the qubits. -/
def basis (W : Type) [Fintype W] : Finset W ≃ Fin (dim W) :=
  Fintype.equivFin _

/-- A Boolean sign says whether the corresponding local factor is I
(true) or Z (false). -/
def string (s : SignCube W) : Operator (dim W) :=
  Matrix.diagonal fun i => (character ((basis W).symm i) s : ℂ)

omit [DecidableEq W] [Fintype W] in
theorem character_abs (x : Finset W) (s : SignCube W) : |character x s| = 1 := by
  rw [character,Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => by cases h : s i <;> norm_num [boolSign]

omit [DecidableEq W] in
theorem string_hermitian (s : SignCube W) : (string s)ᴴ = string s := by
  ext i j
  by_cases h : i = j
  · subst j; simp [string]
  · simp [string,h,Ne.symm h]

omit [DecidableEq W] in
theorem string_unitary (s : SignCube W) : string s ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,string_hermitian,
    string,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    have hs : character ((basis W).symm i) s ^ 2 = 1 := by
      rw [← sq_abs,character_abs,one_pow]
    simp [← sq,← Complex.ofReal_pow,hs]
  · simp [h]

/-- The matrix is exactly an n-fold product of the named single-qubit
Paulis, entry by entry. -/
theorem string_entries (s : SignCube W) (x y : Finset W) :
    string s (basis W x) (basis W y) =
      ∏ i, (if s i then (1 : Matrix Bool Bool ℂ) else PauliZ)
        (decide (i ∈ x)) (decide (i ∈ y)) := by
  by_cases h : x = y
  · subst y
    rw [string,Matrix.diagonal_apply_eq,(basis W).symm_apply_apply,character,
      ← Fintype.prod_extend_by_one x (fun i => boolSign (s i)),Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ x <;> cases hs : s i <;>
      simp [hi,boolSign,PauliZ]
  · have he : ∃ i, ¬(i ∈ x ↔ i ∈ y) := by
      by_contra! hn
      exact h (Finset.ext hn)
    obtain ⟨i,hi⟩ := he
    rw [string,Matrix.diagonal_apply_ne _ ((basis W).injective.ne h)]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> cases hs : s i <;>
      simp_all [PauliZ]

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
