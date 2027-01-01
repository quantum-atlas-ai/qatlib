/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Obstruction

@[expose] public section

/-!
# Polynomially many rows relative to the padded system width

Use the same table on 2k+1 active wires and add 2ᵏ idle data wires.
Each jump remains a single tensor product of Pauli matrices. The row
count is at most the square of the new system width.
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

variable {n m g : ℕ} {W : Type} [Fintype W]

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

/-- The padded family has this many data qubits. -/
def width (k : ℕ) := 2*k+1+2^k

abbrev Padded (k : ℕ) := Sites (2*k) ⊕ Fin (2^k)

theorem padded_width (k : ℕ) : Fintype.card (Padded k) = width k := by
  simp [Padded,Sites,width]

theorem polynomial_rows (k : ℕ) : 2^(2*k) ≤ width k ^ 2 := by
  rw [mul_comm 2 k,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_add_left _ _) _

/-- Extend every Pauli by identities on the idle wires. -/
def paddedFamily {k : ℕ} (f : Table (2*k)) (j : Fin (2^(2*k))) : SignCube (Padded k) :=
  Sum.elim (family f j) (fun _ => true)

theorem padded_scale {k : ℕ} (f : Table (2*k)) :
    (input (paddedFamily f)).scale = 1 :=
  input_scale _ (by positivity)

/-- Time-one evolution of a padded input. -/
def paddedTarget {k : ℕ} (f : Table (2*k)) :=
  (input (paddedFamily f)).spec.flow 1 zero_le_one

def paddedQuery {k : ℕ} (x : Finset (Fin (2*k))) : Finset (Padded k) :=
  (query x).map (⟨Sum.inl,Sum.inl_injective⟩ : Sites (2*k) ↪ Padded k)

theorem padded_bias {k : ℕ} (f : Table (2*k)) (x : Finset (Fin (2*k))) :
    bias (paddedFamily f) (paddedQuery x) = walsh f x := by
  rw [← family_bias]
  simp only [bias,paddedQuery,character,Finset.prod_map]
  rfl

theorem padded_separation {k : ℕ} {f f' : Table (2*k)}
    (h : finiteDiamondNorm (paddedTarget f - paddedTarget f') ≤
      ENNReal.ofReal (4*accuracy (2*k))) : f = f' := by
  by_contra hn
  obtain ⟨x,hx⟩ := walsh_gap hn
  have hh := test_bias (s := paddedFamily f) (u := paddedFamily f')
    (by positivity) (paddedQuery x) (mul_nonneg (by norm_num) (accuracy_pos _).le) h
  rw [padded_bias,padded_bias,accuracy] at hh
  have he : 16*(4*(1/(128*2^(2*k):ℝ))) < 2/2^(2*k) := by field_simp; norm_num
  exact (not_lt_of_ge hx) (hh.trans_lt he)

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
