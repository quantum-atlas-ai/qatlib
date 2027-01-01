/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Strings
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Walsh separation of independent input tables

A different truth table changes at least one normalized Walsh coefficient
by 2/m, where m is the number of table entries.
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

/-- A truth table with exactly 2ⁿ entries. -/
abbrev Table (n : ℕ) := SignCube (Fin n) → Bool

theorem table_count (n : ℕ) : Fintype.card (Table n) = 2^(2^n) := by
  simp only [Table,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

def sign (f : Table n) (s : SignCube (Fin n)) := boolSign (f s)

/-- The normalized Walsh coefficient of a truth table in signs. -/
def walsh (f : Table n) := coefficient (sign f)

theorem difference_at {f g : Table n} (h : f ≠ g) :
    ∃ s, |sign f s - sign g s| = 2 := by
  obtain ⟨s,hs⟩ := Function.ne_iff.mp h
  refine ⟨s,?_⟩
  cases ha : f s <;> cases hb : g s <;> simp_all [sign,boolSign] <;> norm_num

theorem walsh_gap {f g : Table n} (h : f ≠ g) :
    ∃ x, 2/(2:ℝ)^n ≤ |walsh f x - walsh g x| := by
  obtain ⟨s,hs⟩ := difference_at h
  by_contra! he
  have hm (x : Finset (Fin n)) : |(walsh f x - walsh g x)*character x s| < 2/(2:ℝ)^n := by
    rw [abs_mul,character_abs,mul_one]
    exact he x
  have hu := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty)
    (fun x _ => hm x)
  have hb := (Finset.abs_sum_le_sum_abs _ _).trans_lt hu
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hb
  change |evaluate (coefficient (sign f)) s - evaluate (coefficient (sign g)) s| <
      (2:ℝ)^n * (2/2^n) at hb
  rw [evaluate_coefficient,evaluate_coefficient,hs,mul_div_cancel₀ _ (by positivity)] at hb
  exact (lt_irrefl _ hb)

/-- Index the jump list by all n-bit strings. -/
def numbering (n : ℕ) : SignCube (Fin n) ≃ Fin (2^n) :=
  Fintype.equivFinOfCardEq (by rw [card_signCube,Fintype.card_fin])

/-- Add a final sign, storing one truth-table value as an I or Z. -/
def augment (f : Table n) (s : SignCube (Fin n)) : SignCube (Option (Fin n))
  | none => f s
  | some i => s i

def query (x : Finset (Fin n)) : Finset (Option (Fin n)) :=
  insert none (x.map Function.Embedding.some)

theorem query_character (f : Table n) (s : SignCube (Fin n)) (x : Finset (Fin n)) :
    character (query x) (augment f s) = sign f s * character x s := by
  rw [query,character,Finset.prod_insert,Finset.prod_map]
  · rfl
  · simp

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
