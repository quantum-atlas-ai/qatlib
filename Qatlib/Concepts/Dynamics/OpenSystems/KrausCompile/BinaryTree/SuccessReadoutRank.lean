/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ChannelStructureDefs
public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.QuantumGibbs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Choi rank and successful readout labels

A finite successful Kraus family gives a Gram factor of the exact
success Choi matrix. The rank bounds apply to the coarse success
branch, even when the implementation forgets its finer labels.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.KrausCompile.BinaryTree

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder

/-- The success Kraus operators, reshaped into columns in the public
input-output order of the Choi matrix. -/
@[expose] public def successKrausColumns {A : Type*} {D E : ℕ}
    (K : A → Matrix (Fin E) (Fin D) ℂ) : Matrix (Fin D × Fin E) A ℂ :=
  fun p a => K a p.2 p.1

/-- A Kraus sandwich on a matrix unit is the outer product of the
corresponding two input columns of the Kraus operator. -/
private theorem sandwich_matrixUnit_entry {D E : ℕ}
    (K : Matrix (Fin E) (Fin D) ℂ) (i j : Fin D) (a b : Fin E) :
    (K * matrixUnit i j * Kᴴ) a b = K a i * star (K b j) := by
  have hright (x : Fin D) :
      (matrixUnit i j * Kᴴ) x b = if x = i then star (K b j) else 0 := by
    by_cases hx : x = i
    · subst x
      simp [matrixUnit, Matrix.conjTranspose_apply]
    · rw [ite_eq_right hx, matrixUnit]
      exact Matrix.single_mul_apply_of_ne (1 : ℂ) i j x b hx Kᴴ
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp [hright, mul_ite]

/-- The actual successful operator map has Choi matrix equal to the
Gram product of its successful Kraus columns. -/
public theorem choi_eq_successKraus_gram {A : Type*} [Fintype A] {D E : ℕ}
    (T : Operator D →ₗ[ℂ] Operator E) (K : A → Matrix (Fin E) (Fin D) ℂ)
    (hK : ∀ X, T X = ∑ a : A, K a * X * (K a)ᴴ) :
    ChoiMatrix T = successKrausColumns K * (successKrausColumns K)ᴴ := by
  apply Matrix.ext
  rintro ⟨i, u⟩ ⟨j, v⟩
  change T (matrixUnit i j) u v = _
  rw [hK, Matrix.mul_apply]
  simp only [Matrix.sum_apply, sandwich_matrixUnit_entry, Matrix.conjTranspose_apply,
    successKrausColumns]

/-- The number of independent successful Kraus columns is intrinsic
to the success map, including the zero map or redundant labels. -/
public theorem choi_rank_eq_successKraus_columns_rank {A : Type*} [Fintype A] {D E : ℕ}
    (T : Operator D →ₗ[ℂ] Operator E) (K : A → Matrix (Fin E) (Fin D) ℂ)
    (hK : ∀ X, T X = ∑ a : A, K a * X * (K a)ᴴ) :
    (ChoiMatrix T).rank = (successKrausColumns K).rank := by
  rw [choi_eq_successKraus_gram T K hK, Matrix.rank_self_mul_conjTranspose]

/-- An exact success branch formed from one Kraus operator per accepted
readout coordinate needs at least its Choi rank in accepted coordinates. -/
public theorem choi_rank_le_successKraus_count {A : Type*} [Fintype A] {D E : ℕ}
    (T : Operator D →ₗ[ℂ] Operator E) (K : A → Matrix (Fin E) (Fin D) ℂ)
    (hK : ∀ X, T X = ∑ a : A, K a * X * (K a)ᴴ) :
    (ChoiMatrix T).rank ≤ Fintype.card A := by
  rw [choi_rank_eq_successKraus_columns_rank T K hK]
  exact Matrix.rank_le_card_width _

/-- The success branch of the coarse readout has Choi rank equal to the rank of the
columns indexed by the accepted outcomes of that same unitary readout. -/
public theorem choi_rank_eq_readout_kraus_columns_rank {D M : ℕ}
    (U : Matrix (Fin M × Fin D) (Fin M × Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin M × Fin D) ℂ)
    (seed : Fin M) (accept : Fin M → Bool) :
    (ChoiMatrix (((readoutInstrument U hU seed).coarsen accept).branch true)).rank =
      (successKrausColumns (fun o : {j : Fin M // accept j = true} =>
        readoutKraus U seed o.val)).rank := by
  apply choi_rank_eq_successKraus_columns_rank
  intro X
  simp only [Instrument.coarsen, LinearMap.sum_apply, readoutInstrument, Instrument.ofKraus_branch]
  simpa only [Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun o => accept o = true)
      (fun o => readoutKraus U seed o * X * (readoutKraus U seed o)ᴴ)).symm

/-- The physical coarse readout of a supplied unitary has Choi rank at
most the number of accepted ancilla coordinates. -/
public theorem choi_rank_le_physical_readout {D M : ℕ}
    (U : Matrix (Fin M × Fin D) (Fin M × Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin M × Fin D) ℂ)
    (a : Fin M) (accept : Fin M → Bool) :
    (ChoiMatrix (((readoutInstrument U hU a).coarsen accept).branch true)).rank ≤
      Fintype.card {o : Fin M // accept o = true} := by
  apply choi_rank_le_successKraus_count _
    (fun o : {j : Fin M // accept j = true} => readoutKraus U a o.val)
  intro X
  simp only [Instrument.coarsen, LinearMap.sum_apply, readoutInstrument, Instrument.ofKraus_branch]
  simpa only [Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun o => accept o = true)
      (fun o => readoutKraus U a o * X * (readoutKraus U a o)ᴴ)).symm

/-- If there is a rejected coordinate in the physical readout, the
ancilla dimension has room for the success Choi rank and a rejection. -/
public theorem choi_rank_add_one_le_physical_readout {D M : ℕ}
    (U : Matrix (Fin M × Fin D) (Fin M × Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin M × Fin D) ℂ)
    (a : Fin M) (accept : Fin M → Bool) (reject : Fin M) (hr : accept reject = false) :
    (ChoiMatrix (((readoutInstrument U hU a).coarsen accept).branch true)).rank + 1 ≤ M := by
  have hlt : Fintype.card {o : Fin M // accept o = true} < Fintype.card (Fin M) := by
    apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
    intro h
    obtain ⟨o, ho⟩ := h reject
    have hyes := o.property
    rw [ho, hr] at hyes
    contradiction
  rw [Fintype.card_fin] at hlt
  exact Nat.succ_le_of_lt ((choi_rank_le_physical_readout U hU a accept).trans_lt hlt)

end Qatlib.Concepts.KrausCompile.BinaryTree
