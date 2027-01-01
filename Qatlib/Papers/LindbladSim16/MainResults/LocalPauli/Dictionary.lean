/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalPauli.Collect

@[expose] public section

/-!
# One finite Pauli table shared by all local terms
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalPauli

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.PauliClifford.PauliBasis
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped Classical

variable {D n k m p q r : ℕ} {S : Finset (Fin n)} {A B : Operator D}
  {v : Fin D ≃ Reg n}

/-- The width does not depend on either number of input summands. -/
def width (n k : ℕ) := Fintype.card (Address n k)

theorem width_eq (n k : ℕ) : width n k = (n*4+1)^k := card n k

theorem width_pos (n k : ℕ) : 0 < width n k := by rw [width_eq]; positivity

def dictionary (v : Fin D ≃ Reg n) (k : ℕ) (i : Fin (width n k)) :=
  gate v ((Fintype.equivFin (Address n k)).symm i)

theorem dictionary_unitary (v : Fin D ≃ Reg n) (k : ℕ) (i : Fin (width n k)) :
    dictionary v k i ∈ Matrix.unitaryGroup _ ℂ :=
  unitary v _

theorem dictionary_product (v : Fin D ≃ Reg n) (k : ℕ) (i : Fin (width n k)) :
    Native.IsString v (dictionary v k i) := product v _

/-- Linear combination with the scalar phases retained in the coefficients. -/
def combine (U : Fin q → Operator D) (c : Fin q → ℂ) := ∑ i, c i • U i

theorem represent (h : Supported v k A) :
    ∃ c : Fin (width n k) → ℂ,
      combine (dictionary v k) c = A ∧ coefficientMass c ≤ (4:ℝ)^k*‖A‖ := by
  obtain ⟨u,hu,hc⟩ := expansion h
  let e := (Fintype.equivFin (Address n k)).symm
  exact ⟨fun i => u (e i),(e.sum_comp (fun i => u i • gate v i)).trans hu,
    (e.sum_comp (fun i => ‖u i‖)).le.trans hc⟩

/-- Arbitrarily many local Hamiltonian summands can be collected
in one table. The cost of their norms enters linearly as in Eq. (10). -/
theorem aggregate {I : Type} [Fintype I] (H : I → Operator D)
    (h : ∀ j, Supported v k (H j)) :
    ∃ c : Fin (width n k) → ℂ, combine (dictionary v k) c = ∑ j, H j ∧
      coefficientMass c ≤ (4:ℝ)^k*∑ j, ‖H j‖ := by
  choose c ha hb using fun j => represent (h j)
  refine ⟨fun i => ∑ j, c j i,?_,?_⟩
  · unfold combine
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => ha j
  · rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => norm_sum_le (Finset.univ : Finset I) (fun j => c j i))).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => hb j

end Qatlib.Papers.LindbladSim16.MainResults.LocalPauli
