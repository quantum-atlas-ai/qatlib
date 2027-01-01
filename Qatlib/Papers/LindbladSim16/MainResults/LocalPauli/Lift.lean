/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalPauli.Address

@[expose] public section

/-!
# Local Pauli words in the full computational register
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

/-- The global Pauli word is the support operator tensored with
identity on the complement, for the library's ordered wire split. -/
theorem lifted (hk : S.card ≤ k) (w : Fin S.card → Fin 4) :
    pauliWord (letter (encode hk w)) = partitionLift (split S) (pauliWord w) := by
  apply eq_partitionLift_of_entries
  intro x y
  let f := fun i => pauliBool (letter (encode hk w) i) (x i) (y i)
  have off (i : Fin n) (hi : i ∉ S) :
      f i = if x i = y i then 1 else 0 := by
    unfold f
    rw [away hk w hi]
    exact Matrix.one_apply
  change (∏ i, f i) = _
  by_cases he : outside S x = outside S y
  · rw [ite_eq_left he]
    have hh := (outside_eq_iff S x y).mp he
    have hp : (∏ i ∈ S, f i) = ∏ i, f i := by
      refine Finset.prod_subset (Finset.subset_univ S) ?_
      intro i _ hi
      rw [off i hi,ite_eq_left (hh i hi)]
    rw [←hp,←Finset.prod_coe_sort]
    symm
    apply Fintype.prod_equiv (S.orderIsoOfFin rfl).toEquiv
    intro i
    change _ = pauliBool (letter (encode hk w) (wireEmbedding S i))
      (x (wireEmbedding S i)) (y (wireEmbedding S i))
    rw [inside]
    rfl
  · rw [ite_eq_right he]
    have hx := mt (outside_eq_iff S x y).mpr he
    push Not at hx
    obtain ⟨i,hi,hu⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((off i hi).trans (ite_eq_right hu))

/-- The same ambient alphabet is used for every Hamiltonian
summand and every jump, even if they act at unrelated sites. -/
def gate (v : Fin D ≃ Reg n) (a : Address n k) : Operator D :=
  (pauliWord (letter a)).submatrix v v

theorem gate_eq (v : Fin D ≃ Reg n) (a : Address n k) :
    gate v a = Native.string v (fun i => Native.letter (letter a i)) := by
  ext i j
  simp only [gate,Matrix.submatrix_apply,pauliWord,convention,Native.string]

theorem unitary (v : Fin D ≃ Reg n) (a : Address n k) :
    gate v a ∈ Matrix.unitaryGroup _ ℂ := by
  rw [gate_eq]
  exact Native.string_unitary _ _ (fun _ => Native.letter_unitary _)

theorem product (v : Fin D ≃ Reg n) (a : Address n k) :
    Native.IsString v (gate v a) := by
  rw [gate_eq]
  exact Native.IsString.product (fun _ => Native.letter_unitary _)

end Qatlib.Papers.LindbladSim16.MainResults.LocalPauli
