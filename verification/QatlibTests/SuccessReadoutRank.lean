module

import Qatlib.Concepts.KrausCompile.BinaryTree.SuccessReadoutRank

set_option autoImplicit false

namespace QatlibTests.SuccessReadoutRank

open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.KrausCompile.BinaryTree

example {A : Type*} {D E : ℕ} (K : A → Matrix (Fin E) (Fin D) ℂ)
    (i : Fin D) (j : Fin E) (a : A) : successKrausColumns K (i, j) a = K a j i :=
  rfl

example {D M : ℕ} (U : Matrix (Fin M × Fin D) (Fin M × Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin M × Fin D) ℂ)
    (seed : Fin M) (accept : Fin M → Bool) (reject : Fin M)
    (hreject : accept reject = false) :
    (ChoiMatrix (((readoutInstrument U hU seed).coarsen accept).branch true)).rank + 1 ≤ M :=
  choi_rank_add_one_le_physical_readout U hU seed accept reject hreject

private noncomputable def readoutUnitary : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ := 1

/-- The joint identity is a valid unitary for both readout tests. -/
private theorem readoutUnitary_mem :
    readoutUnitary ∈ Matrix.unitaryGroup (Fin 2 × Fin 1) ℂ :=
  (Matrix.unitaryGroup (Fin 2 × Fin 1) ℂ).one_mem

private def acceptLabel (label outcome : Fin 2) : Bool := decide (outcome = label)

private noncomputable def acceptedColumns (label : Fin 2) :
    Matrix (Fin 1 × Fin 1) {o : Fin 2 // acceptLabel label o = true} ℂ :=
  successKrausColumns (fun o => readoutKraus readoutUnitary 0 o.val)

private noncomputable def acceptedChoi (label : Fin 2) :
    Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ :=
  ChoiMatrix (((readoutInstrument readoutUnitary readoutUnitary_mem 0).coarsen
    (acceptLabel label)).branch true)

-- Accepting the input ancilla label retains a nonzero Kraus column and has rank one.
example : (acceptedColumns 0).rank = 1 ∧ (acceptedChoi 0).rank = 1 := by
  have hrank : (acceptedChoi 0).rank = (acceptedColumns 0).rank :=
    choi_rank_eq_readout_kraus_columns_rank readoutUnitary readoutUnitary_mem 0 (acceptLabel 0)
  let selected : {o : Fin 2 // acceptLabel 0 o = true} := ⟨0, rfl⟩
  have hone : (acceptedColumns 0).submatrix (fun _ : Fin 1 => (0, 0))
      (fun _ : Fin 1 => selected) = 1 := by
    ext i j
    rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
    simp [acceptedColumns, successKrausColumns, selected, readoutKraus, readoutUnitary]
  have hlower : 1 ≤ (acceptedColumns 0).rank := by
    simpa [hone] using Matrix.rank_submatrix_le (acceptedColumns 0)
      (fun _ : Fin 1 => (0, 0)) (fun _ : Fin 1 => selected)
  have hupper : (acceptedChoi 0).rank + 1 ≤ 2 :=
    choi_rank_add_one_le_physical_readout readoutUnitary readoutUnitary_mem 0 (acceptLabel 0) 1 rfl
  omega

-- Accepting only the other label retains a zero Kraus column of the very same instrument.
example :
    acceptedColumns 1 = 0 ∧ (acceptedChoi 1).rank = 0 := by
  have hzero : acceptedColumns 1 = 0 := by
    ext p o
    have ho : o.val = 1 := of_decide_eq_true o.property
    simp [acceptedColumns, successKrausColumns, readoutKraus, readoutUnitary, ho]
  have hrank : (acceptedChoi 1).rank = (acceptedColumns 1).rank :=
    choi_rank_eq_readout_kraus_columns_rank readoutUnitary readoutUnitary_mem 0 (acceptLabel 1)
  exact ⟨hzero, by rw [hrank, hzero, Matrix.rank_zero]⟩

end QatlibTests.SuccessReadoutRank
