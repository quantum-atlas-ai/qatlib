/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalCleanError
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalSequence

@[expose] public section

/-!
# The unamplified program for the Hamiltonian exponential

The word consists of the single-bit rotation sequence on the lifted walk
and the inverse powers on the first branch. Both use the same oracle.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.RepeatedLind23.MainResults.Signal

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open Polynomial

variable {n : ℕ} {p q : ℂ[X]}

/-- Displaced polynomial evaluation with its compensating first-branch power. -/
def word (F : Matrix H I ℂ) (n : ℕ) (s : Sequence (2*n) p q) :=
  rewind F n ++ synth F s

omit [DecidableEq I] in
/-- Exact costs for the unamplified word, in block queries and additional matrix gates. -/
theorem word_counts (F : Matrix H I ℂ) (s : Sequence (2*n) p q) :
    adjointQueryCount (word F n s) = 6*n ∧ adjointGateCount (word F n s) = 10*n + 1 := by
  rw [word,adjointQueryCount_append,adjointGateCount_append,(rewind_counts F n).1,
    (rewind_counts F n).2,(synth_counts F s).1,(synth_counts F s).2]
  omega

/-- The direct word is well formed for an isometric signal frame. -/
theorem word_legal {F : Matrix H I ℂ} (hf : IsIsometry F) (s : Sequence (2*n) p q) :
    WellFormedAdjointCircuit (word F n s) :=
  (rewind_legal hf n).append (synth_legal hf s)

omit [Fintype I] [DecidableEq I] [DecidableEq H] in
private theorem column_take (F P Q : Matrix H I ℂ) :
    (column F 0)ᴴ * column P Q = Fᴴ * P := by
  ext i j
  simp [column,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply]

omit [DecidableEq I] in
private theorem frame_column (F : Matrix H I ℂ) :
    frame F = column (hamiltonianFrame F) 0 := by
  ext ⟨b,i⟩ j
  cases b <;> simp [frame,column,scaleEightFrame]

omit [Fintype I] [DecidableEq I] in
private theorem response_framed {d : ℕ} (s : Sequence d p q)
    (W : Matrix H H ℂ) (F : Matrix H I ℂ) :
    response W s * column F 0 = column (aeval W p * F) (aeval W q * F) := by
  have hc : column F 0 = column (1 : Matrix H H ℂ) 0 * F := by rw [column_mul]; simp
  rw [hc,← Matrix.mul_assoc,response_column,column_mul]

/-- The initialized block equals the normalized Taylor phase of the target
Hamiltonian, independently of the complementary polynomial. -/
theorem word_block {A : Matrix I I ℂ} {U : Matrix H H ℂ} {F : Matrix H I ℂ}
    (ha : A.IsHermitian) (h : ProjectedUnitaryEncoding A U F F)
    (t : ℝ) (s : Sequence (2*n) (phase t n) q) :
    compress (frame F) (evaluate (oracle U) (word F n s)) (frame F) =
      approximation A t n := by
  obtain ⟨hw,hf,hh⟩ := lifted_spec ha h
  rw [compress,frame_column,word,evaluate_append,Matrix.mul_assoc,
    Matrix.mul_assoc _ (evaluate _ (synth F s)),synth_eval h.unitary,
    response_framed,rewind_action h.unitary,column_take,← Matrix.mul_assoc
      ((lifted U F)ᴴ ^ n),phase_action hw hh,← Matrix.mul_assoc,
      show (hamiltonianFrame F)ᴴ * hamiltonianFrame F = 1 from hf,Matrix.one_mul]

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
