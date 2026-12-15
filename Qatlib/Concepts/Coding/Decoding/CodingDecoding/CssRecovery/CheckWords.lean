/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Decoding.CodingDecoding.CssRecovery.CssCircuit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Compiled CSS syndrome extraction

A binary parity check compiles to a row-ordered word of data-to-ancilla CNOTs. The
resulting two-round instrument measures joint CSS syndromes, with two layers of
transversal Hadamards. The fault interface here tracks post-CNOT bit flips in
the measurement basis, with noiseless preparation, Hadamard, and readout.
-/

@[expose] public section

namespace Qatlib.Concepts.CodingDecoding.CssRecovery

open Qatlib.Concepts.CodingDecoding.CssRecovery
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Concepts.CodingDecoding.CssTesters.CssTester
open Qatlib.Concepts.CodingDecoding.CssTesters.CodingDecoding
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open scoped Matrix

variable {n m p q : ℕ}

/-- Emit one data-to-ancilla CNOT for each nonzero matrix entry, in row-major order. -/
def checkWord (A : Matrix (Fin m) (Fin n) (ZMod 2)) : List (ParityGate n m) :=
  (List.ofFn fun j => (List.ofFn fun i =>
    if A j i = 0 then [] else [⟨i, j⟩]).flatten).flatten

/-- The check matrix adds across concatenated CNOT words. -/
private theorem circuitCheck_append (u v : List (ParityGate n m)) :
    circuitCheck (u ++ v) = circuitCheck u + circuitCheck v := by
  induction u with
  | nil => simp [circuitCheck]
  | cons g u ih => simp [circuitCheck, ih, add_assoc]

/-- Flattening a list of CNOT words sums their check matrices. -/
private theorem circuitCheck_flatten (ws : List (List (ParityGate n m))) :
    circuitCheck ws.flatten = (ws.map circuitCheck).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [circuitCheck_append, ih]

/-- The emitted word implements the supplied binary check matrix entry by entry. -/
theorem circuitCheck_checkWord (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    circuitCheck (checkWord A) = A := by
  simp only [checkWord, circuitCheck_flatten, List.map_ofFn, Function.comp_apply, List.sum_ofFn]
  ext j i
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · by_cases h : A j i = 0
      · simp [h, circuitCheck]
      · have h' : A j i = 1 := by
          have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          exact (hcases _).resolve_left h
        simp [h', circuitCheck, gateCheck]
    · intro k _ hk
      split_ifs <;> simp [circuitCheck, gateCheck, hk]
    · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    split_ifs <;> simp [circuitCheck, gateCheck, hk]
  · simp

/-- The number of CNOTs emitted is the sum of the row Hamming weights. -/
theorem length_checkWord (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (checkWord A).length = ∑ j, bitWeight (A j) := by
  simp only [checkWord, List.length_flatten, List.map_ofFn, Function.comp_apply, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  simp only [bitWeight, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : A j i = 0 <;> simp [h]

/-- Execute the compiled X and Z check words and retain the pair of syndrome registers. -/
@[no_expose] noncomputable def compiledExtraction (c : CssData (Fin n) (Fin p) (Fin q)) :
    Instrument (Bits p × Bits q) (Fintype.card (Bits n)) (Fintype.card (Bits n)) :=
  cssExtract (checkWord c.hX) (checkWord c.hZ)

/-- Every branch of the compiled instrument is conjugation by the joint CSS projector. -/
theorem compiledExtraction_branch (c : CssData (Fin n) (Fin p) (Fin q))
    (η : Bits p × Bits q) :
    (compiledExtraction c).branch η =
      conjBranch (Matrix.reindexAlgEquiv ℂ ℂ (dataIndex n) (cssSyndromeProjector c η)) :=
  css_extract c _ _ (circuitCheck_checkWord _) (circuitCheck_checkWord _) η

/-- Elementary extraction gates count CNOTs and both transversal Hadamard layers. -/
def extractionGateCount (c : CssData (Fin n) (Fin p) (Fin q)) : ℕ :=
  (checkWord c.hX).length + (checkWord c.hZ).length + 2 * n

/-- Extraction uses one CNOT per nonzero check entry and two Hadamards per data wire. -/
theorem extractionGateCount_eq (c : CssData (Fin n) (Fin p) (Fin q)) :
    extractionGateCount c = (∑ i, bitWeight (c.hX i)) + (∑ j, bitWeight (c.hZ j)) + 2 * n := by
  simp only [extractionGateCount, length_checkWord]

/-- Compiled readout has one single-qubit measurement per X or Z ancillary wire. -/
theorem syndromeMeasurements_eq (c : CssData (Fin n) (Fin p) (Fin q)) :
    syndromeMeasurements c = p + q := by
  simp [syndromeMeasurements]

/-- A post-CNOT fault toggles only the gate's own control and target, as specified by
two binary bits in the measurement basis of the parity round. -/
def localFlip (g : ParityGate n m) (b : ZMod 2 × ZMod 2) : Joint n m :=
  (Function.update 0 g.control b.1, Function.update 0 g.target b.2)

/-- At a CNOT location, at most one data bit is toggled. -/
theorem localFlip_weight (g : ParityGate n m) (b : ZMod 2 × ZMod 2) :
    bitWeight (localFlip g b).1 ≤ 1 := by
  have h : Finset.univ.filter (fun i => (localFlip g b).1 i ≠ 0) ⊆ {g.control} := by
    intro i hi
    have hn := (Finset.mem_filter.mp hi).2
    by_contra hs
    have hne : i ≠ g.control := by simpa using hs
    exact hn (by simp [localFlip, Function.update_of_ne hne])
  simpa [bitWeight] using Finset.card_le_card h

/-- Execute the fault pattern on zero input to compute the propagated displacement. -/
def localDisplacement (gs : List (ParityGate n m)) (b : Fin gs.length → ZMod 2 × ZMod 2)
    (F : Finset (Fin gs.length)) : Joint n m :=
  faultRun gs (faultsAt gs (fun i => localFlip gs[i] (b i)) F) 0

/-- The physical bit flips in the rotated X round become phase residuals. The Z round
produces translation residuals. The ideal branch is selected by subtracting the measured
displacements from the reported bits. -/
theorem compiledExtraction_fault_branch (c : CssData (Fin n) (Fin p) (Fin q))
    (xs : Fin (checkWord c.hX).length → ZMod 2 × ZMod 2)
    (zs : Fin (checkWord c.hZ).length → ZMod 2 × ZMod 2)
    (F : Finset (Fin (checkWord c.hX).length)) (G : Finset (Fin (checkWord c.hZ).length))
    (η : Bits p × Bits q) :
    let X := checkWord c.hX
    let Z := checkWord c.hZ
    let dx := localDisplacement X xs F
    let dz := localDisplacement Z zs G
    readAfter (faultyOp Z (faultsAt Z (fun i => localFlip Z[i] (zs i)) G)) η.2 *
        (basisHad n * readAfter (faultyOp X (faultsAt X (fun i => localFlip X[i] (xs i)) F))
          η.1 * basisHad n) =
      (cssPauliX dz.1 * cssPauliZ dx.1) * cssSyndromeProjector c (η.1 - dx.2, η.2 - dz.2) :=
  css_faultBranch c _ _ (circuitCheck_checkWord _) (circuitCheck_checkWord _) _ _ η

/-- The joint Pauli residual is bounded by the number of selected faulty CNOT locations. -/
theorem localDisplacement_css_weight (xs : List (ParityGate n p)) (zs : List (ParityGate n q))
    (x : Fin xs.length → ZMod 2 × ZMod 2) (z : Fin zs.length → ZMod 2 × ZMod 2)
    (F : Finset (Fin xs.length)) (G : Finset (Fin zs.length)) :
    pauliWeight (localDisplacement zs z G).1 (localDisplacement xs x F).1 ≤ F.card + G.card :=
  css_faultWeight xs zs _ _ (fun _ => localFlip_weight _ _) (fun _ => localFlip_weight _ _) F G

/-- Concatenating two parity words on the same registers accumulates the second local
displacement and propagates the first through the second check matrix. -/
theorem localDisplacement_cascade (gs hs : List (ParityGate n m))
    (g : Fin gs.length → ZMod 2 × ZMod 2) (h : Fin hs.length → ZMod 2 × ZMod 2)
    (F : Finset (Fin gs.length)) (G : Finset (Fin hs.length)) (v : Joint n m) :
    faultRun hs (faultsAt hs (fun i => localFlip hs[i] (h i)) G)
        (faultRun gs (faultsAt gs (fun i => localFlip gs[i] (g i)) F) v) =
      parityRun hs (parityRun gs v) +
        (((localDisplacement gs g F).1,
          (localDisplacement gs g F).2 + circuitCheck hs *ᵥ (localDisplacement gs g F).1) +
        localDisplacement hs h G) := by
  rw [fault_comp]
  exact congrArg (fun w => parityRun hs (parityRun gs v) +
    (w + localDisplacement hs h G)) (parity_run hs (localDisplacement gs g F))

end Qatlib.Concepts.CodingDecoding.CssRecovery
