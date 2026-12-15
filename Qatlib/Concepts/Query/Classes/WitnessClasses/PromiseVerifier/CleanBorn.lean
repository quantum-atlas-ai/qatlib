/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.FiniteGateDescription
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

/-!
# Clean initialization and Born readout for finite gate verifiers

The verifier receives a classical input and a density matrix on the witness wires. An
isometric embedding inserts the input and a zero workspace, including one designated
output qubit. A legal word over the fixed Hadamard, X, T, inverse T and CNOT vocabulary
acts on this joint register. Measuring the output bit gives complementary, normalized
Born probabilities. The formulation allows mixed witnesses and retains phase coherence.
-/

namespace Qatlib.Concepts.WitnessClasses.PromiseVerifier

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open scoped ComplexOrder

set_option autoImplicit false

/-- A legal finite gate word with witness wires and zero-initialized scratch wires.
The final wire is the output and is additional to the scratch space. -/
structure VerifierCircuit (n : ℕ) where
  witness : ℕ
  scratch : ℕ
  gates : List FiniteGateCode
  legal : finiteWordLegal (n + witness + scratch + 1) gates = true

variable {n : ℕ}

/-- The joint register has input, witness and scratch wires followed by one output wire. -/
abbrev VerifierCircuit.width (V : VerifierCircuit n) : ℕ :=
  n + V.witness + V.scratch + 1

/-- A quantum witness is an arbitrary positive semidefinite trace-one matrix on the witness
register. The zero-qubit register has a single basis label. -/
abbrev DensityWitness (m : ℕ) :=
  {ρ : Matrix (Reg m) (Reg m) ℂ // ρ.PosSemidef ∧ ρ.trace = 1}

/-- The initial basis label with input `x`, witness label `z`, and all auxiliary bits false. -/
def VerifierCircuit.cleanLabel (V : VerifierCircuit n) (x : Reg n) (z : Reg V.witness) :
    Reg V.width :=
  Fin.addCases (Fin.addCases (Fin.addCases x z) (fun _ => false)) (fun _ => false)

/-- Reading the witness wires recovers the witness label, so distinct labels embed
as distinct basis states even with the same classical input and clean workspace. -/
theorem VerifierCircuit.cleanLabel_injective (V : VerifierCircuit n) (x : Reg n) :
    Function.Injective (V.cleanLabel x) := by
  intro z z' h
  funext i
  simpa [VerifierCircuit.cleanLabel] using
    congrFun h ((i.natAdd n).castAdd V.scratch |>.castAdd 1)

/-- Every scratch wire is false in the embedded initial label. -/
@[simp] theorem VerifierCircuit.cleanLabel_scratch (V : VerifierCircuit n)
    (x : Reg n) (z : Reg V.witness) (i : Fin V.scratch) :
    V.cleanLabel x z ((i.natAdd (n + V.witness)).castAdd 1) = false := by
  simp [VerifierCircuit.cleanLabel]

/-- The final wire is false in every clean initial label. -/
@[simp] theorem VerifierCircuit.cleanLabel_last (V : VerifierCircuit n)
    (x : Reg n) (z : Reg V.witness) :
    V.cleanLabel x z (Fin.last (n + V.witness + V.scratch)) = false := by
  change V.cleanLabel x z ((0 : Fin 1).natAdd (n + V.witness + V.scratch)) = false
  simp [VerifierCircuit.cleanLabel]

/-- The rectangular clean initialization matrix has the embedded basis kets as its columns. -/
def VerifierCircuit.cleanFrame (V : VerifierCircuit n) (x : Reg n) :
    Matrix (Reg V.width) (Reg V.witness) ℂ :=
  fun y z => Ket (V.cleanLabel x z) y

/-- The clean initialization matrix has orthonormal columns. -/
theorem VerifierCircuit.cleanFrame_isometry (V : VerifierCircuit n) (x : Reg n) :
    (V.cleanFrame x)ᴴ * V.cleanFrame x = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (V.cleanLabel x i)]
  · simp [VerifierCircuit.cleanFrame, Matrix.one_apply, ket_apply,
      (V.cleanLabel_injective x).eq_iff]
  · intro y _ hy
    simp [VerifierCircuit.cleanFrame, ket_apply, hy]
  · simp

/-- Conjugation by an isometry preserves positivity and unit trace. -/
theorem isometric_conjugation {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (A : Matrix J I ℂ) (hA : Aᴴ * A = 1) (ρ : Matrix I I ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (A * ρ * Aᴴ).PosSemidef ∧ (A * ρ * Aᴴ).trace = 1 := by
  refine ⟨hp.mul_mul_conjTranspose_same A, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hA, Matrix.one_mul, ht]

/-- The full initial density matrix is the clean embedding of the supplied witness. -/
noncomputable def VerifierCircuit.initialize (V : VerifierCircuit n) (x : Reg n)
    (ρ : DensityWitness V.witness) : DensityWitness V.width :=
  ⟨V.cleanFrame x * ρ.val * (V.cleanFrame x)ᴴ,
    isometric_conjugation _ (V.cleanFrame_isometry x) _ ρ.property.1 ρ.property.2⟩

/-- Clean initialization places each matrix entry at the two embedded witness labels. -/
theorem VerifierCircuit.initialize_entry (V : VerifierCircuit n) (x : Reg n)
    (ρ : DensityWitness V.witness) (z z' : Reg V.witness) :
    (V.initialize x ρ).val (V.cleanLabel x z) (V.cleanLabel x z') = ρ.val z z' := by
  classical
  simp [VerifierCircuit.initialize, VerifierCircuit.cleanFrame, ket_apply, Matrix.mul_apply,
    (V.cleanLabel_injective x).eq_iff, ite_mul, mul_ite]

/-- The joint initial density has no rows outside the subspace with input `x` and zero
auxiliary wires. -/
theorem VerifierCircuit.initialize_zero_row (V : VerifierCircuit n) (x : Reg n)
    (ρ : DensityWitness V.witness) (y y' : Reg V.width)
    (hy : ∀ z, y ≠ V.cleanLabel x z) :
    (V.initialize x ρ).val y y' = 0 := by
  simp [VerifierCircuit.initialize, VerifierCircuit.cleanFrame, ket_apply, Matrix.mul_apply, hy]

/-- A clean initial density matrix has no row supported on an output-one label. -/
theorem VerifierCircuit.initialize_output_one_row (V : VerifierCircuit n) (x : Reg n)
    (ρ : DensityWitness V.witness) (y y' : Reg V.width)
    (hy : y (Fin.last (n + V.witness + V.scratch)) = true) :
    (V.initialize x ρ).val y y' = 0 := by
  apply V.initialize_zero_row
  intro z h
  simp [h] at hy

/-- The product of gate matrices ordered so the first list entry acts first. -/
noncomputable def wordMatrix (width : ℕ) : List FiniteGateCode →
    Matrix (Reg width) (Reg width) ℂ
  | [] => 1
  | g :: gs => wordMatrix width gs * finiteCodeMatrix width g

/-- A legal word acts by a unitary matrix. -/
theorem wordMatrix_unitary (width : ℕ) (gs : List FiniteGateCode)
    (h : finiteWordLegal width gs = true) :
    wordMatrix width gs ∈ Matrix.unitaryGroup (Reg width) ℂ := by
  induction gs with
  | nil => exact (Matrix.unitaryGroup _ _).one_mem
  | cons g gs ih =>
    have hg : finiteCodeLegal width g = true ∧ finiteWordLegal width gs = true := by
      simpa [finiteWordLegal] using h
    exact (Matrix.unitaryGroup _ _).mul_mem (ih hg.2) (finiteCodeMatrix_unitary _ _ hg.1)

/-- The matrix product implements the existing finite gate circuit execution. -/
theorem wordMatrix_mulVec (width : ℕ) (gs : List FiniteGateCode) (ψ : QState (Reg width)) :
    wordMatrix width gs *ᵥ ψ = Run 1 (finiteCodeCircuit width gs) ψ := by
  induction gs generalizing ψ with
  | nil => simp [wordMatrix, finiteCodeCircuit]
  | cons g gs ih =>
    rw [wordMatrix, ← Matrix.mulVec_mulVec, ih]
    simp only [finiteCodeCircuit, List.map_cons, run_gate, ApplyGate]

/-- The final density matrix after all gates act on the clean joint initial state. -/
noncomputable def VerifierCircuit.outputState (V : VerifierCircuit n) (x : Reg n)
    (ρ : DensityWitness V.witness) : DensityWitness V.width :=
  let U := wordMatrix V.width V.gates
  let σ := V.initialize x ρ
  ⟨U * σ.val * Uᴴ, isometric_conjugation U
    (by simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (wordMatrix_unitary _ _ V.legal))
    _ σ.property.1 σ.property.2⟩

/-- The basis labels for an outcome of computational-basis measurement of the final wire. -/
def VerifierCircuit.outcome (V : VerifierCircuit n) (bit : Bool) : Finset (Reg V.width) :=
  Finset.univ.filter fun y => y (Fin.last (n + V.witness + V.scratch)) = bit

/-- The Born probability of an output bit is the sum of the final density matrix's
diagonal entries over the corresponding computational-basis event. -/
noncomputable def VerifierCircuit.probability (V : VerifierCircuit n) (x : Reg n)
    (ρ : DensityWitness V.witness) (bit : Bool) : ℝ :=
  ∑ y ∈ V.outcome bit, ((V.outputState x ρ).val y y).re

/-- Acceptance is the Born probability of reading one on the output wire. -/
noncomputable def VerifierCircuit.accept (V : VerifierCircuit n) (x : Reg n)
    (ρ : DensityWitness V.witness) : ℝ := V.probability x ρ true

/-- Both outcomes have nonnegative Born probability. -/
theorem VerifierCircuit.probability_nonneg (V : VerifierCircuit n) (x : Reg n)
    (ρ : DensityWitness V.witness) (bit : Bool) : 0 ≤ V.probability x ρ bit := by
  apply Finset.sum_nonneg
  intro y _
  exact (Complex.nonneg_iff.mp ((V.outputState x ρ).property.1.diag_nonneg (i := y))).1

/-- Rejecting and accepting events partition the basis, so their Born probabilities sum to one. -/
theorem VerifierCircuit.probability_total (V : VerifierCircuit n) (x : Reg n)
    (ρ : DensityWitness V.witness) : V.probability x ρ false + V.probability x ρ true = 1 := by
  have ht := congrArg Complex.re (V.outputState x ρ).property.2
  change Complex.reLm (∑ y, (V.outputState x ρ).val y y) = 1 at ht
  rw [map_sum] at ht
  rw [VerifierCircuit.probability, VerifierCircuit.probability,
    VerifierCircuit.outcome, VerifierCircuit.outcome, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib, ← ht]
  apply Finset.sum_congr rfl
  intro y _
  cases y (Fin.last (n + V.witness + V.scratch)) <;> simp

/-- In particular, accepting is an event of probability between zero and one. -/
theorem VerifierCircuit.accept_bounds (V : VerifierCircuit n) (x : Reg n)
    (ρ : DensityWitness V.witness) : 0 ≤ V.accept x ρ ∧ V.accept x ρ ≤ 1 := by
  refine ⟨V.probability_nonneg x ρ true, ?_⟩
  have hn := V.probability_nonneg x ρ false
  have ht := V.probability_total x ρ
  unfold VerifierCircuit.accept
  linarith

/-- The accepting measurement effect on the witness register, obtained by pulling the
output-one projector back through the circuit and clean initialization. -/
noncomputable def VerifierCircuit.acceptEffect (V : VerifierCircuit n) (x : Reg n) :
    Matrix (Reg V.witness) (Reg V.witness) ℂ :=
  let A := wordMatrix V.width V.gates * V.cleanFrame x
  Aᴴ * Matrix.diagonal (fun y => if y ∈ V.outcome true then (1 : ℂ) else 0) * A

/-- The accepting measurement effect is positive semidefinite. -/
theorem VerifierCircuit.acceptEffect_posSemidef (V : VerifierCircuit n) (x : Reg n) :
    (V.acceptEffect x).PosSemidef := by
  unfold VerifierCircuit.acceptEffect
  apply Matrix.PosSemidef.conjTranspose_mul_mul_same
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro y
  split_ifs <;> simp

/-- The physical accepting Born probability is the trace pairing of the witness
density matrix with the induced accepting effect. -/
theorem VerifierCircuit.accept_eq_trace (V : VerifierCircuit n) (x : Reg n)
    (ρ : DensityWitness V.witness) :
    V.accept x ρ = ((V.acceptEffect x * ρ.val).trace).re := by
  let A := wordMatrix V.width V.gates * V.cleanFrame x
  let P : Matrix (Reg V.width) (Reg V.width) ℂ :=
    Matrix.diagonal fun y => if y ∈ V.outcome true then 1 else 0
  have hout : (V.outputState x ρ).val = A * ρ.val * Aᴴ := by
    simp only [A, VerifierCircuit.outputState, VerifierCircuit.initialize,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htrace : (Aᴴ * P * A * ρ.val).trace = (P * (A * ρ.val * Aᴴ)).trace := by
    simpa only [Matrix.mul_assoc] using
      (Matrix.trace_mul_comm Aᴴ (P * (A * ρ.val)))
  change V.probability x ρ true = ((Aᴴ * P * A * ρ.val).trace).re
  rw [htrace, ← hout, VerifierCircuit.probability]
  change _ = Complex.reLm (∑ y, (P * (V.outputState x ρ).val) y y)
  rw [map_sum]
  calc
    _ = ∑ y : Reg V.width, if y ∈ V.outcome true then ((V.outputState x ρ).val y y).re else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = _ := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [P, Matrix.diagonal_mul]
      by_cases hy : y ∈ V.outcome true <;> simp [hy]

/-- The density matrix of a computational-basis witness, as used by a classical prover. -/
noncomputable def basisWitness {m : ℕ} (z : Reg m) : DensityWitness m :=
  ⟨outerProduct (Ket z), outerProduct_density (normalized_ket z)⟩

/-- The density matrix of a matrix-vector product is the conjugation of the input
outer product by the matrix, also for rectangular matrices. -/
private theorem outerProduct_mulVec_rect {I J : Type} [Fintype I]
    (A : Matrix J I ℂ) (ψ : QState I) :
    outerProduct (A *ᵥ ψ) = A * outerProduct ψ * Aᴴ := by
  ext i j
  have starNorm : ∀ z : ℂ, (starRingEnd ℂ) z = star z := fun _ => rfl
  simp only [outerProduct_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, map_sum, map_mul]
  simp only [starNorm]
  rw [Finset.mul_sum]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- On a computational-basis witness, the mixed-state readout agrees with the pure-state
Born measurement of the actual gate execution on the clean joint basis ket. -/
theorem VerifierCircuit.probability_basis (V : VerifierCircuit n) (x : Reg n)
    (z : Reg V.witness) (bit : Bool) :
    V.probability x (basisWitness z) bit =
      MeasureProb (Run 1 (finiteCodeCircuit V.width V.gates) (Ket (V.cleanLabel x z)))
        (V.outcome bit) := by
  have hframe : V.cleanFrame x *ᵥ Ket z = Ket (V.cleanLabel x z) := by
    ext y
    simp [VerifierCircuit.cleanFrame, Matrix.mulVec, dotProduct, ket_apply, mul_ite]
  simp only [VerifierCircuit.probability, VerifierCircuit.outputState,
    VerifierCircuit.initialize, basisWitness, ← outerProduct_mulVec_rect, hframe, wordMatrix_mulVec]
  apply Finset.sum_congr rfl
  intro y _
  simp only [BornProb, outerProduct_apply, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

end Qatlib.Concepts.WitnessClasses.PromiseVerifier
