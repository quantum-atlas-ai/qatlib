/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.PauliClifford.ExactRank.BooleanCharacters
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.PauliClifford.PauliAlgebra.CliffordTableauConstruction

@[expose] public section

open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

namespace QatlibTests.CliffordCompletionCoreRegression
open Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding
open Qatlib.Concepts.PauliClifford.PauliAlgebra.Row

/-!
# Strict consumer for the Clifford tableau construction package

This regression file is a strict consumer of
`Qatlib.Concepts.PauliClifford.PauliAlgebra.CliffordTableauConstruction`. It exercises
the *actual* statements of the construction package on non-trivial inputs (single-qubit
`X`/`Z`/`Y` Paulis with phases, and the `H`/`S`/`CNOT` generator conjugation).

The namespace is local to this package; no pre-existing test FQN is redeclared here.
-/

set_option autoImplicit false

namespace Tests.CliffordTableauConstructionRegression

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.PauliClifford.PauliAlgebra.CliffordTableauConstruction
open Matrix

/-- The symplectic commutation criterion is exactly the operator commutation law. -/
example (n : ℕ) (p q : PauliElem n) :
    op p * op q = op q * op p ↔
      Qatlib.Concepts.PauliClifford.PauliAlgebra.symplecticForm
          (symplecticX p.word, symplecticZ p.word)
          (symplecticX q.word, symplecticZ q.word) = 0 :=
  op_commute_iff p q

#print axioms op_commute_iff

/-- The single-qubit `X` and `Z` Paulis. -/
def pauliX1 : PauliElem 1 := ⟨fun _ => Pauli1.X, 0⟩

/-- The single-qubit `Z` Pauli. -/
def pauliZ1 : PauliElem 1 := ⟨fun _ => Pauli1.Z, 0⟩

/-- The symplectic form of the single-qubit `X` and `Z` letters is the nonzero element
of `ZMod 2`: they anticommute. -/
example : Qatlib.Concepts.PauliClifford.PauliAlgebra.symplecticForm
      (symplecticX pauliX1.word, symplecticZ pauliX1.word)
      (symplecticX pauliZ1.word, symplecticZ pauliZ1.word) = 1 := by
  decide

/-- Hence the actual `X` and `Z` operators do not commute. -/
example : ¬ (op pauliX1 * op pauliZ1 = op pauliZ1 * op pauliX1) := by
  intro h
  have hsym := (op_commute_iff pauliX1 pauliZ1).mp h
  have hone : Qatlib.Concepts.PauliClifford.PauliAlgebra.symplecticForm
        (symplecticX pauliX1.word, symplecticZ pauliX1.word)
        (symplecticX pauliZ1.word, symplecticZ pauliZ1.word) = 1 := by
    decide
  have hcontra : (1 : ZMod 2) = 0 := by
    unfold pauliCommute at hsym
    rw [hone] at hsym
    exact hsym
  exact absurd hcontra (by decide)

/-- A Hermitian Pauli operator is an involution and self-adjoint. -/
example (p : PauliElem 3) (hp : IsHermitianPauli p) :
    op p * op p = 1 ∧ (op p)ᴴ = op p :=
  ⟨op_mul_self hp, op_conjTranspose_herm hp⟩

#print axioms op_mul_self
#print axioms op_conjTranspose_herm

/-- The single-qubit `Y` Pauli with phase `2` is a Hermitian Pauli and an involution. -/
example : op (⟨fun _ => Pauli1.Y, 2⟩ : PauliElem 1)
      * op (⟨fun _ => Pauli1.Y, 2⟩ : PauliElem 1) = 1 :=
  op_mul_self (by simp [IsHermitianPauli])

/-- The `H` conjugation of a `Z` letter is an `X` letter with the claimed phase law. -/
example : (verifiedCliffordAction (.H (0 : Fin 1)) (⟨fun _ => Pauli1.Z, 0⟩ : PauliElem 1)).word
      0 = Pauli1.X := by
  simp [verifiedCliffordAction, conjHWord]


/-- The `+1`/`-1` branch projectors of a Pauli observable are orthogonal projectors
and are complementary. -/
example (p : PauliElem 2) (hp : IsHermitianPauli p) :
    Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector (pauliBranchProjector p true) ∧
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector (pauliBranchProjector p false) ∧
      pauliBranchProjector p true + pauliBranchProjector p false = 1 :=
  ⟨pauliBranchProjector_isOrthogonalProjector hp true,
    pauliBranchProjector_isOrthogonalProjector hp false,
    pauliBranchProjector_add p⟩

#print axioms pauliBranchProjector_isOrthogonalProjector
#print axioms pauliBranchProjector_add
#print axioms pauliBranch_deterministic
#print axioms pauliBranch_equiprobable
#print axioms pauliBranchMass_fairBit

/-- The single-qubit `Z` Pauli is a Hermitian Pauli whose branch projectors are
complementary. -/
example : pauliBranchProjector (⟨fun _ => Pauli1.Z, 0⟩ : PauliElem 1) true
      + pauliBranchProjector (⟨fun _ => Pauli1.Z, 0⟩ : PauliElem 1) false = 1 :=
  pauliBranchProjector_add _

/-- The paid fair bit has the uniform law on the two outcomes. -/
example : fairBitLaw.prob true = 1 / 2 ∧ fairBitLaw.prob false = 1 / 2 := by
  norm_num [fairBitLaw]

/-! ## The averaged projector -/

/-- A `Z`-type Pauli on two qubits (acting on qubit 0). -/
def pauliZ0 : PauliElem 2 := ⟨fun k => if k = 0 then Pauli1.Z else Pauli1.I, 0⟩

/-- The single-generator list `[Z_0]`. -/
def gsZ0 : List (PauliElem 2) := [pauliZ0]

/-- The generator list is pairwise commuting and each generator is a Hermitian Pauli. -/
example : CommutingHermitianPaulis gsZ0 := by
  constructor
  · intro h hh
    have h' : h = pauliZ0 := by simpa [gsZ0] using hh
    subst h'
    simp [IsHermitianPauli, pauliZ0]
  · intro u hu v hv
    have hu' : u = pauliZ0 := by simpa [gsZ0] using hu
    have hv' : v = pauliZ0 := by simpa [gsZ0] using hv
    subst hu'
    subst hv'
    rfl

/-- The averaged projector is indeed an orthogonal projector (self-adjoint and idempotent). -/
example : Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector (stabilizerProjector gsZ0) := by
  refine projectorAux_isOrthogonalProjector gsZ0 ?_
  constructor
  · intro h hh
    have h' : h = pauliZ0 := by simpa [gsZ0] using hh
    subst h'
    simp [IsHermitianPauli, pauliZ0]
  · intro u hu v hv
    have hu' : u = pauliZ0 := by simpa [gsZ0] using hu
    have hv' : v = pauliZ0 := by simpa [gsZ0] using hv
    subst hu'
    subst hv'
    rfl

#print axioms projectorAux_isOrthogonalProjector
#print axioms projectorAux_mulVec_iff
#print axioms stabilizerProjector_mem_codeSpace

/-- For a consistent tableau, the image of the averaged projector is exactly the tableau's
code space. -/
example (n m : ℕ) (t : Tableau n m) (ht : ConsistentTableau t) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ψ ∈ codeSpace t ↔ stabilizerProjector (tableauGenerators t) *ᵥ ψ = ψ :=
  stabilizerProjector_mem_codeSpace t ht ψ

/-- With `-I` as a generator the averaged projector is zero (the `-I` exclusion). -/
example : stabilizerProjector [(⟨fun _ => Pauli1.I, 2⟩ : PauliElem 1)] = 0 :=
  projectorAux_eq_zero_of_minusI _ (by simp)

#print axioms projectorAux_eq_zero_of_minusI

/-! ## Classical feedback -/

/-- The canonical `Z`-type tableau on two qubits (`Z_0` and `Z_1`). -/
def tTwoZ : Tableau 2 2 := zeroTableau 2

/-- The measured Pauli: `X` acting on qubit 0. -/
def pX0 : PauliElem 2 := ⟨fun k => if k = 0 then Pauli1.X else Pauli1.I, 0⟩

/-- After measuring `X_0` (anticommuting with row 0 and commuting with row 1), the `+1`
branch state lies in the code space of the tableau with row 0 replaced by `X_0`. -/
example :
    Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ProjectiveBranch (pauliBranchProjector pX0 true) true (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2))
      ∈ codeSpace (feedbackTableau tTwoZ 0 pX0 true) := by
  refine mem_feedback_codeSpace_true tTwoZ (Qatlib.Foundations.PureStateMath.Ket (ZeroStr 2)) ?_ 0 pX0 (by
    simp [IsHermitianPauli, pX0]) ?_
  · apply (mem_zero_code_iff 2 _).mpr
    exact ⟨1, (one_smul ℂ _).symm⟩
  · intro c hc
    have hcomm : op (tTwoZ c).decode * op pX0 = op pX0 * op (tTwoZ c).decode := by
      fin_cases c
      · exact absurd rfl hc
      · apply (op_commute_iff _ _).mpr
        unfold pauliCommute symplecticForm symplecticX symplecticZ
        decide
    exact hcomm

#print axioms mem_feedback_codeSpace_true
#print axioms mem_feedback_codeSpace_false

/-! ## Quadratic-phase affine amplitudes and physical states share the same carrier -/

/-- The boolean-cube amplitude function and the physical state read back into each other. -/
example (f : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 2 → ℂ) : amplitudeFn (stateOfFn f) = f := amplitudeFn_stateOfFn f

/-- A physical state is unchanged by the boolean-cube read-back followed by materialization. -/
example (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 2)) : stateOfFn (amplitudeFn ψ) = ψ := stateOfFn_amplitudeFn ψ

/-- A global phase only multiplies the amplitudes by a scalar. -/
example (lam : ℂ) (f : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 2 → ℂ) :
    stateOfFn (fun x => lam * f x) = lam • stateOfFn f := stateOfFn_smul lam f

#print axioms amplitudeFn_stateOfFn
#print axioms stateOfFn_amplitudeFn
#print axioms stateOfFn_smul


end Tests.CliffordTableauConstructionRegression

end QatlibTests.CliffordCompletionCoreRegression
