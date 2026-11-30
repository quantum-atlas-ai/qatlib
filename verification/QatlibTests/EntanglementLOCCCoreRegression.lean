/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
public import Qatlib.Concepts.QuantumEntropy.EntropyCalculus
public import Qatlib.Concepts.UnbiasedBases.ThreeBasis.EntanglementEntropy
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC

@[expose] public section

open Qatlib.Concepts.UnbiasedBases.ThreeBasis
open Qatlib.Foundations.PureStateMath.Reflection

namespace QatlibTests.EntanglementLOCCCoreRegression
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Concepts.QuantumEntropy.EntropyCalculus
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.HasPrepare
open Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC
open Qatlib.Concepts.Entanglement.Separability.EntanglementLOCCDefs
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Concepts.QueryComplexity.DegreeMethod.HasDiscard

/-! Strict consumer of the entanglement construction package.

This module exercises the *actual* statements of the construction: the Schmidt
spectrum of a normalized bipartite pure state, the identity between the
von Neumann entropy of the actual reduced density operator and the Shannon
entropy of that spectrum, the Born-mass weighted average entropy bound of a
Schmidt-diagonal local instrument, the finite Schmidt-diagonal LOCC tree
induction, the Schmidt-basis measurement consumer and the execution ledger.

Import wiring alone is not evidence: every clause below is proved here from the
construction module and checked against the axiom whitelist. -/
set_option autoImplicit false

noncomputable section

namespace Tests.EntanglementLOCCRegression

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Entanglement.Separability
open scoped BigOperators ComplexOrder

variable {D E n : ℕ}

/-- **Built part.**  The pure-state entanglement entropy defined through the
reduced density operator; the Born-mass weighted average entropy bound of a
Schmidt-diagonal local instrument, with zero-mass branches contributing
nothing; the finite Schmidt-diagonal LOCC tree induction; the Schmidt-basis
measurement consumer, which is strict on the Bell state; and the execution
ledger convention. -/
def SchmidtSpectrumAndMeasurement (D E n : ℕ) : Prop :=
  (∀ (ψ : Qatlib.Foundations.PureStateMath.QState (Fin D × Fin E)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ),
      (∀ j, 0 ≤ schmidtSpectrum ψ hψ j) ∧
      (∑ j, schmidtSpectrum ψ hψ j) = 1 ∧
      Qatlib.Concepts.UnbiasedBases.ThreeBasis.entropy ψ hψ = schmidtEntropy ψ hψ) ∧
  (∀ (ψ : Qatlib.Foundations.PureStateMath.QState (Fin D × Fin E)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (I : DiagonalInstrument D n),
      (∀ i, 0 ≤ branchMass I (schmidtSpectrum ψ hψ) i) ∧
      (∑ i, branchMass I (schmidtSpectrum ψ hψ) i) = 1 ∧
      (∑ i, branchMass I (schmidtSpectrum ψ hψ) i *
          (∑ j, Real.negMulLog (branchSpectrum I (schmidtSpectrum ψ hψ) i j)))
        ≤ Qatlib.Concepts.UnbiasedBases.ThreeBasis.entropy ψ hψ) ∧
  (∀ (ψ : Qatlib.Foundations.PureStateMath.QState (Fin D × Fin E)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (I : DiagonalInstrument D n) (i : Fin n),
      Qatlib.Foundations.PureStateMath.PartialTrace (Qatlib.Foundations.PureStateMath.Reflection.outerProduct (schmidtBranch ψ hψ I i))
        = Matrix.diagonal (fun j => ((I.entry i j ^ 2 * schmidtSpectrum ψ hψ j : ℝ) : ℂ))) ∧
  (∀ (T : DiagonalLoccTree D) (spec : Fin D → ℝ),
      (∀ j, 0 ≤ spec j) → (∑ j, spec j) = 1 →
        treeAverageEntropy T spec ≤ ∑ j, Real.negMulLog (spec j)) ∧
  (∀ (ψ : Qatlib.Foundations.PureStateMath.QState (Fin D × Fin E)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ),
      0 < Qatlib.Concepts.UnbiasedBases.ThreeBasis.entropy ψ hψ →
        (∑ i, branchMass (schmidtBasisInstrument D) (schmidtSpectrum ψ hψ) i *
            (∑ j, Real.negMulLog
              (branchSpectrum (schmidtBasisInstrument D) (schmidtSpectrum ψ hψ) i j)))
          < Qatlib.Concepts.UnbiasedBases.ThreeBasis.entropy ψ hψ) ∧
  (∀ (s : Bool × Bool),
      (∑ i, branchMass (schmidtBasisInstrument 2)
          (schmidtSpectrum (Qatlib.Concepts.FiniteLocc.LOCCProgram.bell s) (Qatlib.Concepts.UnbiasedBases.ThreeBasis.bell_normalized s)) i *
          (∑ j, Real.negMulLog (branchSpectrum (schmidtBasisInstrument 2)
            (schmidtSpectrum (Qatlib.Concepts.FiniteLocc.LOCCProgram.bell s)
              (Qatlib.Concepts.UnbiasedBases.ThreeBasis.bell_normalized s)) i j)))
        < Qatlib.Concepts.UnbiasedBases.ThreeBasis.entropy (Qatlib.Concepts.FiniteLocc.LOCCProgram.bell s)
            (Qatlib.Concepts.UnbiasedBases.ThreeBasis.bell_normalized s)) ∧
  (diagonalRoundLedger D E n).outcomes = n ∧
  (diagonalRoundLedger D E n).outcomeBits = Nat.ceil (Real.log ((n : ℝ)) / Real.log 2) ∧
  (diagonalRoundLedger D E n).peakQubits = D ∧
  (diagonalRoundLedger D E n).bitTime = D * E ∧
  (∀ (c s : ℝ) (k l : Fin D) (dir : Fin 2) (j : Fin D),
      rotationWeight c s k l dir j = Complex.normSq (rotationVector c s k l dir j)) ∧
  (∀ (c s : ℝ) (k l : Fin D) (dir : Fin 2),
      k ≠ l → c ^ 2 + s ^ 2 = 1 →
      (∑ j, rotationWeight c s k l dir j) = 1 ∧
      (rotationProjector c s k l dir).conjTranspose = rotationProjector c s k l dir) ∧
  (∀ (ψ : Qatlib.Foundations.PureStateMath.QState (Fin D × Fin E)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (c s : ℝ) (k l : Fin D) (dir : Fin 2),
      k ≠ l → c ^ 2 + s ^ 2 = 1 →
      (∑ i, ‖rotationBranchState ψ hψ c s k l dir i‖ ^ 2)
        = rotationBranchMass (schmidtSpectrum ψ hψ) c s k l dir ∧
      rotationBranchMass (schmidtSpectrum ψ hψ) c s k l dir
        = (if dir.val = 0 then c ^ 2 * schmidtSpectrum ψ hψ k + s ^ 2 * schmidtSpectrum ψ hψ l
            else s ^ 2 * schmidtSpectrum ψ hψ k + c ^ 2 * schmidtSpectrum ψ hψ l)) ∧
  (∀ (ψ : Qatlib.Foundations.PureStateMath.QState (Fin D × Fin E)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (V : Matrix (Fin E) (Fin E) ℂ),
      V ∈ Matrix.unitaryGroup (Fin E) ℂ →
      (hψ' : Qatlib.Foundations.PureStateMath.Normalized (Qatlib.Foundations.PureStateMath.ApplyGate (TensorGate (1 : Matrix (Fin D) (Fin D) ℂ) V) ψ)) →
      schmidtSpectrum (Qatlib.Foundations.PureStateMath.ApplyGate (TensorGate (1 : Matrix (Fin D) (Fin D) ℂ) V) ψ) hψ'
        = schmidtSpectrum ψ hψ)

example : SchmidtSpectrumAndMeasurement D E n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ
    exact ⟨schmidtSpectrum_nonneg ψ hψ, schmidtSpectrum_sum_eq_one ψ hψ,
      entropy_eq_schmidtEntropy ψ hψ⟩
  · intro ψ hψ I
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact branchMass_nonneg I (schmidtSpectrum ψ hψ) (schmidtSpectrum_nonneg ψ hψ) i
    · exact branchMass_sum_eq_one I (schmidtSpectrum ψ hψ) (schmidtSpectrum_sum_eq_one ψ hψ)
    · exact diagonalInstrument_average_entropy_le_state ψ hψ I
  · intro ψ hψ I i
    exact branch_partialTrace ψ hψ I i
  · intro T spec hspec hsum
    exact treeAverageEntropy_le T spec hspec hsum
  · intro ψ hψ hpos
    exact schmidtBasis_strict ψ hψ hpos
  · intro s
    exact bell_schmidtBasis_strict s
  · rfl
  · rfl
  · rfl
  · rfl
  · intro c s k l dir j
    exact rotationWeight_eq c s k l dir j
  · intro c s k l dir hkl hrot
    exact ⟨rotationWeight_sum_eq_one c s k l dir hkl hrot,
      rotationProjector_conjTranspose c s k l dir⟩
  · intro ψ hψ c s k l dir hkl hrot
    exact ⟨rotationBranchMass_eq ψ hψ c s k l dir hkl hrot,
      rotationBranchMass_tTransform (schmidtSpectrum ψ hψ) c s k l dir hkl⟩
  · intro ψ hψ V hV hψ'
    exact schmidtSpectrum_apply_tensorRight ψ hψ V hV hψ'

/-! ### The `T`-transform filter: the constructed pure-to-pure conversion

The second part of the package realizes the classical `T`-transform of a Schmidt
spectrum as a *two-outcome generalized measurement* on the first factor.  The
successful branch carries the transformed spectrum, its actual reduced density
operator is the diagonal operator of that spectrum, the branch occurs with the
chosen probability, and the transformation does not lower the branch entropy. -/

/-- **The `T`-transform part.**  The `T`-transform of a Schmidt spectrum is
realized by a two-outcome Schmidt-diagonal instrument on the first factor.

The clauses record: the input spectrum is a positive probability vector; the
realizing filter is admissible in every coordinate; the branch probability `p`
and the mixing parameter `θ` are in range; the transform preserves the total
mass and keeps the spectrum nonnegative; the transform does not lower the
Shannon entropy; the whole conversion criterion holds for *every* bipartite
pure state with that Schmidt spectrum; and the round is recorded in the
standard Schmidt-diagonal execution ledger. -/
def SchmidtDiagonalFilterRound (D E : ℕ) (spec : Fin D → ℝ) (p θ : ℝ) (k l : Fin D) : Prop :=
  (∀ j, 0 < spec j) ∧
  (∑ j, spec j) = 1 ∧
  (∀ j, 0 ≤ tTransformFilter spec p θ k l j) ∧
  (∀ j, tTransformFilter spec p θ k l j ≤ 1) ∧
  (0 < p) ∧
  (0 ≤ θ) ∧ (θ ≤ 1) ∧
  (∑ j, tTransformSpectrum spec θ k l j) = (∑ j, spec j) ∧
  (∀ j, 0 ≤ tTransformSpectrum spec θ k l j) ∧
  (∑ j, Real.negMulLog (tTransformSpectrum spec θ k l j))
    ≥ (∑ j, Real.negMulLog (spec j)) ∧
  TTransformCriterion D E spec p θ k l ∧
  (diagonalRoundLedger D E 2).outcomes = 2 ∧
  (diagonalRoundLedger D E 2).outcomeBits = outcomeCostBits 2 ∧
  (diagonalRoundLedger D E 2).peakQubits = D ∧
  (diagonalRoundLedger D E 2).bitTime = D * E

/-- A concrete non-trivial spectrum `(1/4, 3/4)`. -/
noncomputable def specT : Fin 2 → ℝ := fun j => if j.val = 0 then (1/4 : ℝ) else 3/4

/-- **The `T`-transform part, at a concrete non-trivial instance.**  The
spectrum `(1/4, 3/4)` is mixed by the `T`-transform with parameter `1/2` into the
uniform spectrum `(1/2, 1/2)`, which is *more* entangled; the realizing filter
has entries `(1, 1/3)`, so the successful branch carries mass `1/2`. -/
example : SchmidtDiagonalFilterRound 2 2 specT (1/2) (1/2) 0 1 := by
  have hpos : ∀ j, 0 < specT j := by
    intro j
    fin_cases j <;> norm_num [specT]
  have hsum : (∑ j, specT j) = 1 := by
    norm_num [specT, Fin.sum_univ_two]
  have hfilter : ∀ j, tTransformFilter specT (1/2) (1/2) 0 1 j ≤ 1 := by
    intro j
    fin_cases j <;> norm_num [tTransformFilter, tTransformSpectrum, specT]
  have hfilter0 : ∀ j, 0 ≤ tTransformFilter specT (1/2) (1/2) 0 1 j := by
    intro j
    fin_cases j <;> norm_num [tTransformFilter, tTransformSpectrum, specT]
  refine ⟨hpos, hsum, hfilter0, hfilter, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · exact tTransformSpectrum_sum_eq_spec specT (1/2) 0 1
  · intro j
    fin_cases j <;> norm_num [tTransformSpectrum, specT]
  · exact tTransformSpectrum_entropy_ge specT (1/2) 0 1
      (fun j => le_of_lt (hpos j)) (by norm_num) (by norm_num)
  · exact tTransformCriterion 2 2 specT (1/2) (1/2) 0 1 hfilter hfilter0 hpos
      (by norm_num) hsum (by norm_num) (by norm_num)
  · rfl
  · rfl
  · rfl
  · rfl

/-- The numeric content of that instance, checked directly. -/
example : tTransformSpectrum specT (1/2) 0 1 0 = (1/2 : ℝ)
    ∧ tTransformSpectrum specT (1/2) 0 1 1 = (1/2 : ℝ)
    ∧ tTransformFilter specT (1/2) (1/2) 0 1 0 = 1
    ∧ tTransformFilter specT (1/2) (1/2) 0 1 1 = 1/3 := by
  norm_num [tTransformSpectrum, tTransformFilter, specT]

/-- **The `T`-transform part, in full generality.**  For *any* spectrum, branch
probability and mixing parameter whose realizing filter is admissible, the whole
construction holds: the transform preserves the mass, keeps the spectrum
nonnegative, does not lower the entropy, and the conversion criterion is
realized for every bipartite pure state with that spectrum. -/
example (D E : ℕ) (spec : Fin D → ℝ) (p θ : ℝ) (k l : Fin D)
    (hfilter : ∀ j, tTransformFilter spec p θ k l j ≤ 1)
    (hfilter0 : ∀ j, 0 ≤ tTransformFilter spec p θ k l j)
    (hpos : ∀ j, 0 < spec j) (hp : 0 < p) (hsum : (∑ j, spec j) = 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    SchmidtDiagonalFilterRound D E spec p θ k l := by
  refine ⟨hpos, hsum, hfilter0, hfilter, hp, hθ0, hθ1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tTransformSpectrum_sum_eq_spec spec θ k l
  · exact tTransformSpectrum_nonneg spec θ k l (fun j => le_of_lt (hpos j)) hθ0 hθ1
  · exact tTransformSpectrum_entropy_ge spec θ k l (fun j => le_of_lt (hpos j)) hθ0 hθ1
  · exact tTransformCriterion D E spec p θ k l hfilter hfilter0 hpos hp hsum hθ0 hθ1
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.schmidtSpectrum_nonneg
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.schmidtSpectrum_sum_eq_one
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.entropy_eq_schmidtEntropy
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.branch_partialTrace
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.negMulLog_jensen
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.diagonalInstrument_average_entropy_le
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.diagonalInstrument_average_entropy_le_state
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.treeAverageEntropy_le
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.schmidtBasis_branch_entropy_zero
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.schmidtBasis_average_entropy_zero
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.schmidtBasis_strict
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.bell_schmidtBasis_strict
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.branchExecution_entropy
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.rotationWeight_eq
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.rotationWeight_sum_eq_one
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.rotationProjector_conjTranspose
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.rotationBranchMass_eq
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.rotationBranchMass_tTransform
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.tTransformSpectrum_sum_eq_spec
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.tTransformSpectrum_nonneg
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.tTransformInstrument_entry_zero
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.tTransform_branchMass
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.tTransform_branchSpectrum
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.tTransform_branch_partialTrace
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.tTransform_branch_entropy
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.tTransformSpectrum_entropy_ge
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.branchMass_eq_norm
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.tTransform_branchProbability
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.tTransform_average_entropy_le
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.tTransformCriterion
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.hermitian_eigenvalues_congr
#print axioms Qatlib.Concepts.Entanglement.Separability.EntanglementLOCC.schmidtSpectrum_apply_tensorRight

end Tests.EntanglementLOCCRegression

end

end QatlibTests.EntanglementLOCCCoreRegression
