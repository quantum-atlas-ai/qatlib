/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
public import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
public import Qatlib.Concepts.WalkSearch.TwoLevelLower
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Foundations.PureStateMath.Tensor
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Concepts.WalkSearch.FrameSpectral.WalkAccessConstruction
public import Qatlib.Concepts.WalkSearch.FrameSpectral.WalkAccessConstructionCircuitLemmas
public import Qatlib.Concepts.WalkSearch.FrameSpectral.WalkAccessConstructionKernel
public import Qatlib.Concepts.WalkSearch.FrameSpectral.WalkAccessConstructionObstruction
public import Qatlib.Concepts.WalkSearch.FrameSpectral.WalkAccessConstructionPaidWords

@[expose] public section

open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.WalkSearch.TwoLevelLower
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QatlibTests.PaidSzegedyWalkCoreRegression
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.WalkSearch.FrameSpectral

/-! Strict consumer for the paid walk access construction.

The consumer exercises the *paid* setup word of the explicit finite rational lazy
kernel on concrete vertex records: the paid CNOT block acts on the real vertex
record by the recorded fold, the paid setup word realises the `√P`-weighted row
basis state of the vertex, and the announced elementary-gate ledger of the three
paid words holds.  A degenerate instance checks the failure branch: on a
zero-width record the paid check word is *not* a legal gate word.  Import wiring
is not mathematical completion evidence. -/

set_option autoImplicit false

namespace PaidSzegedyWalkRegression

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.WalkSearch.MnrsAmplify
/-- The paid block of the explicit kernel acts on the real vertex record by the
recorded fold, and the paid words carry the announced ledger. -/
theorem paid_walk_access_regression :
    ∀ (m : ℕ) (x : Qatlib.Foundations.PureStateMath.Reg m),
      Qatlib.Foundations.QueryWordCore.Circuit.Run 1 ((highCnotPairs m).map
          (fun p => Step.gate (Qatlib.Concepts.GateVocabulary.LocalReflectionGates.cnotGate (m + m) p.1 p.2))) (Qatlib.Foundations.PureStateMath.Ket (regPad (m + m) m x))
        = Qatlib.Foundations.PureStateMath.Ket (cnotFold (highCnotPairs m) (regPad (m + m) m x)) ∧
        ((lazySetupWord m).length = (highCnotPairs m).length + 1 ∧
          (lazyUpdateWord m).length = (highCnotPairs m).length ∧
            (lazyCheckWord m).length = 1) := by
  intro m x
  have hblock : Qatlib.Foundations.QueryWordCore.Circuit.Run 1 ((highCnotPairs m).map
        (fun p => Step.gate (Qatlib.Concepts.GateVocabulary.LocalReflectionGates.cnotGate (m + m) p.1 p.2))) (Qatlib.Foundations.PureStateMath.Ket (regPad (m + m) m x))
      = Qatlib.Foundations.PureStateMath.Ket (cnotFold (highCnotPairs m) (regPad (m + m) m x)) := by
    refine run_cnot_block _ _ ?_
    intro p hp
    obtain ⟨i, h1, h2⟩ := (mem_highCnotPairs p).mp hp
    exact Fin.ne_of_val_ne (by omega)
  exact ⟨hblock, lazy_word_lengths m⟩

/-- The CNOT pairs of the paid block are pairwise distinct in both the control
and the target wire, so the recorded fold is well defined. -/
theorem paid_block_well_formed (m : ℕ) :
    (highCnotPairs m).Nodup ∧ ((highCnotPairs m).map Prod.snd).Nodup ∧
      ∀ p ∈ highCnotPairs m, p.1.val < m + m ∧ p.2.val < m + m ∧ p.1.val ≠ p.2.val := by
  refine ⟨highCnotPairs_nodup m, highCnotPairs_targets_nodup m, ?_⟩
  intro p hp
  have hb := highCnotPairs_bound hp
  exact ⟨hb.1, hb.2.1, hb.2.2⟩

/-- **The paid setup word realises the `√P`-weighted row basis state of the
vertex.**  This is the substantive consumer of the construction: the paid word
runs on the real vertex record and its output is exactly the row basis
state of the explicit kernel. -/
theorem paid_setup_regression (m : ℕ) (hm : 1 ≤ m) (x : Qatlib.Foundations.PureStateMath.Reg m) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun (m + m) (lazySetupWord m) (Qatlib.Foundations.PureStateMath.Ket (regPad (m + m) m x))
      = some (rowBasisRecordState (lazyMatchingKernel m) m (m + m) (fun y => y) x) := by
  exact setup_run hm x

/-- The row basis state of the explicit kernel is the `√P`-weighted
superposition of the two row-support records of the vertex. -/
theorem row_basis_state_regression (m : ℕ) (hm : 1 ≤ m) (x : Qatlib.Foundations.PureStateMath.Reg m) :
    rowBasisRecordState (lazyMatchingKernel m) m (m + m) (fun y => y) x
      = ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (regCat x (lazyRowBasis x false)) +
        ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) • Qatlib.Foundations.PureStateMath.Ket (regCat x (lazyRowBasis x true)) := by
  exact rowBasisRecordState_lazy hm x

/-- The paid setup word is a legal gate word on the `m + m` wire layout, and
the degenerate zero-width instance is *not*: its check word would copy a wire
onto itself. -/
theorem setup_legal_regression (m : ℕ) (hm : 1 ≤ m) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal (m + m) (lazySetupWord m) = true ∧
      Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal (m + m) (lazyUpdateWord m) = true ∧
        Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal (m + m) (lazyCheckWord m) = true ∧
          Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal (0 + 0) (lazyCheckWord 0) = false := by
  exact ⟨lazySetupWord_legal hm, lazyUpdateWord_legal hm, lazyCheckWord_legal hm, by
    simp [lazyCheckWord, Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal, Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeLegal]⟩

/-- **The paid update word computes the neighbour row map of the encoded
vertex-and-index records.**  The paid word runs on the real encoded record and
its output is exactly the encoded neighbour at the chosen support index. -/
theorem paid_update_regression (m : ℕ) (hm : 1 ≤ m) (x : Qatlib.Foundations.PureStateMath.Reg m) (j : ℕ) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun (m + m) (lazyUpdateWord m)
        (Qatlib.Foundations.PureStateMath.Ket (regPad (m + m) (m + m) (regCat x (lazyMatchingIndexNat j))))
      = some (Qatlib.Foundations.PureStateMath.Ket (regPad (m + m) (m + m) (regCat x (lazyMatchingNeighbourNat x j)))) :=
  update_run hm x j

/-- **The paid check word computes the marked predicate of the explicit
instance.**  The paid word reads the vertex's distinguished wire into the flag
wire, and the marked set of the explicit instance is exactly the set of vertices
whose distinguished wire is set. -/
theorem paid_check_regression (m : ℕ) (hm : 1 ≤ m) (x : Qatlib.Foundations.PureStateMath.Reg m) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun (m + m) (lazyCheckWord m)
        (Qatlib.Foundations.PureStateMath.Ket (regPad (m + m) (m + 1) (regCat x (fun _ => false))))
      = some (Qatlib.Foundations.PureStateMath.Ket (regPad (m + m) (m + 1)
        (regCat x (fun _ => decide (x ∈ lazyMarkedSet m hm))))) :=
  check_run hm x

/-- **The paid effective setup/update/check account holds for the explicit finite
rational lazy kernel.**  This is the account-level consumer: every obligation of
the account is discharged on the explicit family, so the paid setup word
realises the `√P`-weighted row basis state, the paid update word computes the
neighbour row map, the paid check word computes the marked predicate, and the
announced ledgers hold. -/
theorem paid_suc_account_regression (m : ℕ) (hm : 1 ≤ m) :
    HasPaidWalkAccess (P := lazyMatchingKernel m) (S := lazyMarkedSet m hm)
      (a := m) (w := m + m) (enc := fun x => x)
      (support := lazySupport) (idx := lazyMatchingIndexNat) (nbr := lazyMatchingNeighbourNat)
      (setupWord := lazySetupWord m) (updateWord := lazyUpdateWord m)
      (checkWord := lazyCheckWord m) (C := fun _ => (lazySetupWord m).length) :=
  hasPaidWalkAccess_lazy hm

/-- Simultaneous anchored and row-preserving access forces a constant `√P`
profile. This necessary condition gives neither a converse nor a per-`K`
detection bound, and does not exclude every anchored row-preserving access. -/
theorem anchor_constant_profile_regression {I : Type} [Fintype I] [DecidableEq I]
    (P : I → I → ℝ) (j : I) (U : Matrix (I × I) (I × I) ℂ)
    (hanchor : ∀ i : I, U *ᵥ Qatlib.Foundations.PureStateMath.TensorState (Qatlib.Foundations.PureStateMath.Ket i) (Qatlib.Foundations.PureStateMath.Ket j) = Qatlib.Concepts.WalkSearch.TwoLevelLower.SzegedyIsometry P *ᵥ Qatlib.Foundations.PureStateMath.Ket i)
    (hU : RowPreservingAccess U) :
    ∃ π : I → ℝ, ∀ i y, Real.sqrt (P i y) = π y :=
  anchoredRowPreserving_constantSqrtProfile P j U hanchor hU

end PaidSzegedyWalkRegression

end QatlibTests.PaidSzegedyWalkCoreRegression
