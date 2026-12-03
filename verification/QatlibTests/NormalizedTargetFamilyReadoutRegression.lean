module

import Qatlib.Concepts.KrausCompile.BinaryTree.KrausWorkspaceReadout
import Qatlib.Concepts.DensityImagFlow.ProjectiveMaps.NormalizedTargetPrecision

set_option autoImplicit false

namespace QatlibTests.NormalizedTargetFamilyReadoutRegression

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.KrausCompile.BinaryTree
open Qatlib.Concepts.DensityImagFlow.ProjectiveMaps
open scoped BigOperators ComplexOrder

/-- A measured single-call workspace executes the coarse flags of the
supplied Kraus instrument. Its accepted effect and its error to a
linear-transform target are computed on the same joint application. -/
theorem one_call_coarse_flag_normalized_target
    {L : Type} [Fintype L] {d m r : ℕ} (index : Fin m ≃ L)
    (K : L → Operator d) (hK : (∑ l : L, (K l)ᴴ * K l) = 1)
    (flag : L → Bool) (seed : Fin m) (F : Operator d)
    (X Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hX1 : Matrix.trace X = 1)
    (hY1 : Matrix.trace Y = 1)
    (η ε : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η)
    (himpl : Matrix.traceNorm
      (ChannelAmplification (((Instrument.ofKraus K hK).coarsen flag).branch true) r Y -
        ChannelAmplification (conjBranch F) r Y) ≤ ε) :
    let word : List (AdjointStep (Fin m × Fin d)) := [.forward]
    let hWord : WellFormedAdjointCircuit word := by simp [word]
    ∃ (U : Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (Fin m × Fin d) ℂ),
      let I := (compiledReadout U hU word hWord seed).coarsen (flag ∘ index)
      let A := ChannelAmplification (I.branch true) r X
      let B := ChannelAmplification (conjBranch F) r Y
      let p := (Matrix.trace A).re
      let q := (Matrix.trace B).re
      let E : Operator d := ∑ l ∈ Finset.univ.filter (fun l => flag l = true), (K l)ᴴ * K l
      adjointQueryCount word = 1 ∧ adjointGateCount word = 0 ∧
        (∀ b : Bool, I.branch b = ((Instrument.ofKraus K hK).coarsen flag).branch b) ∧
        Matrix.trace A = ∑ a : Fin r, Matrix.trace (E * Matrix.of (fun (i j : Fin d) => X (a, i) (a, j))) ∧
        p ≤ 1 ∧ |p - q| ≤ η / 2 + ε ∧
        (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ η / 2 + ε) ∧
        (η / 2 + ε < q → q - (η / 2 + ε) ≤ p ∧ 0 < p ∧
          Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 ≤
            (η / 2 + ε) / max p q) := by
  intro word hWord
  obtain ⟨U, hU, hQueries, hGates, hFlags⟩ :=
    complete_kraus_has_one_call_readout index K hK seed flag
  refine ⟨U, hU, hQueries, hGates, hFlags, ?_, ?_⟩
  · rw [hFlags true]
    exact coarsened_kraus_reference_trace K hK flag true X
  · let I := (compiledReadout U hU word hWord seed).coarsen (flag ∘ index)
    have htrace : (Matrix.trace X).re = (Matrix.trace Y).re := by rw [hX1, hY1]
    have hError : Matrix.traceNorm (ChannelAmplification (I.branch true) r Y -
        ChannelAmplification (conjBranch F) r Y) ≤ ε := by
      dsimp only [I]
      rw [hFlags true]
      exact himpl
    have h := normalized_target_precision (I.branch true) (conjBranch F) (I.cp true)
      (I.tni true) (completelyPositive_conjBranch F) X Y hX hY htrace η ε hprep hError
    simpa only [hX1, Complex.one_re] using h

end QatlibTests.NormalizedTargetFamilyReadoutRegression
