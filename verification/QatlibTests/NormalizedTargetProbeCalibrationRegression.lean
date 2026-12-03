module

import Qatlib.Concepts.DensityImagFlow.ProjectiveMaps.WeightedChoiCalibration
import Qatlib.Concepts.KrausCompile.BinaryTree.KrausWorkspaceReadout

set_option autoImplicit false

namespace QatlibTests.NormalizedTargetProbeCalibrationRegression

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.DensityImagFlow.ProjectiveMaps
open Qatlib.Concepts.KrausCompile.BinaryTree
open scoped ComplexOrder

/-- Equality on one weighted Choi probe for each calibrated flag transports
both raw branches to every reference and supplies the target precision bound. -/
theorem coarse_readout_probe_calibrates_target_precision {d m r : ℕ}
    (U : Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m × Fin d) ℂ) (a : Fin m)
    (flag : Fin m → Bool) (ideal : Instrument Bool d d)
    (w : Fin d → ℂ) (hw : ∀ i, w i ≠ 0) (K : Operator d)
    (X Y : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrace : (Matrix.trace X).re = (Matrix.trace Y).re)
    (η ε : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) :
    let J := (readoutInstrument U hU a).coarsen flag
    let W := weightedChoiProbe w
    let A := ChannelAmplification (J.branch true) r X
    let B := ChannelAmplification (conjBranch K) r Y
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    (∀ o, ChannelAmplification (J.branch o) d W = ChannelAmplification (ideal.branch o) d W) →
    Matrix.traceNorm (ChannelAmplification (ideal.branch true) r Y - B) ≤ ε →
    (∀ o, ChannelAmplification (J.branch o) r X = ChannelAmplification (ideal.branch o) r X) ∧
    |p - q| ≤ η / 2 + ε ∧
    (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ η / 2 + ε) ∧
    (η / 2 + ε < q →
      q - (η / 2 + ε) ≤ p ∧ 0 < p ∧
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2 ≤
          (η / 2 + ε) / max p q) := by
  intro J W A B p q hProbe hError
  have hFlag (o : Bool) : J.branch o = ideal.branch o :=
    eq_branch_of_weighted_choi_probe (J.branch o) (ideal.branch o) w hw (hProbe o)
  have hImpl : Matrix.traceNorm (ChannelAmplification (J.branch true) r Y - B) ≤ ε := by
    rw [hFlag true]
    exact hError
  have h := normalized_target_precision (J.branch true) (conjBranch K) (J.cp true) (J.tni true)
    (completelyPositive_conjBranch K) X Y hX hY htrace η ε hprep hImpl
  exact ⟨fun o => congrArg (fun T => ChannelAmplification T r X) (hFlag o), h.2⟩

end QatlibTests.NormalizedTargetProbeCalibrationRegression
