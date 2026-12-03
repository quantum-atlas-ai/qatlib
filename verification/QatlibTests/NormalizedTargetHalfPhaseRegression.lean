module

import Qatlib.Concepts.FrameEncoding.SharedAncilla.PolarWorkspaceAlignment

set_option autoImplicit false

namespace QatlibTests.NormalizedTargetHalfPhaseRegression

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.FrameEncoding.SharedAncilla

/-- At weak singular value one half, a negative phase recovers the target
accepting branch and returns the initialized workspace to its clean subspace. -/
theorem half_phase_clean_readout {n m : ℕ}
    (U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ) (a : Fin m)
    (P Q V : Operator n) (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hSum : P + Q = 1) (hV : Vᴴ * V = 1)
    (hK : readoutKraus U a a = V * polarSectorWeights P Q 1 ((1 / 2 : ℝ) : ℂ)) :
    let E := encodingFiber (I := Fin n) a
    let W := polarThreePassWord U (E * Eᴴ) (-1) (-1)
    let hW := polar_three_pass_word_unitary E (encodingFiber_isIsometry a)
      U hU (-1) (-1) polar_half_phase_certificate.1 polar_half_phase_certificate.1
    let R := polarRightCorrection P Q (1 / 2) (-1)
    let S := ((readoutInstrument W hW a).branch a).comp (conjBranch R)
    S = conjBranch V ∧ (W * E) * R = E * V := by
  exact (polar_readout_alignment U hU a P Q V hP hQ hPP hQQ hPQ hQP hSum hV
    (1 / 2) (-1) polar_half_phase_certificate.1 polar_half_phase_certificate.2 hK).2

end QatlibTests.NormalizedTargetHalfPhaseRegression
