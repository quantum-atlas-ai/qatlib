/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
public import Qatlib.Papers.Connectivity14.MainResults.TwoLevel
public import Qatlib.Papers.StateTransfer03.MainResults.Source.EngineeredChain
import Mathlib.Tactic

/-!
# Normalization of the weighted Feynman clock

[MolteniObs24], Appendix A.1, Eqs. (A1)–(A8), inserts the full ladder
coefficient on each edge, whereas the displayed spin generator Jx has half
that coefficient. A single identity gate already distinguishes the two
clocks. We order the two coordinates as final, initial and use negative
time in the library evolution for the source convention exp(+itH).
-/

public section

namespace Qatlib.Papers.MolteniObs24

open Qatlib.Foundations.PureStateMath Qatlib.Papers.Connectivity14.MainResults
open Qatlib.Papers.StateTransfer03.MainResults.Source
open Qatlib.Concepts.ChannelTheory.Stinespring
open scoped Matrix

/-- For a k-gate clock the printed j-th coefficient is that of the engineered
chain at scale two. The spin-Jx normalization has scale one. -/
theorem clock_edge_factor (k : ℕ) (edge : Fin k) :
    let j := edge.val + 1
    Real.sqrt ((j : ℝ) * ((k : ℝ) + 1 - j)) =
      2 * engineeredCoupling (k+1) 1 j := by
  dsimp only
  push_cast
  unfold engineeredCoupling
  push_cast
  ring

/-- For one identity gate the unscaled clock has edge one. With the positive
exponential convention of Eq. (A1), the final-coordinate probability at π is zero. -/
theorem printed_clock_misses_endpoint :
    ‖(HamiltonianEvolution (twoLevelH 0 1) (-Real.pi) *ᵥ twoKet1) 0‖ ^ 2 = 0 := by
  rw [twoLevel_transition_prob]
  simp

/-- Halving the edge gives final-coordinate amplitude i at time π in the
one-gate clock. This retains the phase when interpreting Eq. (A1) as a ket equality. -/
theorem halved_clock_endpoint_phase :
    (HamiltonianEvolution (twoLevelH 0 (1/2)) (-Real.pi) *ᵥ twoKet1) 0 = Complex.I := by
  rw [twoLevel_amplitude, show (1 / 2 : ℝ) * -Real.pi = -(Real.pi/2) by ring]
  simp

/-- For the one-qubit spin representation the Casimir is 3/4 times identity,
whereas j(j−1) at j=1/2 would be −1/4. -/
theorem spin_half_casimir :
    (1 / 4 : ℂ) • (pauliX * pauliX + pauliY * pauliY + pauliZ * pauliZ) =
      (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.smul_apply, Complex.I_mul_I]

end Qatlib.Papers.MolteniObs24
