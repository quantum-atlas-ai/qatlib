/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Qubitization19.MainResults.SourceTheorem1
public import Qatlib.Concepts.Linear.Transforms.QspSimulation.Achievability.CleanSignalSimulation

@[expose] public section

/-!
# Coherent simulation with a counted Taylor construction

Theorem 1 of arXiv:1610.06546v3 asks for both approximation and small
failure probability in the same operation. We use the counted Taylor and
scale-eight amplification construction to obtain operator error, projective
failure mass, and explicit word counts for a common amplified program.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Concepts.ReferenceError.RefTraceError (l2_norm_mulVec_fromVec_le)
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Qatlib.Papers.Qubitization19.MainResults.CoherentTaylor

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- The Taylor response, selector and attenuation each occupy one extra bit. -/
abbrev Workspace (H : Type) := Bool × (Bool × (Bool × H))

/-- There are eight times as many basis states as in the supplied encoded oracle. -/
theorem workspace_card (H : Type) [Fintype H] : Fintype.card (Workspace H) = 8 * Fintype.card H := by
  simp [Workspace, Fintype.card_prod]
  omega

private theorem failure_mass_bound {K : Type} [Fintype K] [DecidableEq K]
    (R : Matrix K I ℂ) (hR : IsIsometry R) (out : QState K) (ideal : QState I)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ‖toEuclidean_fromVec (out - R *ᵥ ideal)‖ ≤ Real.sqrt δ) :
    ProjectiveBranchMass (rangeProjector R) false out ≤ δ := by
  let P := rangeProjector R
  have hfix : P *ᵥ (R *ᵥ ideal) = R *ᵥ ideal := by
    have hRR : Rᴴ * R = 1 := hR
    change (R * Rᴴ) *ᵥ (R *ᵥ ideal) = R *ᵥ ideal
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec ideal Rᴴ R, hRR, Matrix.one_mulVec]
  have hkill : (1 - P) *ᵥ (R *ᵥ ideal) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]
  have hb : ProjectiveBranch P false out = (1 - P) *ᵥ (out - R *ᵥ ideal) := by
    change (1 - P) *ᵥ out = _
    rw [Matrix.mulVec_sub, hkill, sub_zero]
  have hnorm : ‖toEuclidean_fromVec (ProjectiveBranch P false out)‖ ≤ Real.sqrt δ := by
    rw [hb]
    calc
      _ ≤ ‖1 - P‖ * ‖toEuclidean_fromVec (out - R *ᵥ ideal)‖ := l2_norm_mulVec_fromVec_le _ _
      _ ≤ 1 * Real.sqrt δ := mul_le_mul
        (orthogonalProjector_spectralNorm_le_one
          (isOrthogonalProjector_compl (rangeProjector_isOrthogonalProjector hR)))
        h (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  change MeasureProb (ProjectiveBranch P false out) Finset.univ ≤ δ
  simp only [MeasureProb, BornProb, ← norm_toEuclidean_fromVec_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hδ)

/-- The same amplified simulation word has exact query and fixed-gate counts, compressed
operator error bounded by `3375 * ε`, and failure probability bounded by `6750 * ε`
for every normalized input. The unit of access is the supplied controlled oracle. -/
theorem counted_simulation_and_failure (A : Matrix I I ℂ) (U : Matrix H H ℂ)
    (F : Matrix H I ℂ) (t ε : ℝ) (hA : A.IsHermitian)
    (h : ProjectedUnitaryEncoding A U F F) (hε : 0 < ε) :
    ∃ (n : ℕ) (word : List (AdjointStep (Workspace H))),
      WellFormedAdjointCircuit word ∧
      adjointQueryCount word = 27 * (4 * n + 1) ∧
      adjointGateCount word = 27 * (4 * n + 6) + 79 ∧
      let R := scaleEightFrame (hamiltonianFrame F)
      let O := TensorGate (1 : Matrix Bool Bool ℂ) (controlOracle (parallelOracle (J := Bool) U))
      let W := evaluate O word
      ‖compress R W R - hamiltonianEvolution A t‖ ≤ 3375 * ε ∧
        ∀ ψ : QState I, Normalized ψ →
          ProjectiveBranchMass (rangeProjector R) false (W *ᵥ (R *ᵥ ψ)) ≤ 6750 * ε := by
  obtain ⟨n, cs, hcs, henc, hq, hg⟩ := hamiltonianSimulation_counted_exists hA h t hε
  let R₀ := hamiltonianFrame F
  let O₀ := controlOracle (parallelOracle (J := Bool) U)
  let V := hamiltonianEvolution A t
  have hO := controlOracle_unitary (parallelOracle_unitary (J := Bool) h.unitary)
  have hV := hamiltonianEvolution_unitary hA t
  have hc := scale_eight_three_level_actual_counts (Bool × (Bool × H)) I R₀ cs
    henc.right_isometry hcs
  refine ⟨n, scaleEightAmplifyWord R₀ cs, hc.1, hc.2.1.trans ?_, hc.2.2.trans ?_, ?_⟩
  · rw [hq]
  · rw [hg]
  · refine ⟨scaleEight_compressed_error O₀ R₀ cs V ε hO hcs hV henc, ?_⟩
    intro ψ hψ
    have hR := scaleEightFrame_isometry R₀ henc.right_isometry
    have he := scale_eight_noisy_clean_workspace_bound (Bool × (Bool × H)) I O₀ R₀ cs V ε
      hO hcs hV henc ψ
    rw [(normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ, mul_one] at he
    exact failure_mass_bound _ hR _ (V *ᵥ ψ) _ (by positivity) he

end Qatlib.Papers.Qubitization19.MainResults.CoherentTaylor
