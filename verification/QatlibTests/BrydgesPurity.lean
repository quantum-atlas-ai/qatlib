/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BrydgesRenyi19.MainResults.SubsystemPurity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A proper-subsystem readout for the Brydges purity estimator

An entangled two-qubit state has full purity one and single-site purity one
half. The check consumes the randomized whole-register estimator on its
restricted outcomes.
-/

@[expose] public section

namespace QatlibTests.BrydgesPurity

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open Qatlib.Papers.BrydgesRenyi19.MainResults
open scoped BigOperators ComplexOrder Matrix

set_option autoImplicit false
set_option warningAsError true

/-- The two-qubit computational outcomes with equal labels. -/
noncomputable def correlated : Fin 2 × Fin 2 → ℂ :=
  fun x => if x.1 = x.2 then 1 else 0

/-- The density operator of the Bell vector, with normalization in its outer product. -/
noncomputable def bell : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • Matrix.vecMulVec correlated (star correlated)

/-- The two-qubit Bell operator is positive semidefinite. -/
theorem bell_pos : bell.PosSemidef := by
  unfold bell
  apply (Matrix.posSemidef_vecMulVec_self_star correlated).smul
  exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩

/-- The Bell state has unit normalization. -/
theorem bell_trace : bell.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, bell,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, correlated, Pi.star_apply]
  norm_num

/-- Tracing out the second qubit gives a uniform single-qubit density matrix. -/
theorem bell_reduced : PartialTrace bell = (1 / 2 : ℂ) • (1 : Operator 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [PartialTrace, bell, Matrix.vecMulVec_apply, correlated, Pi.star_apply, Matrix.one_apply, Fin.sum_univ_two]

/-- The actual subsystem statistic targets one half for the entangled Bell input. -/
theorem bell_site_purity {S : Type} [Fintype S] [DecidableEq S]
    (e : Fin 2 ≃ (Fin 1 → Fin 2)) (μ : Fin 1 → FinDist S) (U : Fin 1 → S → Operator 2)
    (hU : ∀ i s, U i s ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (mom : ∀ i (b : Fin 2), HasProjectiveMoment (μ i) (fun s => ensembleProjector (U i) (s,b)))
    (V : (Fin 1 → S) → Operator 2) (hV : ∀ u, V u ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    let p u := fullRecordLaw (TensorGate (localUnitary e U u) (V u)) bell
      (tensorGate_unitary (local_unitary_valid e U hU u) (hV u)) bell_pos bell_trace
    (sharedSettingPair (independentSampleLaw μ) p p).expect
      (fun t => (2 : ℝ)^1 *
        (-(2 : ℝ))^(-(mismatchCount (e t.2.1.1) (e t.2.2.1) : ℤ))) = 1 / 2 := by
  refine (measured_subsystem_purity e (by decide) μ U hU mom V hV bell bell_pos bell_trace).trans ?_
  rw [bell_reduced, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, smul_smul, Matrix.trace_smul,
    Matrix.trace_one]
  norm_num

/-- Reusing the identical shot on both sides always gives score two on one
qubit, even for a state whose actual single-site purity is one half. -/
theorem reused_shot_has_score_two (e : Fin 2 ≃ (Fin 1 → Fin 2))
    (p : FinDist (Fin 2 × Fin 2)) :
    p.expect (fun x => (2 : ℝ)^1 *
      (-(2 : ℝ))^(-(mismatchCount (e x.1) (e x.1) : ℤ))) = 2 := by
  have h : (fun x : Fin 2 × Fin 2 => (2 : ℝ)^1 *
      (-(2 : ℝ))^(-(mismatchCount (e x.1) (e x.1) : ℤ))) = (fun _ => 2) := by
    funext x
    simp [mismatchCount]
  rw [h, FinDist.expect_const]

end QatlibTests.BrydgesPurity
