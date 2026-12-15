/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AnalogSimCode24.MainResults.SimulationModel
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Tactic.Linarith

/-!
# From a phase-aligned operator error to infidelity

[CaoEtAl2024], Appendix B, Corollary B.4, converts the operator error of
Theorem B.3 to a bound on the infidelity for an encoded normalized input.
The phase supplied by the operator estimate may depend on time. Keeping it in
the norm comparison leaves the final target-state fidelity unchanged.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.AnalogSimCode24.MainResults

open Qatlib.Papers.AnalogSimCode24.MainResults.SimulationModel
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexInnerProductSpace

/-- For normalized vectors, their infidelity is bounded by their squared Euclidean distance. -/
private theorem state_infidelity_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 - ‖⟪v,u⟫‖^2 ≤ ‖u-v‖^2 := by
  rw [norm_inner_symm (𝕜 := ℂ) v u, norm_sub_sq (𝕜 := ℂ), hu,hv]
  change 1 - ‖⟪u,v⟫‖^2 ≤ 1^2 - 2 * (⟪u,v⟫).re + 1^2
  have h := Complex.re_le_norm ⟪u,v⟫
  nlinarith [sq_nonneg (1 - ‖⟪u,v⟫‖)]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Multiplying both physical evolutions by the code projector in the operator
error suffices on every normalized input fixed by that projector. -/
theorem restricted_phase_infidelity (A B P : Matrix I I ℂ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (hB : B ∈ Matrix.unitaryGroup I ℂ)
    (u : QState I) (hu : Normalized u) (hP : P *ᵥ u = u)
    (ε : ℝ) (hc : PhaseClose (A*P) (B*P) ε) :
    infidelity (B *ᵥ u) (A *ᵥ u) ≤ ε^2 := by
  obtain ⟨θ,hθ⟩ := hc
  let T := (Matrix.toEuclideanCLM (𝕜 := ℂ) : Matrix I I ℂ ≃⋆ₐ[ℂ]
    (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I))
  let v := toEuclidean_fromVec u
  have hv : ‖v‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec _).mp hu
  have hp : T P v = v := by
    rw [show T P v = toEuclidean_fromVec (ApplyGate P u) from toEuclideanCLM_applyGate P u]
    exact congrArg toEuclidean_fromVec hP
  have ha : ‖T A v‖ = 1 := by
    rw [show T A v = toEuclidean_fromVec (ApplyGate A u) from toEuclideanCLM_applyGate A u]
    exact (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_applyGate hA hu)
  have hb : ‖globalPhase θ • T B v‖ = 1 := by
    rw [norm_smul,norm_globalPhase,one_mul]
    rw [show T B v = toEuclidean_fromVec (ApplyGate B u) from toEuclideanCLM_applyGate B u]
    exact (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_applyGate hB hu)
  let D := A*P - globalPhase θ • (B*P)
  have he : T D v = T A v - globalPhase θ • T B v := by
    simp [D,map_sub,map_smul,map_mul,mul_apply_eq_comp,hp]
  have hn : ‖T A v - globalPhase θ • T B v‖ ≤ ε := by
    rw [←he]
    calc
      _ ≤ ‖T D‖ * ‖v‖ := (T D).le_opNorm v
      _ = ‖D‖ := by rw [hv,mul_one]; exact Matrix.l2_opNorm_toEuclideanCLM D
      _ ≤ _ := hθ
  have h := (state_infidelity_le _ _ ha hb).trans (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  rw [inner_smul_left, norm_mul, Complex.norm_conj, norm_globalPhase,one_mul] at h
  change 1 - ‖Inner (B *ᵥ u) (A *ᵥ u)‖^2 ≤ _
  rw [←inner_euclidean_fromVec]
  simpa only [T,v,toEuclideanCLM_applyGate,ApplyGate] using h

/-- The propagator of each Hermitian Hamiltonian is unitary at every real time. -/
theorem hermitian_propagator_unitary (H : Matrix I I ℂ) (hH : H.IsHermitian) (t : ℝ) :
    propagator H t ∈ Matrix.unitaryGroup I ℂ := by
  have : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  change star ((-t) • (Complex.I • H)) = -((-t) • (Complex.I • H))
  simp [star_smul,hH.eq,Matrix.star_eq_conjTranspose]

/-- Eq. (B21) follows for the true time-evolved states from the phase-uncertain
bound in Eq. (B14) on the code space. -/
theorem phase_bound_to_corollary (Hsim V Htar P : Matrix I I ℂ) (t penalty M : ℝ)
    (hA : (Hsim+V).IsHermitian) (hB : Htar.IsHermitian)
    (u : QState I) (hu : Normalized u) (hP : P *ᵥ u = u) (hM : 0 ≤ M/penalty)
    (hc : PhaseClose (propagator (Hsim+V) t * P) (propagator Htar t * P)
      (Real.sqrt (M/penalty) * (6+13*M*t))) :
    infidelity (targetState Htar t u) (noisyState Hsim V t u) ≤ (M/penalty) * (6+13*M*t)^2 := by
  have h := restricted_phase_infidelity _ _ P (hermitian_propagator_unitary _ hA t)
    (hermitian_propagator_unitary _ hB t) u hu hP _ hc
  simpa only [targetState,noisyState,mul_pow,Real.sq_sqrt hM] using h

end Qatlib.Papers.AnalogSimCode24.MainResults
