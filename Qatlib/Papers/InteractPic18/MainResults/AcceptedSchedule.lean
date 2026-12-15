/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.RobustCoherentImplementation
public import Qatlib.Papers.InteractPic18.MainResults.MainAlgorithm
public import Qatlib.Papers.InteractPic18.MainResults.RobustOAA

/-! # Executed segment amplification with workspace readout

Each supplied HAM-T circuit body is expanded through the cubic amplification word.
The all-success trajectory projects onto the shared workspace frame after each segment.
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Qatlib.Papers.InteractPic18

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LchsSimulation.StaticLchs (norm_applyGate_le norm_applyGate_of_mem_unitaryGroup)
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- Follow the accepting projective branch of every supplied segment, in matrix-product order. -/
noncomputable def acceptedRun (J : Matrix H I ℂ) (ψ : QState I) :
    List (Matrix H H ℂ) → QState H
  | [] => J *ᵥ ψ
  | W :: rest => ProjectiveBranch (rangeProjector J) true (W *ᵥ acceptedRun J ψ rest)

/-- The all-success run retains exactly the product of the individual compressed blocks. -/
theorem acceptedRun_eq (J : Matrix H I ℂ) (ψ : QState I) (words : List (Matrix H H ℂ)) :
    acceptedRun J ψ words = J *ᵥ ((words.map fun W => compress J W J).prod *ᵥ ψ) := by
  induction words with
  | nil => simp [acceptedRun]
  | cons W rest ih =>
    simp only [acceptedRun, ih, List.map_cons, List.prod_cons, ProjectiveBranch, ite_true,
      ApplyGate, rangeProjector, compress, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Squared norm of the unnormalized all-success trajectory, equivalently its total Born mass. -/
noncomputable def acceptedMass (J : Matrix H I ℂ) (ψ : QState I)
    (words : List (Matrix H H ℂ)) : ℝ :=
  MeasureProb (acceptedRun J ψ words) Finset.univ

/-- The total accepted mass is the squared norm of the decoded, unnormalized output. -/
theorem acceptedMass_eq (J : Matrix H I ℂ) (hJ : IsIsometry J) (ψ : QState I)
    (words : List (Matrix H H ℂ)) :
    acceptedMass J ψ words = ‖toEuclidean_fromVec ((words.map fun W => compress J W J).prod *ᵥ ψ)‖ ^ 2 := by
  rw [acceptedMass, acceptedRun_eq, MeasureProb]
  simp only [BornProb]
  have h := norm_toEuclidean_fromVec_sq (J *ᵥ ((words.map fun W => compress J W J).prod *ᵥ ψ))
  rw [← h, isometry_mulVec_norm hJ]

/-- An unnormalized accepted block within `η` of a unitary loses at most `2η` probability. -/
theorem decoded_mass_lower (B V : Matrix I I ℂ) (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (η : ℝ) (hclose : ‖B - V‖ ≤ η) (ψ : QState I) (hψ : Normalized ψ) :
    1 - 2 * η ≤ ‖toEuclidean_fromVec (B *ᵥ ψ)‖ ^ 2 := by
  have hψ' : ‖toEuclidean_fromVec ψ‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ
  have hVψ : ‖toEuclidean_fromVec (V *ᵥ ψ)‖ = 1 := by
    rw [show V *ᵥ ψ = ApplyGate V ψ from rfl, norm_applyGate_of_mem_unitaryGroup hV, hψ']
  have hd : ‖toEuclidean_fromVec ((B - V) *ᵥ ψ)‖ ≤ η := by
    exact (norm_applyGate_le (B - V) ψ).trans (by rw [hψ', mul_one]; exact hclose)
  have hv := norm_sub_norm_le (toEuclidean_fromVec (V *ᵥ ψ)) (toEuclidean_fromVec (B *ᵥ ψ))
  rw [hVψ, norm_sub_rev] at hv
  have he : toEuclidean_fromVec (B *ᵥ ψ) - toEuclidean_fromVec (V *ᵥ ψ) =
      toEuclidean_fromVec ((B - V) *ᵥ ψ) := by rw [Matrix.sub_mulVec]; rfl
  rw [he] at hv
  by_cases h : η ≤ 1
  · have hnorm : 1 - η ≤ ‖toEuclidean_fromVec (B *ᵥ ψ)‖ := by linarith
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr h) hnorm 2
    nlinarith [sq_nonneg η]
  · nlinarith [sq_nonneg ‖toEuclidean_fromVec (B *ᵥ ψ)‖]

/-- Actual amplified segment words, accepted output, and total counts for a finite HAM-T schedule. -/
theorem amplified_schedule {L : ℕ} (O : Fin L → Matrix H H ℂ)
    (body : Fin L → List (AdjointStep H)) (J : Matrix H I ℂ) (hJ : IsIsometry J)
    (V : Fin L → Matrix I I ℂ) (ε : ℝ)
    (hO : ∀ i, O i ∈ Matrix.unitaryGroup H ℂ)
    (hbody : ∀ i, WellFormedAdjointCircuit (body i))
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup I ℂ)
    (henc : ∀ i, BlockEncoding (V i) (evaluate (O i) (body i)) J J 2 ε)
    (ψ : QState I) (hψ : Normalized ψ) :
    let code := fun i => substituteAdjointCircuit (body i) (coherentOAAWord J)
    let U := fun i => evaluate (O i) (code i)
    let B := (List.ofFn (fun i => compress J (U i) J)).prod
    let Vtotal := (List.ofFn V).prod
    let η := (L : ℝ) * coherentOAAError ε
    (∑ i, adjointQueryCount (code i)) = 3 * ∑ i, adjointQueryCount (body i) ∧
      (∑ i, adjointGateCount (code i)) = 4 * L + 3 * ∑ i, adjointGateCount (body i) ∧
      acceptedRun J ψ (List.ofFn U) = J *ᵥ (B *ᵥ ψ) ∧
      ‖B - Vtotal‖ ≤ η ∧ 1 - 2 * η ≤ acceptedMass J ψ (List.ofFn U) := by
  let code := fun i => substituteAdjointCircuit (body i) (coherentOAAWord J)
  let U := fun i => evaluate (O i) (code i)
  let B := (List.ofFn (fun i => compress J (U i) J)).prod
  let Vtotal := (List.ofFn V).prod
  let η := (L : ℝ) * coherentOAAError ε
  have hparts i := coherent_oaa_expanded_subroutine (O i) (body i) J (hbody i) hJ
  have hU i : U i ∈ Matrix.unitaryGroup H ℂ := (hparts i).2.2.2.evaluate_unitary (hO i)
  have hsmall (i : Fin L) : ‖compress J (U i) J - V i‖ ≤ coherentOAAError ε := by
    change ‖compress J (evaluate (O i) (code i)) J - V i‖ ≤ _
    rw [(hparts i).1]
    exact (coherent_oaa_compressed_error _ _ _ _ (hV i) (henc i)).2
  have hclose : ‖B - Vtotal‖ ≤ η := by
    calc
      _ ≤ ∑ i : Fin L, ‖compress J (U i) J - V i‖ :=
        l2_norm_prod_sub_prod_le _ _ (fun i => l2_norm_compress_le_one hJ (hU i) hJ)
          (fun i => l2_norm_unitary_le_one (hV i))
      _ ≤ ∑ _ : Fin L, coherentOAAError ε := Finset.sum_le_sum (fun i _ => hsmall i)
      _ = η := by simp [η, nsmul_eq_mul]
  have hVtotal : Vtotal ∈ Matrix.unitaryGroup I ℂ := by
    apply (Matrix.unitaryGroup I ℂ).list_prod_mem
    intro v hm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    exact hV i
  have hmass := decoded_mass_lower B Vtotal hVtotal η hclose ψ hψ
  refine ⟨?_, ?_, ?_, hclose, ?_⟩
  · simp only [fun i => (hparts i).2.1, Finset.mul_sum]
  · simp only [fun i => (hparts i).2.2.1, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    ring
  · simpa only [List.map_ofFn, Function.comp_def] using acceptedRun_eq J ψ (List.ofFn U)
  · rw [acceptedMass_eq J hJ, List.map_ofFn]
    exact hmass

open Qatlib.Concepts.InteractionEvo.ComputedGrid
open Qatlib.Concepts.InteractionEvo.EffCosts
open Qatlib.Concepts.InteractionEvo.MeanDerivGrid
open Qatlib.Concepts.InteractionEvo.MeanDerivGrid.DysonMeanDerivativeGrid
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Papers.InteractPic18.MainResults.MainAlgorithm

set_option maxHeartbeats 1000000 in
/-- Insert the source Dyson-grid error into the executed schedule with projective readout. -/
theorem amplified_dyson_schedule {L : ℕ} (p : EffectiveSegmentParameters)
    (A Ad : Fin L → ℝ → Matrix (Reg p.ns) (Reg p.ns) ℂ)
    (hp : effectiveSegmentDomain p) (hA : ∀ i, EffectiveField p (A i) (Ad i))
    (hHerm : ∀ i t, (A i t).IsHermitian)
    (O : Fin L → Matrix H H ℂ) (body : Fin L → List (AdjointStep H))
    (J : Matrix H (Reg p.ns) ℂ) (hJ : IsIsometry J)
    (hO : ∀ i, O i ∈ Matrix.unitaryGroup H ℂ)
    (hbody : ∀ i, WellFormedAdjointCircuit (body i))
    (hgrid : ∀ i, (2 : ℝ) • compress J (evaluate (O i) (body i)) J =
      dysonGridTruncatedSum (A i) (p.time : ℝ) (effectiveSegmentM p) (effectiveSegmentK p))
    (ψ : QState (Reg p.ns)) (hψ : Normalized ψ) :
    let code := fun i => substituteAdjointCircuit (body i) (coherentOAAWord J)
    let U := fun i => evaluate (O i) (code i)
    let B := (List.ofFn (fun i => compress J (U i) J)).prod
    let V := (List.ofFn (fun i => orderedEvolution (fun t => Complex.I • A i t) 0 (p.time : ℝ))).prod
    let η := (L : ℝ) * coherentOAAError ((1 / 2 : ℝ) ^ (p.precision + 6))
    (∑ i, adjointQueryCount (code i)) = 3 * ∑ i, adjointQueryCount (body i) ∧
      (∑ i, adjointGateCount (code i)) = 4 * L + 3 * ∑ i, adjointGateCount (body i) ∧
      acceptedRun J ψ (List.ofFn U) = J *ᵥ (B *ᵥ ψ) ∧
      ‖B - V‖ ≤ η ∧ 1 - 2 * η ≤ acceptedMass J ψ (List.ofFn U) := by
  let V := fun i => orderedEvolution (fun t => Complex.I • A i t) 0 (p.time : ℝ)
  let ε := (1 / 2 : ℝ) ^ (p.precision + 6)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hV i : V i ∈ Matrix.unitaryGroup (Reg p.ns) ℂ :=
    ordered_evolution_hermitian_unitary _ (A i) (hA i).1 (hHerm i) _ _
  have henc i : BlockEncoding (V i) (evaluate (O i) (body i)) J J 2 ε := by
    refine ⟨(hbody i).evaluate_unitary (hO i), hJ, hJ, by norm_num, hε, ?_⟩
    rw [hgrid, norm_sub_rev]
    exact theorem3_segment_error p (A i) (Ad i) hp (hA i)
  exact amplified_schedule O body J hJ V ε hO hbody hV henc ψ hψ

end Qatlib.Papers.InteractPic18
