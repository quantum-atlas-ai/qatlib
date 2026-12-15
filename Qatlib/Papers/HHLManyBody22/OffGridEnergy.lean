/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HHLManyBody22.HhlCore
public import Qatlib.Concepts.Linear.Solvers.HhlAlgorithms.UniformHHL.OffGridSignedHHL

/-!
# Off-grid HHL correlation-energy readout

Sections II A and II B of arXiv:2212.14781v3 extract the magnitude of the
LCC inverse quadratic form with a two-state overlap experiment. The
reference copy below carries the expected successful workspace labels.
Taking the overlap against that reference accounts for clock and flag
errors while keeping the success amplitude in the observed quantity.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing
open Qatlib.Concepts.HhlAlgorithms.UniformHHL
open Qatlib.Concepts.HhlAlgorithms.SinEnvProgram
open Qatlib.Papers.HHLManyBody22.HomOverlap
open Qatlib.Papers.HHLManyBody22.LccEnergy
open Qatlib.Papers.HHLManyBody22.AdaptHhl
open Qatlib.Papers.HHLManyBody22.HhlCore

namespace Qatlib.Papers.HHLManyBody22

/-- The HHL workspace consists of the phase register, two flags, and the data. -/
abbrev Workspace (M D : ℕ) := Fin M × (Bool × (Bool × Fin D))

private theorem inner_with_success_reference {D M : ℕ} (hM : 2 ≤ M)
    (b : QState (Fin D)) (v : QState (Workspace M D)) :
    Inner (uniformHHLSuccessEmbed M hM b) v =
      Inner b (fun i => v (⟨0, by omega⟩, false, true, i)) := by
  rw [inner_apply, inner_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin M)]
  · simp [uniformHHLSuccessEmbed, TensorState, Ket, Fintype.sum_prod_type]
  · intro y _ hy
    simp [uniformHHLSuccessEmbed, TensorState, Ket, hy]
  · simp

private theorem ideal_energy_overlap {D M : ℕ} (hM : 2 ≤ M)
    (eig : Fin D → ℝ) (V B : Matrix (Fin D) (Fin D) ℂ) (j : Fin D) (d : ℝ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) (hd : 0 < d)
    (heig : ∀ i, d ≤ |eig i|) (hA : IsUnit (continuousHHLMatrix eig V).det) :
    let b := B *ᵥ Ket j
    Inner (uniformHHLSuccessEmbed M hM b) (uniformHHLIdeal M hM eig V d B j) =
      -(d / 4 : ℂ) * lccCorrelationEnergy (continuousHHLMatrix eig V) b := by
  dsimp only
  rw [inner_with_success_reference hM]
  have collapse := uniformHHLIdeal_collapse hM eig V B j d hV hd heig
  rw [adapt_pseudoinverse_eq_inverse _ hA] at collapse
  have hvalue (i : Fin D) : uniformHHLIdeal M hM eig V d B j (⟨0, by omega⟩, false, true, i) =
      (d / 4 : ℂ) * ((continuousHHLMatrix eig V)⁻¹ *ᵥ (B *ᵥ Ket j)) i := by
    have h := congrFun collapse (⟨0, by omega⟩, false, true, i)
    simpa [collapse_apply, uniformHHLSuccessEmbed, TensorState, Ket, Pi.smul_apply, smul_eq_mul] using h
  rw [lccCorrelationEnergy_def]
  change Inner (B *ᵥ Ket j) (fun i => uniformHHLIdeal M hM eig V d B j (⟨0, by omega⟩, false, true, i)) =
    -(d / 4 : ℂ) * -Inner (B *ᵥ Ket j) ((continuousHHLMatrix eig V)⁻¹ *ᵥ (B *ᵥ Ket j))
  rw [neg_mul_neg, inner_apply, inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hvalue]
  ring

private theorem normalized_overlap_perturbation {I : Type} [Fintype I] [DecidableEq I]
    (u a b : QState I) (hu : ‖toEuclidean_fromVec u‖ = 1) :
    |‖Inner u a‖ - ‖Inner u b‖| ≤ ‖toEuclidean_fromVec (a - b)‖ := by
  have hsub : Inner u a - Inner u b = Inner u (a - b) := by
    simp [inner_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  calc
    |‖Inner u a‖ - ‖Inner u b‖| ≤ ‖Inner u a - Inner u b‖ := abs_norm_sub_norm_le _ _
    _ = ‖inner ℂ (toEuclidean_fromVec u) (toEuclidean_fromVec (a - b))‖ := by
      rw [hsub, inner_euclidean_fromVec]
    _ ≤ ‖toEuclidean_fromVec (a - b)‖ := by
      simpa only [hu, one_mul] using norm_inner_le_norm (𝕜 := ℂ)
        (toEuclidean_fromVec u) (toEuclidean_fromVec (a - b))

private theorem energy_magnitude_scale {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ)
    (b : QState (Fin D)) (β : ℝ) :
    ‖lccCorrelationEnergy A ((β : ℂ) • b)‖ = β ^ 2 * ‖lccCorrelationEnergy A b‖ := by
  have h : lccCorrelationEnergy A ((β : ℂ) • b) = ((β ^ 2 : ℝ) : ℂ) * lccCorrelationEnergy A b := by
    rw [lccCorrelationEnergy_def, lccCorrelationEnergy_def, Matrix.mulVec_smul]
    change -Inner ((β : ℂ) • b) ((β : ℂ) • (A⁻¹ *ᵥ b)) =
      ((β ^ 2 : ℝ) : ℂ) * -Inner b (A⁻¹ *ᵥ b)
    rw [mul_neg]
    congr 1
    rw [inner_apply, inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.smul_apply, smul_eq_mul, map_mul, Complex.ofReal_pow]
    ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg β)]

/-- HOM parity readout of the full actual execution against the normalized
right-hand side carrying the successful phase and flag labels. The output
recovers the correlation-energy magnitude in the source energy units. -/
def offGridEnergyMagnitude {D M : ℕ} (hM : 2 ≤ M) (wires : ℕ)
    (layout : Workspace M D ≃ (Fin wires → Bool)) (B W : Matrix (Fin D) (Fin D) ℂ)
    (j : Fin D) (d β : ℝ) : ℝ :=
  let ref := uniformHHLSuccessEmbed M hM (B *ᵥ Ket j)
  let out := uniformHHLRun M hM W d B j
  (4 * β ^ 2 / d) * Real.sqrt (∑ z, homParity wires z * Complex.normSq
    ((homTensor wires *ᵥ homJoint wires (ref ∘ layout.symm) (out ∘ layout.symm)) z))

/-- For a supplied scaled LCC excitation block and physical right-hand
side, the actual off-grid HHL word and HOM readout have explicit energy
error. The unitary evolution error accrues through both phase runs. -/
theorem offGridEnergyMagnitude_error {D M : ℕ} (hM : 2 ≤ M) (wires : ℕ)
    (layout : Workspace M D ≃ (Fin wires → Bool))
    (eig : Fin D → ℝ) (V B W : Matrix (Fin D) (Fin D) ℂ)
    (j : Fin D) (d β η : ℝ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) (hW : W ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hd : 0 < d) (hη : 0 < η) (hη1 : η ≤ 1) (heig : ∀ i, d ≤ |eig i| ∧ |eig i| ≤ 1 / 4)
    (hbudget : 4096 / (d ^ 2 * η ^ 4) ≤ (M : ℝ))
    (H : Matrix (Option (Fin D)) (Option (Fin D)) ℂ) (hH : H.IsHermitian)
    (hzero : H none none = 0) (hblock : excitationBlock H = continuousHHLMatrix eig V)
    (hc : lccCoupling H = (β : ℂ) • (B *ᵥ Ket j)) (hA : IsUnit (excitationBlock H).det) :
    |offGridEnergyMagnitude hM wires layout B W j d β -
        ‖projectedLccEnergy H (physicalLccAmplitudes H)‖| ≤
      (4 * β ^ 2 / d) * (η + 2 * (M - 1 : ℕ) * ‖W - continuousHHLOracle eig V‖) := by
  let b := B *ᵥ Ket j
  let ref := uniformHHLSuccessEmbed M hM b
  let out := uniformHHLRun M hM W d B j
  let ideal := uniformHHLIdeal M hM eig V d B j
  let c := (4 * β ^ 2 / d)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have href : ‖toEuclidean_fromVec ref‖ = 1 := by
    rw [show ref = uniformHHLSuccessEmbed M hM b from rfl, uniformHHLSuccessEmbed_norm]
    exact (normalized_iff_norm_toEuclidean_fromVec b).mp (normalized_applyGate hB (normalized_ket j))
  have htarget : ‖projectedLccEnergy H (physicalLccAmplitudes H)‖ = c * ‖Inner ref ideal‖ := by
    rw [(actual_lcc_energy_producer H hH hzero hA).2, hblock, hc, energy_magnitude_scale]
    change β ^ 2 * ‖lccCorrelationEnergy (continuousHHLMatrix eig V) b‖ = c * ‖Inner ref ideal‖
    rw [show Inner ref ideal = -(d / 4 : ℂ) * lccCorrelationEnergy (continuousHHLMatrix eig V) b from
      ideal_energy_overlap hM eig V B j d hV hd (fun i => (heig i).1) (hblock ▸ hA)]
    have hd4 : ‖(d / 4 : ℂ)‖ = d / 4 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      norm_num
    rw [norm_mul, norm_neg, hd4]
    dsimp [c]
    field_simp
  have hread : offGridEnergyMagnitude hM wires layout B W j d β = c * ‖Inner ref out‖ := by
    change c * Real.sqrt (∑ z, homParity wires z * Complex.normSq
      ((homTensor wires *ᵥ homJoint wires (ref ∘ layout.symm) (out ∘ layout.symm)) z)) = _
    rw [hom_actual_reindexed_overlap, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [hread, htarget, ← mul_sub, abs_mul, abs_of_nonneg hc0]
  exact mul_le_mul_of_nonneg_left ((normalized_overlap_perturbation ref out ideal href).trans
    (uniform_offgrid_hhl_actual_unitary_access_noise D M hM eig V B W j d η
      hV hB hW hd hη hη1 heig hbudget)) hc0

/-- The off-grid readout uses the actual forward and inverse HHL word with
one initial state preparation in the gate ledger. The HOM circuit and its
reference preparation are separate costs. -/
theorem offGridEnergyHHL_cost {D M : ℕ} (hM : 2 ≤ M) (d : ℝ) (hd : 0 < d)
    (B : Matrix (Fin D) (Fin D) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    adjointQueryCount (uniformHHLWord M d B) = 2 * (M - 1) ∧
      adjointGateCount (uniformHHLWord M d B) = 4 * (M - 1) + 6 :=
  (uniform_hhl_actual_legal_forward_inverse_ledger D M d B hM hd hB).2

end Qatlib.Papers.HHLManyBody22
