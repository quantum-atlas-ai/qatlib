/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAScaling23.MainResults.NativeMinimum
public import Qatlib.Papers.QAOAScaling23.QuantumPrep.LABSPhase
public import Qatlib.Papers.QAOAScaling23.EarlyStop.ShotExpectation

/-! # The LABS QAOA preparation used by minimum finding

This realizes Eq. (5) from the printed Eq. (4) phase and single-site Pauli-X rotations.
The measured weight of the optimal energy class supplies the premise of the native search.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal Function Classical

namespace Qatlib.Papers.QAOAScaling23

open MeasureTheory ProbabilityTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.ProbabilityCore.FiniteBranch
open Qatlib.Papers.QAOAScaling23
open Qatlib.Papers.QAOAScaling23.BiasedProcess
open Qatlib.Papers.QAOAScaling23.MainResults
open Qatlib.Papers.QAOAScaling23.WeightedCost

/-- Flip the bit at site `j` while leaving every other site fixed. -/
def flipSite {N : ℕ} (j : Fin N) (x : Reg N) : Reg N := Function.update x j (!(x j))

private theorem flipSite_involutive {N : ℕ} (j : Fin N) : Function.Involutive (flipSite j) := by
  intro x
  funext i
  by_cases h : i = j
  · subst i
    simp [flipSite]
  · simp [flipSite, Function.update_of_ne h]

/-- Pauli X acting at site `j` of the computational basis. -/
noncomputable def siteX {N : ℕ} (j : Fin N) : Matrix (Reg N) (Reg N) ℂ := permMatrix (flipSite j)

private theorem permMatrix_mul_eq {I : Type} [Fintype I] [DecidableEq I] (σ τ : I → I) :
    permMatrix σ * permMatrix τ = permMatrix (σ ∘ τ) := by
  ext i j
  simp only [permMatrix, Matrix.of_apply, Matrix.mul_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (τ j)]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

private theorem siteX_commute {N : ℕ} (j k : Fin N) : Commute (siteX j) (siteX k) := by
  rw [commute_iff_eq, siteX, siteX, permMatrix_mul_eq, permMatrix_mul_eq]
  congr 1
  funext x i
  by_cases hjk : j = k
  · subst k
    rfl
  · by_cases hij : i = j
    · subst i
      simp [flipSite, Function.update_of_ne hjk]
    · by_cases hik : i = k
      · subst i
        simp [flipSite, Function.update_of_ne (Ne.symm hjk)]
      · simp [flipSite, Function.update_of_ne hij, Function.update_of_ne hik]

/-- The mixer Hamiltonian of Eq. (5), summed over all qubits. -/
noncomputable def mixerHamiltonian (N : ℕ) : Matrix (Reg N) (Reg N) ℂ := ∑ j : Fin N, siteX j

/-- The exact mixer exponential appearing in each QAOA layer. -/
noncomputable def mixer (N : ℕ) (β : ℝ) : Matrix (Reg N) (Reg N) ℂ :=
  HamiltonianEvolution (mixerHamiltonian N) β

/-- The mixer exponential is unitary at every real angle. -/
theorem mixer_unitary (N : ℕ) (β : ℝ) : mixer N β ∈ Matrix.unitaryGroup (Reg N) ℂ := by
  apply hamiltonianEvolution_unitary
  change (∑ j : Fin N, siteX j)ᴴ = ∑ j : Fin N, siteX j
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => permMatrix_conjTranspose (flipSite_involutive j)

/-- The scaled generators in the mixer exponential commute pairwise. -/
theorem scaled_siteX_pairwise (N : ℕ) (β : ℝ) :
    (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).Pairwise
      (Commute on fun j => (-Complex.I * (β : ℂ)) • siteX j) :=
  fun j _ k _ _ => ((siteX_commute j k).smul_left _).smul_right _

/-- Each mixer uses one independent Pauli-X evolution per site. -/
theorem mixer_eq_site_rotations (N : ℕ) (β : ℝ) :
    mixer N β = Finset.univ.noncommProd (fun j => HamiltonianEvolution (siteX j) β)
      (fun _ hj _ hk _ => ((scaled_siteX_pairwise N β).forall₂ hj hk).exp) := by
  unfold mixer mixerHamiltonian HamiltonianEvolution
  rw [Finset.smul_sum]
  exact Matrix.exp_sum_of_commute _ _ (scaled_siteX_pairwise N β)

/-- The two evolutions of one source layer, with phase applied first. -/
noncomputable def layer (N : ℕ) (βγ : ℝ × ℝ) : Matrix (Reg N) (Reg N) ℂ :=
  mixer N βγ.1 * QuantumPrep.labsPhaseOperator N βγ.2

/-- The head of the angle list runs first. -/
noncomputable def layers (N : ℕ) : List (ℝ × ℝ) → Matrix (Reg N) (Reg N) ℂ
  | [] => 1
  | βγ :: rest => layers N rest * layer N βγ

private theorem layers_unitary (N : ℕ) (angles : List (ℝ × ℝ)) :
    layers N angles ∈ Matrix.unitaryGroup (Reg N) ℂ := by
  induction angles with
  | nil => exact (Matrix.unitaryGroup (Reg N) ℂ).one_mem
  | cons βγ tail ih =>
    exact (Matrix.unitaryGroup (Reg N) ℂ).mul_mem ih
      ((Matrix.unitaryGroup (Reg N) ℂ).mul_mem (mixer_unitary N βγ.1)
        (QuantumPrep.labsPhaseOperator_unitary N βγ.2))

/-- Preparation applies tensor Hadamard followed by the source QAOA layers. -/
noncomputable def preparation (N : ℕ) (angles : List (ℝ × ℝ)) : Matrix (Reg N) (Reg N) ℂ :=
  layers N angles * HadamardN N

/-- The source preparation is a unitary for every angle list. -/
theorem preparation_unitary (N : ℕ) (angles : List (ℝ × ℝ)) :
    preparation N angles ∈ Matrix.unitaryGroup (Reg N) ℂ :=
  (Matrix.unitaryGroup (Reg N) ℂ).mul_mem (layers_unitary N angles) (hadamardN_unitary N)

/-- Acting from the all-zero seed produces the state of Eq. (5). -/
theorem preparation_zero (N : ℕ) (angles : List (ℝ × ℝ)) :
    preparation N angles *ᵥ Ket (ZeroStr N) =
      layers N angles *ᵥ (fun _ => ((Real.sqrt 2 : ℂ)⁻¹) ^ N) := by
  have h : HadamardN N *ᵥ Ket (ZeroStr N) = fun _ => ((Real.sqrt 2 : ℂ)⁻¹) ^ N := by
    funext z
    exact (applyGate_eq_mulVec_ket _ _ _).trans (hadamardN_apply_zero_right z)
  rw [preparation, ← Matrix.mulVec_mulVec, h]

/-- Actual measured mass of the LABS minimizers after running the source preparation. -/
noncomputable def optimalMass (N : ℕ) (angles : List (ℝ × ℝ)) : ℝ :=
  Born.weights LABSDefs.energy
    (Born.preparedLaw (preparation N angles) (preparation_unitary N angles) (ZeroStr N)) 0

/-- The minimum-finding mass is precisely the sum of measured weights of all LABS optimizers. -/
theorem optimalMass_eq_measureProb (N : ℕ) (angles : List (ℝ × ℝ)) :
    optimalMass N angles = MeasureProb
      (preparation N angles *ᵥ Ket (ZeroStr N))
      (Finset.univ.filter fun x => ∀ y : Reg N, LABSDefs.energy x ≤ LABSDefs.energy y) := by
  unfold optimalMass MeasureProb
  rw [← prefixSum_one (Born.weights LABSDefs.energy
      (Born.preparedLaw (preparation N angles) (preparation_unitary N angles) (ZeroStr N))),
    Born.prefix_labels _ _ 1
    (Born.classes_pos LABSDefs.energy (ZeroStr N)), Finset.sum_filter]
  simp_rw [Born.preparedLaw_real]
  apply Finset.sum_congr rfl
  intro x _
  have h : (costRank LABSDefs.energy x).val < 1 ↔
      ∀ y : Reg N, LABSDefs.energy x ≤ LABSDefs.energy y :=
    (show (costRank LABSDefs.energy x).val < 1 ↔ _ = 0 by omega).trans
      (costRank_zero_iff LABSDefs.energy x)
  exact if_congr h rfl rfl

/-- With zero layers the optimizer weight is its exact uniform baseline. -/
theorem optimalMass_no_layers (N : ℕ) :
    optimalMass N [] =
      ((Finset.univ.filter fun x : Reg N => ∀ y : Reg N,
        LABSDefs.energy x ≤ LABSDefs.energy y).card : ℝ) / (2 : ℝ) ^ N := by
  rw [optimalMass_eq_measureProb, preparation_zero, layers, Matrix.one_mulVec]
  have hnorm : ‖((Real.sqrt 2 : ℂ)⁻¹) ^ N‖ ^ 2 = ((2 : ℝ) ^ N)⁻¹ := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ← pow_mul, Nat.mul_comm N 2, pow_mul]
    simp only [inv_pow, Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  simp only [MeasureProb, BornProb, hnorm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- The Born-sum side of Eq. (6), using the merit factor defined by Eqs. (2)–(3). -/
theorem expected_merit (N : ℕ) (angles : List (ℝ × ℝ)) :
    (∑ x : Reg N, (Born.preparedLaw (preparation N angles) (preparation_unitary N angles)
      (ZeroStr N) x).toReal * LABSDefs.meritFactor x) =
      (N : ℝ) ^ 2 / 2 * (∑ x : Reg N,
        BornProb (preparation N angles *ᵥ Ket (ZeroStr N)) x / LABSDefs.energy x) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Born.preparedLaw_real, LABSDefs.meritFactor]
  change BornProb (preparation N angles *ᵥ Ket (ZeroStr N)) x * _ = _
  ring

/-- Independent fresh preparations have mean `1/p` shots and geometric failure tail. -/
theorem qaoaSampling_tts (N : ℕ) (angles : List (ℝ × ℝ)) (hpos : 0 < optimalMass N angles)
    (m : ℕ) :
    let ψ := preparation N angles *ᵥ Ket (ZeroStr N)
    let hψ : Normalized ψ := Born.prepared_normalized _ (preparation_unitary N angles) (ZeroStr N)
    let S := Finset.univ.filter fun x : Reg N => ∀ y : Reg N, LABSDefs.energy x ≤ LABSDefs.energy y
    let law := geometricMeasure (EarlyStop.shotSuccessProbability (EarlyStop.bornShot ψ hψ) S)
    (∫ k : ℕ, (k + 1 : ℝ) ∂law) = 1 / optimalMass N angles ∧
      law.real (Set.Ici m) = (1 - optimalMass N angles) ^ m := by
  dsimp only
  rw [optimalMass_eq_measureProb] at hpos ⊢
  exact EarlyStop.bornShot_tts _ _ _ hpos m

/-- Run the native bounded minimum finder with the constructed Eq. (5) unitary. -/
noncomputable def qaoaSearch (N B : ℕ) (angles : List (ℝ × ℝ)) (δ : ℝ) :=
  publicAlgorithm (preparation N angles) (preparation_unitary N angles) (ZeroStr N)
    LABSDefs.energy B N δ

/-- Positive measured optimal mass gives error at most `δ` and the native pathwise fee cap. -/
theorem qaoaSearch_guarantee (N B : ℕ) (angles : List (ℝ × ℝ)) (δ : ℝ)
    (hN : 3 ≤ N) (hδ : 0 < δ) (hpos : 0 < optimalMass N angles)
    (hbudget : 37500 * (N : ℝ) / Real.sqrt (optimalMass N angles) ≤ B) :
    (qaoaSearch N B angles δ).probability
        (fun b => b.best.map (fun x => (costRank LABSDefs.energy x).val) ≠ some 0) ≤ δ ∧
      (qaoaSearch N B angles δ).All (fun b => b.totalPaid ≤ FreshRepeat.outerIterations δ * B) :=
  labs_public_minimum N B hN (preparation N angles) (preparation_unitary N angles)
    (ZeroStr N) hpos hbudget δ hδ

end Qatlib.Papers.QAOAScaling23
