/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.LocalCapability
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Papers.SpinModels08.MainResults.HadamardTest

/-! # Block-encoded Hadamard readout for LCHS observables

A Hadamard, controlled block encoding, and second Hadamard produce the real part of
the encoded matrix element as a signed measurement. The work register is unobserved.
-/

@[expose] public section

open scoped BigOperators Matrix Classical

namespace Qatlib.Papers.LCHamSim23

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Foundations.QueryWordCore.Circuit

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The two Hadamards and the single controlled encoding of the real-part test. -/
noncomputable def hadamardWord (U : Matrix D D ℂ) : Matrix (Bool × D) (Bool × D) ℂ :=
  TensorGate Hadamard 1 * ControlledGate U * TensorGate Hadamard 1

/-- The readout counts the controlled encoding as the queried primitive. -/
noncomputable def hadamardCircuit : Circuit (Bool × D) :=
  [.gate (TensorGate Hadamard 1), .query, .gate (TensorGate Hadamard 1)]

omit [Fintype D] in
/-- One test has one controlled block query and two fixed Hadamards. -/
theorem hadamardCircuit_counts :
    QueryCount (hadamardCircuit (D := D)) = 1 ∧ GateCount (hadamardCircuit (D := D)) = 2 := by
  simp [hadamardCircuit]

/-- Executing the counted word applies exactly the matrix analyzed below. -/
theorem hadamardCircuit_run (U : Matrix D D ℂ) (ψ : QState (Bool × D)) :
    Run (ControlledGate U) hadamardCircuit ψ = ApplyGate (hadamardWord U) ψ := by
  simp [hadamardCircuit, Run, hadamardWord, applyGate_mul]

/-- If the encoding is unitary, the complete readout word is unitary. -/
theorem hadamardWord_unitary (U : Matrix D D ℂ) (hU : HasUnitary U) :
    hadamardWord U ∈ Matrix.unitaryGroup (Bool × D) ℂ := by
  let g := Matrix.unitaryGroup (Bool × D) ℂ
  have hH : TensorGate Hadamard (1 : Matrix D D ℂ) ∈ g :=
    tensorGate_unitary hadamard_unitary ((Matrix.unitaryGroup D ℂ).one_mem)
  exact g.mul_mem (g.mul_mem hH (controlledGate_unitary hU)) hH

private theorem liftedHadamard_apply (ψ : QState (Bool × D)) (b : Bool) (i : D) :
    ApplyGate (TensorGate Hadamard 1) ψ (b, i) =
      Hadamard b false * ψ (false, i) + Hadamard b true * ψ (true, i) := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    tensorGate_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp [add_comm]

private theorem controlled_apply (U : Matrix D D ℂ) (ψ : QState (Bool × D)) (i : D) :
    ApplyGate (ControlledGate U) ψ (false, i) = ψ (false, i) ∧
      ApplyGate (ControlledGate U) ψ (true, i) = ApplyGate U (fun j => ψ (true, j)) i := by
  simp [ApplyGate, ControlledGate, BlockDiag, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul]

/-- The two final flag branches hold the sum and difference divided by two. -/
theorem hadamardWord_amplitudes (U : Matrix D D ℂ) (ψ : QState D) (i : D) :
    ApplyGate (hadamardWord U) (TensorState (Ket false) ψ) (false, i) =
      (ψ i + ApplyGate U ψ i) / 2 ∧
    ApplyGate (hadamardWord U) (TensorState (Ket false) ψ) (true, i) =
      (ψ i - ApplyGate U ψ i) / 2 := by
  let q : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let v := ApplyGate (TensorGate Hadamard 1) (TensorState (Ket false) ψ)
  have hv (b : Bool) (j : D) : v (b, j) = q * ψ j := by
    dsimp only [v]
    rw [liftedHadamard_apply, hadamard_apply_false]
    simp [q, TensorState, ket_apply]
  have hUv : ApplyGate U (fun j => v (true, j)) i = q * ApplyGate U ψ i := by
    simp only [ApplyGate, Matrix.mulVec, dotProduct, hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hq : q * q = (2 : ℂ)⁻¹ := inv_sqrt2_mul_self
  simp only [hadamardWord, applyGate_mul]
  constructor
  · change ApplyGate (TensorGate Hadamard 1) (ApplyGate (ControlledGate U) v) (false, i) = _
    rw [liftedHadamard_apply, (controlled_apply U v i).1, (controlled_apply U v i).2, hv, hUv]
    simp [Hadamard]
    linear_combination (ψ i + ApplyGate U ψ i) * hq
  · change ApplyGate (TensorGate Hadamard 1) (ApplyGate (ControlledGate U) v) (true, i) = _
    rw [liftedHadamard_apply, (controlled_apply U v i).1, (controlled_apply U v i).2, hv, hUv]
    simp [Hadamard]
    linear_combination (ψ i - ApplyGate U ψ i) * hq

/-- Born weight of a flag value after running the test and ignoring all other bits. -/
noncomputable def flagWeight (U : Matrix D D ℂ) (ψ : QState D) (b : Bool) : ℝ :=
  ∑ i, Complex.normSq (ApplyGate (hadamardWord U) (TensorState (Ket false) ψ) (b, i))

/-- The signed flag difference evaluates the real part of the tested matrix element. -/
theorem flagWeight_sub_eq (U : Matrix D D ℂ) (ψ : QState D) :
    flagWeight U ψ false - flagWeight U ψ true = (Inner ψ (ApplyGate U ψ)).re := by
  unfold flagWeight
  rw [← Finset.sum_sub_distrib, inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hadamardWord_amplitudes U ψ i).1, (hadamardWord_amplitudes U ψ i).2]
  simp [Complex.normSq_apply, Complex.mul_re]
  ring

section Block

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

/-- Put the block-encoding workspace at its distinguished basis label. -/
noncomputable def workZero (zero : A) (ψ : QState I) : QState (A × I) :=
  TensorState (Ket zero) ψ

/-- A zero-workspace block encoding recovers the unscaled real part with one controlled call. -/
theorem block_readout (zero : A) (U : Matrix (A × I) (A × I) ℂ) (G : Matrix I I ℂ)
    (α : ℝ) (hα : 0 < α) (ψ : QState I)
    (hblock : ∀ i j, U (zero, i) (zero, j) = (α : ℂ)⁻¹ * G i j) :
    α * (flagWeight U (workZero zero ψ) false - flagWeight U (workZero zero ψ) true) =
      (Inner ψ (ApplyGate G ψ)).re := by
  have hz (a : A) (i : I) : workZero zero ψ (a, i) = if a = zero then ψ i else 0 := by
    simp [workZero, TensorState, ket_apply, ite_mul]
  have hback (i : I) : ApplyGate U (workZero zero ψ) (zero, i) =
      (α : ℂ)⁻¹ * ApplyGate G ψ i := by
    simp only [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hz]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp [mul_ite, hblock]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hinner : Inner (workZero zero ψ) (ApplyGate U (workZero zero ψ)) =
      (α : ℂ)⁻¹ * Inner ψ (ApplyGate G ψ) := by
    simp only [inner_apply, Fintype.sum_prod_type, hz]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp [apply_ite, ite_mul, hback]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [flagWeight_sub_eq, hinner, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]

end Block

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Qatlib.Papers.SpinModels08.MainResults.HadamardTest

private theorem flagWeight_add (U : Matrix D D ℂ) (hU : HasUnitary U) (ψ : QState D)
    (hψ : Normalized ψ) : flagWeight U ψ false + flagWeight U ψ true = 1 := by
  have hn := normalized_applyGate (hadamardWord_unitary U hU)
    (normalized_tensorState (normalized_ket false) hψ)
  simpa [Normalized, Fintype.sum_prod_type, Fintype.sum_bool, Complex.sq_norm, flagWeight, add_comm]
    using hn

/-- Normalize a nonnegative quadrature coefficient vector of positive total mass. -/
noncomputable def coefficientLaw {K : Type} [Fintype K] (c : K → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hC : 0 < ∑ k, c k) : FinDist K where
  prob k := c k / ∑ j, c j
  nonneg k := div_nonneg (hc k) hC.le
  sum_one := by
    rw [← Finset.sum_div, div_self hC.ne']

/-- Independently choosing both quadrature labels gives the product of the coefficient weights. -/
noncomputable def coefficientPairLaw {K : Type} [Fintype K] (p : FinDist K) : FinDist (K × K) where
  prob x := p.prob x.1 * p.prob x.2
  nonneg x := mul_nonneg (p.nonneg _) (p.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, p.sum_one, mul_one]
    exact p.sum_one

/-- The squared coefficient mass cancels the normalization of the two independent labels. -/
theorem coefficientQuadrature_eq {K : Type} [Fintype K] (c : K → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hC : 0 < ∑ k, c k) (f : K × K → ℝ) :
    (∑ k, c k) ^ 2 * (∑ x, (coefficientPairLaw (coefficientLaw c hc hC)).prob x * f x) =
      ∑ x : K × K, c x.1 * c x.2 * f x := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [coefficientPairLaw, coefficientLaw]
  field_simp [hC.ne']

/-- One hybrid shot samples a label and returns the actual measured flag of its block encoding. -/
noncomputable def mixedFlagLaw {K : Type} [Fintype K] (p : FinDist K) (U : K → Matrix D D ℂ)
    (hU : ∀ k, HasUnitary (U k)) (ψ : QState D) (hψ : Normalized ψ) : FinDist (Fin 2) where
  prob b := ∑ k, p.prob k * flagWeight (U k) ψ (decide (b ≠ 0))
  nonneg _ := Finset.sum_nonneg fun k _ =>
    mul_nonneg (p.nonneg k) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  sum_one := by
    rw [Fin.sum_univ_two]
    change (∑ k, p.prob k * flagWeight (U k) ψ false) +
      (∑ k, p.prob k * flagWeight (U k) ψ true) = 1
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add, flagWeight_add _ (hU _) ψ hψ, mul_one, p.sum_one]

private theorem finite_flagLaw_eq (p : FinDist (Fin 2))
    (h : |p.prob 0 - p.prob 1| ≤ 1) : p = hadamardLaw (p.prob 0 - p.prob 1) h := by
  have hsum : p.prob 0 + p.prob 1 = 1 := by simpa only [Fin.sum_univ_two] using p.sum_one
  apply FinDist.ext
  intro j
  fin_cases j
  · change p.prob 0 = (hadamardLaw (p.prob 0 - p.prob 1) h).prob 0
    rw [hadamardLaw_prob_zero]
    linarith
  · change p.prob 1 = (hadamardLaw (p.prob 0 - p.prob 1) h).prob 1
    rw [hadamardLaw_prob_one]
    linarith

section BlockSampling

variable {A I K : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Fintype K]

/-- The mean of the mixed signed flag is the normalized quadrature of the encoded elements. -/
theorem mixedBlock_mean (p : FinDist K) (zero : A) (ψ : QState I) (hψ : Normalized ψ)
    (U : K → Matrix (A × I) (A × I) ℂ) (hU : ∀ k, HasUnitary (U k))
    (G : K → Matrix I I ℂ) (α : ℝ) (hα : 0 < α)
    (hblock : ∀ k i j, U k (zero, i) (zero, j) = (α : ℂ)⁻¹ * G k i j) :
    let law := mixedFlagLaw p U hU (workZero zero ψ) (normalized_tensorState (normalized_ket zero) hψ)
    α * (law.prob 0 - law.prob 1) = ∑ k, p.prob k * (Inner ψ (ApplyGate (G k) ψ)).re := by
  change α * ((∑ k, p.prob k * flagWeight (U k) (workZero zero ψ) false) -
    (∑ k, p.prob k * flagWeight (U k) (workZero zero ψ) true)) = _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_sub, mul_left_comm, block_readout zero (U k) (G k) α hα ψ (hblock k)]

/-- Independent single-flag shots give an absolute Hoeffding tail for the scaled quadrature. -/
theorem mixedBlock_hoeffding (p : FinDist K) (zero : A) (ψ : QState I) (hψ : Normalized ψ)
    (U : K → Matrix (A × I) (A × I) ℂ) (hU : ∀ k, HasUnitary (U k))
    (G : K → Matrix I I ℂ) (α C ε : ℝ) (hα : 0 < α) (hC : 0 < C) (hε : 0 < ε)
    (hblock : ∀ k i j, U k (zero, i) (zero, j) = (α : ℂ)⁻¹ * G k i j)
    (J : ℕ) (hJ : 0 < J) :
    let law := mixedFlagLaw p U hU (workZero zero ψ) (normalized_tensorState (normalized_ket zero) hψ)
    eventMass (independent (fun _ : Fin J => law)) (fun ω => ε ≤
      |C ^ 2 * α * FinDist.avg signOutcome ω -
        C ^ 2 * ∑ k, p.prob k * (Inner ψ (ApplyGate (G k) ψ)).re|) ≤
      2 * Real.exp (-(J : ℝ) * (ε / (C ^ 2 * α)) ^ 2 / 2) := by
  dsimp only
  let law := mixedFlagLaw p U hU (workZero zero ψ) (normalized_tensorState (normalized_ket zero) hψ)
  let μ := law.prob 0 - law.prob 1
  have hsum : law.prob 0 + law.prob 1 = 1 := by
    simpa only [Fin.sum_univ_two] using law.sum_one
  have hμ : |μ| ≤ 1 := by
    dsimp [μ]
    exact abs_le.mpr ⟨by linarith [law.nonneg 0], by linarith [law.nonneg 1]⟩
  have ht : C ^ 2 * ∑ k, p.prob k * (Inner ψ (ApplyGate (G k) ψ)).re = C ^ 2 * α * μ := by
    rw [← mixedBlock_mean p zero ψ hψ U hU G α hα hblock]
    change C ^ 2 * (α * μ) = _
    ring
  have hscale : 0 < C ^ 2 * α := by positivity
  calc
    _ ≤ eventMass (independent (fun _ : Fin J => law)) (fun ω =>
        ε / (C ^ 2 * α) ≤ |weightedSum (fun _ : Fin J => (1 : ℝ) / J)
          (fun _ => signOutcome) ω - μ|) := by
      apply eventMass_mono
      intro ω hω
      rw [weightedSum_eq_avg, div_le_iff₀ hscale]
      rw [ht, ← mul_sub, abs_mul, abs_of_pos hscale] at hω
      simpa only [mul_comm] using hω
    _ ≤ _ := by
      rw [finite_flagLaw_eq law hμ]
      exact hadamard_hoeffding hJ μ hμ _ (div_pos hε hscale)

/-- Actual block readout and independently sampled coefficient pairs estimate the finite LCHS observable. -/
theorem quadrature_readout (c : K → ℝ) (hc : ∀ k, 0 ≤ c k) (hC : 0 < ∑ k, c k)
    (zero : A) (ψ : QState I) (hψ : Normalized ψ)
    (U : K × K → Matrix (A × I) (A × I) ℂ) (hU : ∀ x, HasUnitary (U x))
    (G : K × K → Matrix I I ℂ) (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (hblock : ∀ x i j, U x (zero, i) (zero, j) = (α : ℂ)⁻¹ * G x i j)
    (J : ℕ) (hJ : 0 < J) :
    let C := ∑ k, c k
    let p := coefficientPairLaw (coefficientLaw c hc hC)
    let law := mixedFlagLaw p U hU (workZero zero ψ) (normalized_tensorState (normalized_ket zero) hψ)
    eventMass (independent (fun _ : Fin J => law)) (fun ω => ε ≤
      |C ^ 2 * α * FinDist.avg signOutcome ω -
        ∑ x : K × K, c x.1 * c x.2 * (Inner ψ (ApplyGate (G x) ψ)).re|) ≤
      2 * Real.exp (-(J : ℝ) * (ε / (C ^ 2 * α)) ^ 2 / 2) := by
  dsimp only
  rw [← coefficientQuadrature_eq c hc hC (fun x => (Inner ψ (ApplyGate (G x) ψ)).re)]
  exact mixedBlock_hoeffding _ zero ψ hψ U hU G α _ ε hα hC hε hblock J hJ

end BlockSampling

end Qatlib.Papers.LCHamSim23
