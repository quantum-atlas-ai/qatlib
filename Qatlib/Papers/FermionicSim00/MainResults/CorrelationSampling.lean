/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FermionicSim00.MainResults.AncillaInnerProduct
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfaces

@[expose] public section

/-!
# Finite sampling of the controlled correlation measurement

[OrtizEtAl2001], Section III.C, reads the real and imaginary parts of a
correlation by separate Pauli measurements of the ancilla. For a pure system
state, the two basis outcomes below come from the actual controlled circuit.
We form the independent product of those Born laws and bound the error of
the sum of the sample means.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

namespace Qatlib.Papers.FermionicSim00.MainResults

open Matrix
open scoped BigOperators Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FermionicSim00.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {n : ℕ}

/-- The relative phase for X readout (false) or Y readout (true). -/
def readoutPhase (imaginary : Bool) : ℂ := if imaginary then -Complex.I else 1

/-- The amplitude at the selected Pauli readout outcome. Outcome zero has
eigenvalue +1, and outcome one has eigenvalue -1. -/
def readoutAmplitude (imaginary : Bool) (u v : QState (Reg n)) (a : Fin 2) (z : Reg n) : ℂ :=
  (u z + (if a = 0 then 1 else -1) * readoutPhase imaginary * v z) / 2

/-- The ancilla change of basis that sends the two Pauli eigenvectors to the
computational basis. -/
def readoutBasis (imaginary : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • !![1, readoutPhase imaginary; 1, -readoutPhase imaginary]

/-- The reduced amplitude formula is the action of the actual two-branch source
operator followed by the ancilla basis change. -/
theorem readout_amplitude_eq_circuit (imaginary : Bool)
    (U V : Matrix (Reg n) (Reg n) ℂ) (ψ : QState (Reg n)) (a : Fin 2) (z : Reg n) :
    let init : QState (Fin 2 × Reg n) := fun p => (Real.sqrt 2 : ℂ)⁻¹ * ψ p.2
    let control := controlledUV U V
    (readoutBasis imaginary ⊗ₖ (1 : Matrix (Reg n) (Reg n) ℂ)).mulVec
      (control.mulVec init) (a, z) =
      readoutAmplitude imaginary (U.mulVec ψ) (V.mulVec ψ) a z := by
  let r := (Real.sqrt 2 : ℂ)⁻¹
  let init : QState (Fin 2 × Reg n) := fun p => r * ψ p.2
  have hcontrol (b : Fin 2) (y : Reg n) :
      (controlledUV U V).mulVec init (b, y) =
        r * (if b = 0 then U.mulVec ψ y else V.mulVec ψ y) := by
    fin_cases b <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, controlledUV,
        init, Finset.mul_sum, mul_left_comm]
  change (∑ p : Fin 2 × Reg n,
    (readoutBasis imaginary ⊗ₖ (1 : Matrix (Reg n) (Reg n) ℂ)) (a, z) p *
      (controlledUV U V).mulVec init p) = _
  simp only [Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one]
  have hr : r * r = (2 : ℂ)⁻¹ := inv_sqrt2_mul_self
  fin_cases a <;>
    simp [Fin.sum_univ_two, hcontrol, readoutBasis, readoutAmplitude, ← (show r = (Real.sqrt 2 : ℂ)⁻¹ from rfl),
      div_eq_mul_inv, ← hr] <;> ring

/-- The actual probability of a specified ancilla outcome after summing over
the unobserved system outcomes. -/
def outcomeMass (imaginary : Bool) (u v : QState (Reg n)) (a : Fin 2) : ℝ :=
  ∑ z, ‖readoutAmplitude imaginary u v a z‖ ^ 2

private theorem outcome_sum_point (axis : Bool) (u v : QState (Reg n)) (z : Reg n) :
    ‖readoutAmplitude axis u v 0 z‖ ^ 2 + ‖readoutAmplitude axis u v 1 z‖ ^ 2 =
      (‖u z‖ ^ 2 + ‖v z‖ ^ 2) / 2 := by
  cases axis <;>
    norm_num [readoutAmplitude, readoutPhase, norm_div, div_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;>
    ring

private theorem outcome_diff_point (axis : Bool) (u v : QState (Reg n)) (z : Reg n) :
    ‖readoutAmplitude axis u v 0 z‖ ^ 2 - ‖readoutAmplitude axis u v 1 z‖ ^ 2 =
      if axis then ((starRingEnd ℂ (u z)) * v z).im else ((starRingEnd ℂ (u z)) * v z).re := by
  cases axis <;>
    norm_num [readoutAmplitude, readoutPhase, norm_div, div_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- The binary law obtained from the actual Born readout on two normalized
branches. -/
def outcomeLaw (axis : Bool) (u v : QState (Reg n)) (hu : Normalized u) (hv : Normalized v) :
    FinDist (Fin 2) where
  prob := outcomeMass axis u v
  nonneg a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  sum_one := by
    rw [Fin.sum_univ_two, outcomeMass, outcomeMass, ← Finset.sum_add_distrib]
    simp_rw [outcome_sum_point]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hu, hv]
    norm_num

/-- The signed value recorded for a Pauli eigenvalue. -/
def eigenvalue (a : Fin 2) : ℝ := if a = 0 then 1 else -1

/-- Real or imaginary part of the exact inner-product signal. -/
def quadrature (axis : Bool) (u v : QState (Reg n)) : ℝ :=
  if axis then (Inner u v).im else (Inner u v).re

/-- The expectation of the finite binary law is the corresponding component
of the source correlation. -/
theorem outcomeLaw_mean (axis : Bool) (u v : QState (Reg n)) (hu : Normalized u)
    (hv : Normalized v) :
    (outcomeLaw axis u v hu hv).expect eigenvalue = quadrature axis u v := by
  change (∑ a : Fin 2, outcomeMass axis u v a * eigenvalue a) = _
  rw [Fin.sum_univ_two]
  have h0 : eigenvalue 0 = 1 := by simp [eigenvalue]
  have h1 : eigenvalue 1 = -1 := by norm_num [eigenvalue]
  simp only [h0, h1, mul_one, mul_neg, ← sub_eq_add_neg]
  unfold outcomeMass
  rw [← Finset.sum_sub_distrib]
  simp_rw [outcome_diff_point]
  cases axis <;> simp [quadrature, inner_apply, Complex.re_sum, Complex.im_sum]

/-- Each actual signed measurement has variance at most one. -/
theorem outcomeLaw_variance (axis : Bool) (u v : QState (Reg n)) (hu : Normalized u)
    (hv : Normalized v) :
    (outcomeLaw axis u v hu hv).variance eigenvalue ≤ 1 := by
  let p := outcomeLaw axis u v hu hv
  change p.variance eigenvalue ≤ 1
  rw [FinDist.variance_eq_expect_sq_sub]
  have hsq : p.expect (fun a => eigenvalue a ^ 2) = 1 := by
    unfold FinDist.expect
    simp only [eigenvalue, apply_ite (fun x : ℝ => x ^ 2), one_pow, neg_sq, ite_self, mul_one]
    exact p.sum_one
  rw [hsq]
  linarith [sq_nonneg (p.expect eigenvalue)]

/-- The first arm for a term of the Heisenberg-picture correlation. -/
def evolvedArm (H A : Matrix (Reg n) (Reg n) ℂ) (t : ℝ) :
    Matrix (Reg n) (Reg n) ℂ :=
  (HamiltonianEvolution H t)ᴴ * Aᴴ * HamiltonianEvolution H t

/-- A Hermitian Hamiltonian and a unitary observable term supply a unitary
first arm. Its overlap with the second arm gives the evolved term times B. -/
theorem evolved_arm_correlation (H A B : Matrix (Reg n) (Reg n) ℂ) (t : ℝ)
    (hH : H.IsHermitian) (hA : A ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    evolvedArm H A t ∈ Matrix.unitaryGroup (Reg n) ℂ ∧
      (evolvedArm H A t)ᴴ * B =
        (HamiltonianEvolution H t)ᴴ * A * HamiltonianEvolution H t * B := by
  let E := HamiltonianEvolution H t
  have hE := hamiltonianEvolution_unitary hH t
  have hestar : Eᴴ ∈ Matrix.unitaryGroup (Reg n) ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hE
  have hastar : Aᴴ ∈ Matrix.unitaryGroup (Reg n) ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hA
  constructor
  · exact (Matrix.unitaryGroup _ _).mul_mem ((Matrix.unitaryGroup _ _).mul_mem hestar hastar) hE
  · simp [evolvedArm, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Independent shots of all operator pairs. The result is a sum of the
per-pair sample means, with the correlation itself as its exact mean.
The variance bound and shot count are for one quadrature. -/
theorem correlation_sampling {J : Type} [Fintype J] [DecidableEq J]
    (axis : Bool) (u v : J → QState (Reg n))
    (hu : ∀ j, Normalized (u j)) (hv : ∀ j, Normalized (v j))
    (K : ℕ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    let p := fun j : J × Fin K => outcomeLaw axis (u j.1) (v j.1) (hu j.1) (hv j.1)
    let E := weightedSum (fun _ : J × Fin K => (K : ℝ)⁻¹) (fun _ => eigenvalue)
    (independent p).expect E = ∑ j, quadrature axis (u j) (v j) ∧
      eventMass (independent p) (fun sample => ε ≤ |E sample - ∑ j, quadrature axis (u j) (v j)|) ≤
        (Fintype.card J : ℝ) / ((K : ℝ) * ε ^ 2) ∧
      Fintype.card (J × Fin K) = Fintype.card J * K := by
  let p := fun j : J × Fin K => outcomeLaw axis (u j.1) (v j.1) (hu j.1) (hv j.1)
  let w := fun _ : J × Fin K => (K : ℝ)⁻¹
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have he : (∑ i : J × Fin K, w i * (p i).expect eigenvalue) =
      ∑ j, quadrature axis (u j) (v j) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp only [w, p, outcomeLaw_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  refine ⟨(independent_weighted_expectation p w (fun _ => eigenvalue)).trans he, ?_, by simp⟩
  have h := independent_weighted_chebyshev p w (fun _ => eigenvalue) ε hε
  rw [he] at h
  apply h.trans
  calc
    _ ≤ (∑ _i : J × Fin K, (K : ℝ)⁻¹ ^ 2) / ε ^ 2 := by
      gcongr
      simpa only [w, mul_one] using
        mul_le_mul_of_nonneg_left (outcomeLaw_variance axis _ _ _ _) (sq_nonneg ((K : ℝ)⁻¹))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      field_simp

end Qatlib.Papers.FermionicSim00.MainResults
