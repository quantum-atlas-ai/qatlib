/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabBounds06.MainResults.Reduction

@[expose] public section

/-!
# The commutator estimate for adiabatic evolution

For the quantitative estimate used in [AharonovEtAl2007Adiabatic], Claim 3.9,
we compare the physical propagator with the adiabatic comparison propagator.
A differentiable solution of the commutator equation turns the integral of the
comparison error into endpoint terms and an integral with an explicit inverse
time factor. This uses the comparison evolution of [JansenRuskaiSeiler2007].
Constructing the commutator solution and bounding its derivative for a
particular gapped Hamiltonian path are separate steps.
-/

set_option autoImplicit false
noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Interval
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Papers.AdiabBounds06.MainResults

namespace Qatlib.Papers.AdiabEquiv04.MainResults

variable {n : ℕ}

/-- A differentiable solution of `[H, X] = [Pdot, P]` gives an exact
integration-by-parts formula for the difference between the wave operator
and the identity. Both propagators are the time-ordered evolutions. -/
theorem wave_operator_commutator_identity
    (τ : ℝ) (H P Pdot X Xdot : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ u, (H u).IsHermitian) (hP : ∀ u, (P u)ᴴ = P u)
    (hPd : ∀ u, (Pdot u)ᴴ = Pdot u)
    (hHc : Continuous H) (hPc : Continuous P) (hPdc : Continuous Pdot) (t : ℝ)
    (hX : ∀ u ∈ Set.uIcc 0 t, HasDerivAt X (Xdot u) u)
    (hXdc : ContinuousOn Xdot (Set.uIcc 0 t))
    (hComm : ∀ u ∈ Set.uIcc 0 t, commutator (H u) (X u) = commutator (Pdot u) (P u)) :
    (Complex.I * (τ : ℂ)) • (waveOperator τ H P Pdot t - 1) =
      X 0 - (UτA τ H P Pdot t)ᴴ * X t * Uτ τ H t +
        ∫ u in (0 : ℝ)..t, (UτA τ H P Pdot u)ᴴ *
          (Xdot u - commutator (Pdot u) (P u) * X u) * Uτ τ H u := by
  let U := Uτ τ H
  let W := UτA τ H P Pdot
  let A := realGenerator τ H
  let B := adiGenerator τ H P Pdot
  let C := fun u => Pdot u * P u - P u * Pdot u
  let q := Complex.I * (τ : ℂ)
  have hCc : Continuous C := by dsimp [C]; fun_prop
  have hAc : Continuous A := by
    change Continuous (fun u => q • H u)
    fun_prop
  have hBc : Continuous B := by
    change Continuous (fun u => q • H u - C u)
    fun_prop
  have hB_eq (u : ℝ) : B u = A u - C u := rfl
  have hU (u : ℝ) : HasDerivAt U (-(A u * U u)) u :=
    orderedEvolution_hasDerivAt A hAc 0 u
  have hW (u : ℝ) : HasDerivAt W (-(B u * W u)) u :=
    orderedEvolution_hasDerivAt B hBc 0 u
  have hBstar (u : ℝ) : (B u)ᴴ = -B u := by
    change (adiGenerator τ H P Pdot u)ᴴ = -adiGenerator τ H P Pdot u
    rw [adiGenerator_eq_I_adiHerm, Matrix.conjTranspose_smul,
      (adiHerm_isHermitian τ H P Pdot hH hP hPd u).eq,
      Complex.star_def, Complex.conj_I, neg_smul]
  have hWstar (u : ℝ) :
      HasDerivAt (fun v => (W v)ᴴ) ((W u)ᴴ * B u) u := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_mul, hBstar u, mul_neg, neg_neg] using (hW u).star
  have hwave (u : ℝ) : HasDerivAt (fun v => (W v)ᴴ * U v)
      (-((W u)ᴴ * C u * U u)) u := by
    convert (hWstar u).mul (hU u) using 1
    rw [hB_eq u]
    noncomm_ring
  have hscaled (u : ℝ) (hu : u ∈ Set.uIcc 0 t) :
      A u * X u - X u * A u = q • C u := by
    change (q • H u) * X u - X u * (q • H u) = q • C u
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    exact congrArg (q • ·) (hComm u hu)
  have hcorrection (u : ℝ) (hu : u ∈ Set.uIcc 0 t) :
      HasDerivAt (fun v => (W v)ᴴ * X v * U v)
      ((W u)ᴴ * (q • C u + Xdot u - C u * X u) * U u) u := by
    convert ((hWstar u).mul (hX u hu)).mul (hU u) using 1
    simp only [Pi.mul_apply]
    rw [hB_eq u, ← hscaled u hu]
    noncomm_ring
  have hder (u : ℝ) (hu : u ∈ Set.uIcc 0 t) : HasDerivAt
      (fun v => (W v)ᴴ * X v * U v + q • ((W v)ᴴ * U v))
      ((W u)ᴴ * (Xdot u - C u * X u) * U u) u := by
    convert (hcorrection u hu).add ((hwave u).const_smul q) using 1
    rw [smul_neg, ← Matrix.smul_mul, ← Matrix.mul_smul]
    noncomm_ring
  have hUc : Continuous U := continuous_iff_continuousAt.mpr (fun u => (hU u).continuousAt)
  have hWc : Continuous (fun u => (W u)ᴴ) :=
    continuous_iff_continuousAt.mpr (fun u => (hWstar u).continuousAt)
  have hXc : ContinuousOn X (Set.uIcc 0 t) :=
    fun u hu => (hX u hu).continuousAt.continuousWithinAt
  have hGc : ContinuousOn (fun u => (W u)ᴴ * (Xdot u - C u * X u) * U u) (Set.uIcc 0 t) :=
    (hWc.continuousOn.mul (hXdc.sub (hCc.continuousOn.mul hXc))).mul hUc.continuousOn
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := t) hder hGc.intervalIntegrable
  have hU0 : U 0 = 1 := orderedEvolution_self A 0
  have hW0 : W 0 = 1 := orderedEvolution_self B 0
  simp only [hU0, hW0, Matrix.conjTranspose_one, one_mul, mul_one] at hint
  change q • ((W t)ᴴ * U t - 1) =
    X 0 - (W t)ᴴ * X t * U t + ∫ u in (0 : ℝ)..t, (W u)ᴴ * (Xdot u - C u * X u) * U u
  rw [hint, smul_sub]
  abel

/-- Multiplication by the adjoint of a unitary on the left and a unitary on
the right does not increase the matrix operator norm. -/
private theorem unitary_sandwich_norm_le (W X U : Matrix (Fin n) (Fin n) ℂ)
    (hW : W ∈ unitaryGroup (Fin n) ℂ) (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    ‖Wᴴ * X * U‖ ≤ ‖X‖ := by
  have hWn : ‖Wᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact l2_norm_unitary_le_one hW
  have hl : ‖Wᴴ * X‖ ≤ ‖X‖ := (norm_mul_le _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right hWn (norm_nonneg X))
  calc
    ‖Wᴴ * X * U‖ ≤ ‖Wᴴ * X‖ * ‖U‖ := norm_mul_le _ _
    _ ≤ ‖X‖ * 1 := mul_le_mul hl (l2_norm_unitary_le_one hU) (norm_nonneg _) (norm_nonneg _)
    _ = ‖X‖ := mul_one _

/-- Uniform bounds on the commutator solution, its derivative and the
projection commutator give a quantitative inverse-time bound for the wave
operator on the specified interval. -/
theorem wave_operator_norm_le_of_commutator
    (τ : ℝ) (hτ : τ ≠ 0) (H P Pdot X Xdot : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ u, (H u).IsHermitian) (hP : ∀ u, (P u)ᴴ = P u)
    (hPd : ∀ u, (Pdot u)ᴴ = Pdot u)
    (hHc : Continuous H) (hPc : Continuous P) (hPdc : Continuous Pdot) (t M D K : ℝ)
    (hX : ∀ u ∈ Set.uIcc 0 t, HasDerivAt X (Xdot u) u)
    (hXdc : ContinuousOn Xdot (Set.uIcc 0 t))
    (hComm : ∀ u ∈ Set.uIcc 0 t, commutator (H u) (X u) = commutator (Pdot u) (P u))
    (ht : 0 ≤ t)
    (hM : ∀ u ∈ Set.Icc 0 t, ‖X u‖ ≤ M)
    (hD : ∀ u ∈ Set.Icc 0 t, ‖Xdot u‖ ≤ D)
    (hK : ∀ u ∈ Set.Icc 0 t, ‖commutator (Pdot u) (P u)‖ ≤ K) :
    ‖waveOperator τ H P Pdot t - 1‖ ≤ (2 * M + t * (D + K * M)) / |τ| := by
  let U := Uτ τ H
  let W := UτA τ H P Pdot
  let C := fun u => commutator (Pdot u) (P u)
  have hUn (u : ℝ) := Uτ_mem_unitary τ H hH hHc u
  have hWn (u : ℝ) := UτA_mem_unitary τ H P Pdot hH hP hPd hHc hPc hPdc u
  have hint :
      ‖∫ u in (0 : ℝ)..t, (W u)ᴴ * (Xdot u - C u * X u) * U u‖ ≤ (D + K * M) * t := by
    have hpoint (u : ℝ) (hu : u ∈ Set.uIoc 0 t) :
        ‖(W u)ᴴ * (Xdot u - C u * X u) * U u‖ ≤ D + K * M := by
      have hmem := Set.uIoc_subset_uIcc hu
      rw [Set.uIcc_of_le ht] at hmem
      refine (unitary_sandwich_norm_le (W u) _ (U u) (hWn u) (hUn u)).trans ?_
      have hprod : ‖C u * X u‖ ≤ K * M := (norm_mul_le _ _).trans
        (mul_le_mul (hK u hmem) (hM u hmem) (norm_nonneg _)
          ((norm_nonneg _).trans (hK u hmem)))
      exact (norm_sub_le _ _).trans (add_le_add (hD u hmem) hprod)
    simpa only [sub_zero, abs_of_nonneg ht] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  have hb : ‖X 0 - (W t)ᴴ * X t * U t‖ ≤ M + M := by
    refine (norm_sub_le _ _).trans (add_le_add (hM 0 ⟨le_rfl, ht⟩) ?_)
    exact (unitary_sandwich_norm_le (W t) (X t) (U t) (hWn t) (hUn t)).trans (hM t ⟨ht, le_rfl⟩)
  have hq : ‖Complex.I * (τ : ℂ)‖ = |τ| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (le_div_iff₀ (abs_pos.mpr hτ)).2
  rw [mul_comm ‖waveOperator τ H P Pdot t - 1‖ |τ|, ← hq, ← norm_smul,
    wave_operator_commutator_identity τ H P Pdot X Xdot hH hP hPd hHc hPc hPdc t hX hXdc hComm]
  change ‖X 0 - (W t)ᴴ * X t * U t + ∫ u in (0 : ℝ)..t, (W u)ᴴ *
    (Xdot u - C u * X u) * U u‖ ≤ 2 * M + t * (D + K * M)
  refine (norm_add_le _ _).trans ((add_le_add hb hint).trans ?_)
  rw [← two_mul, mul_comm (D + K * M) t]

end Qatlib.Papers.AdiabEquiv04.MainResults
