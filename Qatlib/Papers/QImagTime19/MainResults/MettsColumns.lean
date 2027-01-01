/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterIdentity
public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Trajectory

/-!
# Exact thermal columns for QMETTS

Equations (64)–(65) of arXiv:1901.07653v3 recall the METTS identity.
We use the paper's normalized imaginary-time step for the exact filter,
in any orthonormal preparation basis. The observable can be evaluated on
separate preparations of the filtered state, without a disturbance model.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.MettsColumns

open Matrix FilterScale

variable {ι : Type*} [Fintype ι]

/-- Vector in column i of the preparation matrix. -/
def vector (U : Matrix ι ι ℂ) (i : ι) : State ι :=
  (EuclideanSpace.equiv ι ℂ).symm (U.col i)

/-- Acting on a column is the same as multiplying the whole preparation matrix. -/
theorem vector_mul (A U : Matrix ι ι ℂ) (i : ι) :
    vector (A * U) i = act A (vector U i) := by
  ext j
  simp [vector, act, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- A diagonal entry of the transformed observable is a column expectation. -/
theorem expectation (U A : Matrix ι ι ℂ) (i : ι) :
    inner ℂ (vector U i) (act A (vector U i)) = (Uᴴ * (A * U)) i i := by
  rw [← vector_mul, EuclideanSpace.inner_eq_star_dotProduct]
  simp [vector, Matrix.mul_apply, dotProduct, mul_comm]

variable [DecidableEq ι]
variable {H U : Matrix ι ι ℂ}

/-- The columns of a unitary are unit vectors. -/
theorem vector_norm (hU : U ∈ unitaryGroup ι ℂ) (i : ι) : ‖vector U i‖ = 1 := by
  have h := expectation U 1 i
  have hu : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  rw [act_one, one_mul, hu, Matrix.one_apply_eq, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖vector U i‖ ^ 2 = 1 := by
    change (‖vector U i‖ : ℂ) ^ 2 = 1 at h
    rw [← Complex.ofReal_pow] at h
    simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h
  nlinarith [norm_nonneg (vector U i)]

/-- Preparation weights P_i, computed before normalizing the half-time filter. -/
def mass (H : Matrix ι ι ℂ) (β : ℝ) (U : Matrix ι ι ℂ) (i : ι) : ℝ :=
  weight H (β / 2) (vector U i)

/-- The exact filtered state at inverse temperature β. -/
def sample (H : Matrix ι ι ℂ) (β : ℝ) (U : Matrix ι ι ℂ) (i : ι) : State ι :=
  imaginaryStep H (β / 2) (vector U i)

/-- Every column has positive weight at finite inverse temperature. -/
theorem mass_pos (H : Matrix ι ι ℂ) (β : ℝ) (hU : U ∈ unitaryGroup ι ℂ) (i : ι) :
    0 < mass H β U i := weight_pos _ _ (vector_norm hU i)

/-- These states have unit norm, including in degenerate spectra. -/
theorem sample_norm (H : Matrix ι ι ℂ) (β : ℝ) (hU : U ∈ unitaryGroup ι ℂ) (i : ι) :
    ‖sample H β U i‖ = 1 := norm_imaginaryStep_eq_one (vector_norm hU i)

/-- The weight is the diagonal entry of the full Gibbs operator in this basis. -/
theorem mass_eq (hH : H.IsHermitian) (β : ℝ) (U : Matrix ι ι ℂ) (i : ι) :
    (mass H β U i : ℂ) = (Uᴴ * (filterOp H β * U)) i i := by
  rw [mass, ← FilterIdentity.weight_eq, expectation, effect,
    (QLanczosBound.Trajectory.hermitian hH _).eq, ← QLanczosBound.Trajectory.filter_add,
    add_halves]

/-- Summing the weights recovers the partition function for every orthonormal basis. -/
theorem mass_sum (hH : H.IsHermitian) (β : ℝ) (hU : U ∈ unitaryGroup ι ℂ) :
    ((∑ i, mass H β U i : ℝ) : ℂ) = (filterOp H β).trace := by
  rw [Complex.ofReal_sum]
  simp_rw [mass_eq hH]
  change (Uᴴ * (filterOp H β * U)).trace = _
  have hu : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hu, mul_one]

/-- The weighted ensemble reproduces the unnormalized Gibbs trace in Eq. (64). -/
theorem weighted (hH : H.IsHermitian) (β : ℝ) (hU : U ∈ unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) :
    ∑ i, (mass H β U i : ℂ) * inner ℂ (sample H β U i) (act A (sample H β U i)) =
      (filterOp H β * A).trace := by
  let X := filterOp H (β / 2) * U
  have hu : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hx : X * Xᴴ = filterOp H β := by
    unfold X
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hu, one_mul,
      (QLanczosBound.Trajectory.hermitian hH _).eq, ← QLanczosBound.Trajectory.filter_add,
      add_halves]
  calc
    _ = (Xᴴ * (A * X)).trace := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hn : act (filterOp H (β / 2)) (vector U i) ≠ 0 := by
        intro he
        have hp := mass_pos H β hU i
        simp [mass, weight, he] at hp
      change _ = (Xᴴ * (A * X)) i i
      rw [← expectation, show vector X i = _ from vector_mul _ _ i]
      exact FilterIdentity.rescale A hn
    _ = _ := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hx, Matrix.trace_mul_comm]

/-- The real partition function. -/
def partition (H : Matrix ι ι ℂ) (β : ℝ) : ℝ := (filterOp H β).trace.re

/-- Normalized preparation law in basis U. -/
def law (H : Matrix ι ι ℂ) (β : ℝ) (U : Matrix ι ι ℂ) (i : ι) : ℝ :=
  mass H β U i / partition H β

/-- Gibbs expectation of an observable A. -/
def thermal (H : Matrix ι ι ℂ) (β : ℝ) (A : Matrix ι ι ℂ) : ℂ :=
  (filterOp H β * A).trace / (filterOp H β).trace

/-- The partition function has no imaginary component. -/
theorem partition_eq (hH : H.IsHermitian) (β : ℝ) :
    (partition H β : ℂ) = (filterOp H β).trace := by
  have h := mass_sum hH β (unitaryGroup ι ℂ).one_mem
  rw [partition, ← h, Complex.ofReal_re]

/-- In equilibrium, Eq. (65) gives the Gibbs expectation in every basis. -/
theorem ensemble (hH : H.IsHermitian) (β : ℝ) (hU : U ∈ unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) :
    ∑ i, (law H β U i : ℂ) * inner ℂ (sample H β U i) (act A (sample H β U i)) =
      thermal H β A := by
  simp_rw [law, Complex.ofReal_div, div_mul_eq_mul_div]
  rw [← Finset.sum_div, weighted hH β hU, partition_eq hH, thermal]

variable [Nonempty ι]

/-- A nonempty finite system has a positive partition function. -/
theorem partition_pos (hH : H.IsHermitian) (β : ℝ) : 0 < partition H β := by
  have hu := (unitaryGroup ι ℂ).one_mem
  rw [partition, ← mass_sum hH β hu, Complex.ofReal_re]
  exact Finset.sum_pos (fun i _ => mass_pos H β hu i) Finset.univ_nonempty

/-- All labels have strictly positive equilibrium probability. -/
theorem law_pos (hH : H.IsHermitian) (β : ℝ) (hU : U ∈ unitaryGroup ι ℂ) (i : ι) :
    0 < law H β U i := div_pos (mass_pos H β hU i) (partition_pos hH β)

/-- The equilibrium law sums to one. -/
theorem law_sum (hH : H.IsHermitian) (β : ℝ) (hU : U ∈ unitaryGroup ι ℂ) :
    ∑ i, law H β U i = 1 := by
  simp_rw [law]
  rw [← Finset.sum_div, div_eq_iff (partition_pos hH β).ne', one_mul, partition,
    ← mass_sum hH β hU, Complex.ofReal_re]

end Qatlib.Papers.QImagTime19.MainResults.MettsColumns
