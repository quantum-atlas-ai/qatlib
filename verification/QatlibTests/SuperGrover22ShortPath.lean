/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SuperGrover22.MainResults.ShortPathEnergy
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-qubit short-path consumer

The driver is the negative bit flip and the potential is the projection onto the first
computational basis vector. At coupling `5/6` the ground energy is `-3/2` and the
other eigenvalue is `2/3`. The potential support is half of the basis, and the ground
state has nonzero components along both reference and orthogonal directions.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped InnerProductSpace Matrix
open Qatlib.Papers.SuperGrover22.MainResults

namespace QatlibTests.SuperGrover22ShortPath

private abbrev Qubit := EuclideanSpace ℝ (Fin 2)

private def driver : Qubit →L[ℝ] Qubit :=
  (Matrix.toEuclideanLin (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)).toContinuousLinearMap

private def potential : Qubit →L[ℝ] Qubit :=
  (Matrix.toEuclideanLin (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)).toContinuousLinearMap

private def perturbed : Qubit →L[ℝ] Qubit := driver - (5 / 6 : ℝ) • potential

private def reference : Qubit := WithLp.toLp 2 ![√2 / 2, √2 / 2]

private def ground : Qubit := WithLp.toLp 2 ![3 / √13, 2 / √13]

private def excited : Qubit := WithLp.toLp 2 ![2 / √13, -(3 / √13)]

/-- Evaluate the real inner product of two qubit states in computational coordinates. -/
private theorem inner_coords (x y : Qubit) :
    ⟪x, y⟫_ℝ = y 0 * x 0 + y 1 * x 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [Pi.star_apply, star_trivial]

/-- The potential keeps the first coordinate and zeros the second. -/
private theorem potential_coords (x : Qubit) :
    potential x 0 = x 0 ∧ potential x 1 = 0 := by
  change (((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ WithLp.ofLp x) 0 = x 0) ∧
    (((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ WithLp.ofLp x) 1 = 0)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The perturbed Hamiltonian acts by the two-by-two matrix with off-diagonal entries `-1`. -/
private theorem perturbed_coords (x : Qubit) :
    perturbed x 0 = -(5 / 6) * x 0 - x 1 ∧ perturbed x 1 = -x 0 := by
  have hd (i : Fin 2) : driver x i =
      ((!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ WithLp.ofLp x) i := rfl
  change (driver x 0 - (5 / 6 : ℝ) * potential x 0 = _) ∧
    (driver x 1 - (5 / 6 : ℝ) * potential x 1 = _)
  rw [(potential_coords x).1, (potential_coords x).2, hd, hd]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The perturbed matrix is symmetric in the Euclidean inner product. -/
private theorem perturbed_symmetric : perturbed.toLinearMap.IsSymmetric := by
  intro x y
  change ⟪perturbed x, y⟫_ℝ = ⟪x, perturbed y⟫_ℝ
  rw [inner_coords, inner_coords, (perturbed_coords x).1, (perturbed_coords x).2,
    (perturbed_coords y).1, (perturbed_coords y).2]
  ring

/-- The uniform state has squared amplitude one half in either coordinate. -/
private theorem reference_flat (i : Fin 2) : reference i ^ 2 = (Fintype.card (Fin 2) : ℝ)⁻¹ := by
  fin_cases i <;>
    change (√2 / 2 : ℝ) ^ 2 = (Fintype.card (Fin 2) : ℝ)⁻¹ <;>
    norm_num [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- The uniform qubit state has unit Euclidean norm. -/
private theorem reference_unit : ‖reference‖ = 1 := by
  have h : ‖reference‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, reference_flat, reference_flat]
    norm_num
  nlinarith [norm_nonneg reference]

/-- The uniform qubit state is a driver eigenvector with eigenvalue `-1`. -/
private theorem driver_reference : driver reference = -reference := by
  apply WithLp.ofLp_injective 2
  funext i
  change ((!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
    ![√2 / 2, √2 / 2]) i = -(reference i)
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, reference]

/-- The vector of amplitudes `(3,2)/√13` has unit Euclidean norm. -/
private theorem ground_unit : ‖ground‖ = 1 := by
  have h : ‖ground‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (3 / √13 : ℝ) ^ 2 + (2 / √13) ^ 2 = 1
    norm_num [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]
  nlinarith [norm_nonneg ground]

/-- The ground vector has eigenvalue `-3/2` for the perturbed Hamiltonian. -/
private theorem ground_eigen : perturbed ground = (-3 / 2 : ℝ) • ground := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change perturbed ground 0 = (-3 / 2 : ℝ) * ground 0
    rw [(perturbed_coords ground).1]
    change -(5 / 6) * (3 / √13) - 2 / √13 = (-3 / 2 : ℝ) * (3 / √13)
    ring
  · change perturbed ground 1 = (-3 / 2 : ℝ) * ground 1
    rw [(perturbed_coords ground).2]
    change -(3 / √13) = (-3 / 2 : ℝ) * (2 / √13)
    ring

/-- The ground energy is the minimum of the Rayleigh quotient. -/
private theorem ground_min (x : Qubit) (hx : ‖x‖ = 1) :
    (-3 / 2 : ℝ) ≤ ⟪x, perturbed x⟫_ℝ := by
  have hn := EuclideanSpace.real_norm_sq_eq x
  rw [hx, Fin.sum_univ_two] at hn
  rw [inner_coords, (perturbed_coords x).1, (perturbed_coords x).2]
  nlinarith [sq_nonneg (2 * x 0 - 3 * x 1)]

/-- The reference-orthogonal Rayleigh quotient is at least one half. -/
private theorem compression (x : Qubit) (hx : ⟪reference, x⟫_ℝ = 0) :
    (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, perturbed x⟫_ℝ := by
  rw [inner_coords] at hx
  change x 0 * (√2 / 2) + x 1 * (√2 / 2) = 0 at hx
  have hsum : x 0 + x 1 = 0 := by
    apply (mul_eq_zero.mp (show (x 0 + x 1) * (√2 / 2) = 0 by rwa [add_mul])).resolve_right
    positivity
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, inner_coords,
    (perturbed_coords x).1, (perturbed_coords x).2,
    show x 1 = -x 0 by linarith]
  nlinarith [sq_nonneg (x 0)]

/-- The reference-orthogonal quadratic form is nonnegative. -/
private theorem compression_nonneg (x : Qubit) (hx : ⟪reference, x⟫_ℝ = 0) :
    0 ≤ ⟪x, perturbed x⟫_ℝ :=
  (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2).trans (compression x hx)

private def profile (i : Fin 2) : ℝ := if i = 0 then 1 else 0

/-- The scalar profile is exactly the potential in computational coordinates. -/
private theorem diagonal (x : Qubit) (i : Fin 2) : potential x i = profile i * x i := by
  fin_cases i
  · simpa [profile] using (potential_coords x).1
  · simpa [profile] using (potential_coords x).2

/-- Both qubit potential values are in the unit interval. -/
private theorem profile_range (i : Fin 2) : profile i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold profile
  split <;> norm_num [Set.mem_Icc]

/-- The potential is supported on the first computational basis vector. -/
private theorem profile_support (i : Fin 2) (hi : i ∉ ({0} : Finset (Fin 2))) : profile i = 0 := by
  have hi' : i ≠ 0 := by simpa using hi
  simp [profile, hi']

example : (1 / 2 : ℝ) * ‖excited‖ ^ 2 ≤ ⟪excited, perturbed excited⟫_ℝ := by
  apply short_path_excited_energy perturbed reference ground (-3 / 2) (1 / 2)
    ground_unit (by norm_num) ground_eigen perturbed_symmetric
  · exact compression
  · rw [inner_coords]
    change (2 / √13) * (3 / √13) + -(3 / √13) * (2 / √13) = (0 : ℝ)
    ring

example : -1 - (1 / 2 : ℝ) * (5 / 6 + (5 / 6) ^ 2 / 1) ≤ ⟪ground, perturbed ground⟫_ℝ :=
  short_path_uniform_energy_lower_bound driver potential reference {0} profile (5 / 6) 1 (1 / 2)
    reference_unit reference_flat driver_reference perturbed_symmetric diagonal profile_range
    profile_support (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun w hw => by simpa [perturbed] using compression_nonneg w hw) ground ground_unit

example : -1 - (1 / 2 : ℝ) * (5 / 6 + (5 / 6) ^ 2 / 1) ≤ ⟪reference, perturbed reference⟫_ℝ := by
  apply short_path_energy_lower_bound driver potential reference (5 / 6) 1 (1 / 2)
    reference_unit driver_reference perturbed_symmetric (by norm_num) (by norm_num) (by norm_num)
    _ _ (fun w hw => by simpa [perturbed] using compression_nonneg w hw) reference reference_unit
  · rw [inner_coords, (potential_coords reference).1, (potential_coords reference).2]
    rw [zero_mul, add_zero, ← sq, reference_flat]
    norm_num
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, (potential_coords reference).1,
      (potential_coords reference).2]
    rw [reference_flat]
    norm_num

example : -1 - 1 / (1 : ℝ) ^ 3 ≤ (-3 / 2 : ℝ) ∧ (-3 / 2 : ℝ) ≤ -1 := by
  simpa only [Nat.cast_one] using
    small_ground_energy_shift_of_short_path driver potential reference ground {0} profile (5 / 6)
      (-3 / 2) 1 (by norm_num) reference_unit reference_flat driver_reference perturbed_symmetric
      diagonal profile_range profile_support (by norm_num) (by norm_num) (by norm_num)
      (fun w hw => by simpa [perturbed] using compression_nonneg w hw)
      ground_unit ground_eigen ground_min

#print axioms short_path_excited_energy
#print axioms short_path_energy_lower_bound
#print axioms short_path_uniform_energy_lower_bound
#print axioms small_ground_energy_shift_of_short_path

end QatlibTests.SuperGrover22ShortPath
