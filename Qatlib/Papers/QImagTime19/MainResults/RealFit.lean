/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterIdentity
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real least squares for the QITE infinitesimal update

The directions in Eq. (8) of [QImagTime19] are minus i times the
generators acting on the current state. The real linear coefficient
printed in Eqs. (12) and (14) enters the squared residual with a minus
sign. This gives the positive right side in the corrected Eq. (13).
Orthogonal projection gives a minimizer for any finite family, including
dependent generators. The result concerns the linearized objective.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.RealFit

open Matrix

variable {I J : Type*} [Fintype I]

/-- Infinitesimal action of generator j as prescribed in Eq. (8). -/
def direction (P : J → Matrix I I ℂ) (ψ : State I) (j : J) : State I :=
  (-Complex.I) • act (P j) ψ

/-- Complex Gram matrix of the images of the input under the generators. -/
def gram (P : J → Matrix I I ℂ) (ψ : State I) : Matrix J J ℂ :=
  Matrix.of fun i j => inner ℂ (act (P i) ψ) (act (P j) ψ)

/-- The real value b in Eqs. (12) and (14), for target displacement Δ. -/
def rhs (P : J → Matrix I I ℂ) (ψ Δ : State I) (i : J) : ℝ :=
  -2 * (inner ℂ (act (P i) ψ) Δ).im

/-- The real symmetric part S + Sᵀ for this complex Gram matrix. -/
def system (P : J → Matrix I I ℂ) (ψ : State I) : Matrix J J ℝ :=
  Matrix.of fun i j => 2 * (gram P ψ i j).re

/-- The expression for S in Eq. (11) uses the adjoint on the first factor. -/
theorem gram_entry (P : J → Matrix I I ℂ) (ψ : State I) (i j : J) :
    gram P ψ i j = inner ℂ ψ (act ((P i)ᴴ * P j) ψ) := by
  rw [act_mul, ← FilterIdentity.move]
  rfl

private theorem printed (z : ℂ) :
    ((-2 * z.im : ℝ) : ℂ) = Complex.I * z - Complex.I * star z := by
  apply Complex.ext <;> simp
  ring

private theorem symmetric (z : ℂ) :
    ((2 * z.re : ℝ) : ℂ) = z + star z := by
  apply Complex.ext <;> simp
  ring

private theorem inner_real (x y : State I) :
    inner ℝ x y = (inner ℂ x y).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => real_inner_eq_re_inner ℂ _ _

/-- Eq. (12) and Eq. (14) agree with each other. -/
theorem rhs_entry (P : J → Matrix I I ℂ) (ψ Δ : State I) (i : J) :
    (rhs P ψ Δ i : ℂ) = Complex.I * inner ℂ ψ (act (P i)ᴴ Δ) -
      Complex.I * inner ℂ Δ (act (P i) ψ) := by
  rw [← FilterIdentity.move, ← inner_conj_symm Δ (act (P i) ψ)]
  exact printed _

/-- Each entry of the symmetrized Gram matrix is real. -/
theorem system_entry (P : J → Matrix I I ℂ) (ψ : State I) (i j : J) :
    (system P ψ i j : ℂ) = (gram P ψ + (gram P ψ)ᵀ) i j := by
  simp only [system, gram, Matrix.of_apply, Matrix.add_apply, Matrix.transpose_apply]
  rw [← inner_conj_symm (act (P j) ψ) (act (P i) ψ)]
  exact symmetric _

/-- The sign follows from conjugate linearity of the first inner argument. -/
theorem rhs_direction (P : J → Matrix I I ℂ) (ψ Δ : State I) (i : J) :
    rhs P ψ Δ i = 2 * inner ℝ (direction P ψ i) Δ := by
  rw [inner_real, direction, inner_smul_left]
  simp [rhs]

/-- The tangent directions have the real part of the same Gram matrix. -/
theorem direction_inner (P : J → Matrix I I ℂ) (ψ : State I) (i j : J) :
    inner ℝ (direction P ψ i) (direction P ψ j) = (gram P ψ i j).re := by
  rw [inner_real, direction, direction, inner_smul_left, inner_smul_right]
  simp [gram, ← mul_assoc]

variable [Fintype J]

/-- Map the real generator coefficients to their tangent vector. -/
def synthesis (P : J → Matrix I I ℂ) (ψ : State I) : (J → ℝ) →ₗ[ℝ] State I where
  toFun a := ∑ i, a i • direction P ψ i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, smul_smul]

/-- The squared residual of the paper's real least-squares problem. -/
def loss (P : J → Matrix I I ℂ) (ψ Δ : State I) (a : J → ℝ) : ℝ :=
  ‖Δ - synthesis P ψ a‖ ^ 2

/-- The quadratic objective, with a minus sign before the printed b. -/
theorem expansion (P : J → Matrix I I ℂ) (ψ Δ : State I) (a : J → ℝ) :
    loss P ψ Δ a = ‖Δ‖ ^ 2 - (∑ i, a i * rhs P ψ Δ i) +
      ∑ i, ∑ j, a i * a j * (gram P ψ i j).re := by
  rw [loss, norm_sub_sq_real, real_inner_comm _ Δ, ← real_inner_self_eq_norm_sq (synthesis P ψ a)]
  change _ - 2 * inner ℝ (∑ i, a i • direction P ψ i) Δ +
    inner ℝ (∑ i, a i • direction P ψ i) (∑ i, a i • direction P ψ i) = _
  simp only [sum_inner, real_inner_smul_left]
  simp only [inner_sum, real_inner_smul_right,
    Finset.mul_sum, rhs_direction, direction_inner]
  congr 2
  · exact Finset.sum_congr rfl fun i _ => by ring
  · funext i
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The corrected normal equations express orthogonality of the residual. -/
theorem normal_iff (P : J → Matrix I I ℂ) (ψ Δ : State I) (a : J → ℝ) :
    system P ψ *ᵥ a = rhs P ψ Δ ↔
    ∀ i, inner ℝ (direction P ψ i) (Δ - synthesis P ψ a) = 0 := by
  have h (i : J) : (system P ψ *ᵥ a) i =
      2 * inner ℝ (direction P ψ i) (synthesis P ψ a) := by
    change (∑ j, system P ψ i j * a j) =
      2 * inner ℝ _ (∑ j, a j • direction P ψ j)
    simp only [inner_sum, real_inner_smul_right, Finset.mul_sum, direction_inner, system,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [h, rhs_direction, inner_sub_right]
  constructor <;> intro he <;> linarith

/-- Orthogonal projection supplies a real solution even with a singular Gram matrix. -/
theorem solvable (P : J → Matrix I I ℂ) (ψ Δ : State I) :
    ∃ a : J → ℝ, system P ψ *ᵥ a = rhs P ψ Δ := by
  classical
  let K := LinearMap.range (synthesis P ψ)
  have hm : K.starProjection Δ ∈ K := (K.orthogonalProjectionOnto Δ).property
  obtain ⟨a,ha⟩ := LinearMap.mem_range.mp hm
  refine ⟨a,(normal_iff P ψ Δ a).mpr ?_⟩
  intro i
  have hi : direction P ψ i ∈ K := by
    refine ⟨fun j => if i = j then 1 else 0,?_⟩
    change ∑ j, (if i = j then (1:ℝ) else 0) • direction P ψ j = _
    simp [ite_smul]
  rw [ha]
  exact (K.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal Δ) _ hi

/-- An exact solution has a Pythagorean excess-loss formula for every trial vector. -/
theorem excess (P : J → Matrix I I ℂ) (ψ Δ : State I) {a : J → ℝ}
    (ha : system P ψ *ᵥ a = rhs P ψ Δ) (b : J → ℝ) :
    loss P ψ Δ b = loss P ψ Δ a + ‖synthesis P ψ b - synthesis P ψ a‖ ^ 2 := by
  have hr := (normal_iff _ _ _ _).mp ha
  have hz : inner ℝ (synthesis P ψ b - synthesis P ψ a) (Δ - synthesis P ψ a) = 0 := by
    rw [← map_sub]
    change inner ℝ (∑ i, (b - a) i • direction P ψ i) _ = _
    simp [sum_inner, real_inner_smul_left, hr]
  rw [loss, loss, show Δ - synthesis P ψ b =
    (Δ - synthesis P ψ a) - (synthesis P ψ b - synthesis P ψ a) by abel,
    norm_sub_sq_real, real_inner_comm, hz]
  ring

/-- A vector minimizes the original residual exactly when it solves
(S + Sᵀ)a = b. No independence of the generators is required. -/
theorem minimizer_iff (P : J → Matrix I I ℂ) (ψ Δ : State I) (a : J → ℝ) :
    (∀ b, loss P ψ Δ a ≤ loss P ψ Δ b) ↔ system P ψ *ᵥ a = rhs P ψ Δ := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := solvable P ψ Δ
    have hfit : synthesis P ψ a = synthesis P ψ b := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      nlinarith [h b, excess P ψ Δ hb a, norm_nonneg (synthesis P ψ a - synthesis P ψ b)]
    rw [normal_iff, hfit]
    exact (normal_iff _ _ _ _).mp hb
  · intro ha b
    rw [excess P ψ Δ ha b]
    exact le_add_of_nonneg_right (sq_nonneg _)

end Qatlib.Papers.QImagTime19.MainResults.RealFit
