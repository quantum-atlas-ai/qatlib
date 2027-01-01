/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.PauliFit
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.PulseTrajectory
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Qatlib.Papers.QImagTime19.MainResults.NormWeight
import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.Discriminate.UnitaryExponentialRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic error of a fitted Hermitian pulse

We compare the actual exponential from Eqs. (4)–(8) of
arXiv:1901.07653v3 with the near-identity optimizer in Eq. (35).
The two sign conventions agree after replacing the main-text
generator `A` by `−βA` in `exp(i·/n)`. Unitarity controls the
quadratic error without an exponential in the domain dimension.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open scoped ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D]
open Qatlib.Foundations.PureStateMath (HamiltonianEvolution hamiltonianEvolution_unitary)
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

private theorem quadratic {A : Matrix D D ℂ} (ha : A.IsHermitian) (τ : ℝ) :
    ‖HamiltonianEvolution A τ - 1 + (Complex.I * (τ:ℂ)) • A‖ ≤ τ^2 * ‖A‖^2 / 2 := by
  let d := Fintype.card D
  let e := Fintype.equivFin D
  let f : Matrix D D ℂ ≃⋆ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { Matrix.reindexAlgEquiv ℂ ℂ e with
      map_smul' := fun c X => map_smul (Matrix.reindexAlgEquiv ℂ ℂ e) c X
      map_star' := fun X => (Matrix.conjTranspose_reindex e e X).symm }
  let : NormedAlgebra ℚ (Matrix D D ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hc : Continuous f := (StarAlgEquiv.isometry f).continuous
  have he : f (HamiltonianEvolution A τ) = HamiltonianEvolution (f A) τ := by
    rw [HamiltonianEvolution, NormedSpace.map_exp f hc, map_smul, HamiltonianEvolution]
  have hx : (f A).IsHermitian := ha.reindex e
  have h := Qatlib.Concepts.CopyEvolution.Discriminate.hamiltonian_exponential_lipschitz_and_quadratic
    d (f A) τ hx
  rw [← StarAlgEquiv.norm_map f _, map_add, map_sub, map_smul, he, map_one,
    ← StarAlgEquiv.norm_map f A]
  exact h.2

/-- Changing from the main-text generator to the convention of Eq. (35)
requires both the sign change and the factor of `β`. -/
theorem fit_phase (A : Matrix D D ℂ) (β : ℝ) (n : ℕ) :
    HamiltonianEvolution A (β/n) = pulse n ((-β) • A) := by
  rw [HamiltonianEvolution, pulse, ← Complex.coe_smul, smul_smul,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_natCast]
  congr 2
  ring

variable {ι E : Type} [Fintype ι] [Fintype E] [DecidableEq E] [DecidableEq ι]
    {ψ : State ι} {H A B : Matrix D D ℂ} {τ : ℝ}

/-- Explicit vector error of the tangent approximation on the actual
input. The Hermitian evolution is exact at time zero. -/
theorem tangent_error (e : ι ≃ E × D) (hψ : ‖ψ‖ = 1) (ha : A.IsHermitian) (τ : ℝ) :
    ‖act (lift e (HamiltonianEvolution A τ)) ψ - (ψ + (τ:ℂ) • tangent e ψ A)‖ ≤
      τ^2 * ‖A‖^2 / 2 := by
  have h := (applied_norm e hψ _).trans (quadratic ha τ)
  have ho : applied e ψ 1 = ψ := by rw [applied_eq, lift_one, act_one]
  rw [map_add, map_sub, map_smul, ho, applied_eq e ψ (HamiltonianEvolution A τ)] at h
  rw [tangent, show (τ:ℂ) • (-Complex.I • applied e ψ A) =
    -((Complex.I * (τ:ℂ)) • applied e ψ A) from by rw [smul_smul, ← neg_smul]; congr 1; ring]
  rwa [sub_add_eq_sub_sub, sub_neg_eq_add]

omit [DecidableEq ι] [Fintype E] [Fintype D] [DecidableEq D] in
private theorem linear_error (e : ι ≃ E × D) (ψ Δ : State ι) (A : Matrix D D ℂ) (τ : ℝ) :
    ‖(ψ + (τ:ℂ) • Δ) - (ψ + (τ:ℂ) • tangent e ψ A)‖ =
      |τ| * ‖Δ - tangent e ψ A‖ := by
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- A fitted Hermitian tangent need only beat the reference tangent.
Its finite pulse then competes with the reference pulse at a quadratic
cost, including twice the error in the linear prediction of `φ`. -/
theorem compare_pulses (e : ι ≃ E × D) {Δ φ : State ι} {η : ℝ}
    (hψ : ‖ψ‖ = 1) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hΔ : ‖φ - (ψ + (τ:ℂ) • Δ)‖ ≤ η)
    (hmin : ‖Δ - tangent e ψ A‖ ≤ ‖Δ - tangent e ψ B‖) :
    ‖φ - act (lift e (HamiltonianEvolution A τ)) ψ‖ ≤
      ‖φ - act (lift e (HamiltonianEvolution B τ)) ψ‖ +
        ((‖A‖^2 + ‖B‖^2) * τ^2 / 2 + 2 * η) := by
  let z := ψ + (τ:ℂ) • Δ
  let l := fun X => ψ + (τ:ℂ) • tangent e ψ X
  let u := fun X => act (lift e (HamiltonianEvolution X τ)) ψ
  have hA : ‖l A - u A‖ ≤ τ^2 * ‖A‖^2 / 2 := by
    rw [norm_sub_rev]
    exact tangent_error e hψ ha τ
  have hB : ‖u B - l B‖ ≤ τ^2 * ‖B‖^2 / 2 := tangent_error e hψ hb τ
  have he : ‖z - l A‖ ≤ ‖z - l B‖ := by
    dsimp only [z, l]
    rw [linear_error, linear_error]
    exact mul_le_mul_of_nonneg_left hmin (abs_nonneg _)
  have hi : ‖z - φ‖ ≤ η := by rw [norm_sub_rev]; exact hΔ
  change ‖φ - u A‖ ≤ ‖φ - u B‖ + _
  change ‖φ - z‖ ≤ η at hΔ
  linarith only [hΔ, hi, hA, hB, he,
    norm_sub_le_norm_sub_add_norm_sub φ z (u A), norm_sub_le_norm_sub_add_norm_sub z (l A) (u A),
    norm_sub_le_norm_sub_add_norm_sub z φ (l B), norm_sub_le_norm_sub_add_norm_sub φ (u B) (l B)]

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
