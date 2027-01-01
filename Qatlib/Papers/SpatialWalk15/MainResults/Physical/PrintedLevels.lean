/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LevelVectors
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalization and both eigenpairs in equations 55 and 56

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- The paper's coefficient μ with a signed diagonal detuning. -/
def mixing (n : ℕ) (δ : ℝ) := δ/2 + frequency n δ

/-- The common normalization κ. -/
def kappa (n : ℕ) (δ : ℝ) := Real.sqrt (mixing n δ ^ 2 + 1/(n:ℝ))

/-- Equation 55 in the exact orthogonal effective basis. -/
def upperState (n : ℕ) (δ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  ((kappa n δ:ℂ)⁻¹) • plane (ket 0) (ket 1) (ρ n) (-mixing n δ)

/-- Equation 56 in the same basis. -/
def lowerState (n : ℕ) (δ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  ((kappa n δ:ℂ)⁻¹) • plane (ket 0) (ket 1) (mixing n δ) (ρ n)

/-- The normalization never vanishes on a nonempty instance. -/
theorem kappa_pos (hn : 0 < n) (δ : ℝ) : 0 < kappa n δ := by
  unfold kappa
  positivity

/-- The upper printed vector is a normalized eigenvector in this
model. Its energy includes the common shift. -/
theorem equation_55 (hn : 0 < n) (δ : ℝ) :
    ‖upperState n δ‖ = 1 ∧ op (reduced n δ) (upperState n δ) =
      ((midpointEnergy δ + frequency n δ:ℝ):ℂ) • upperState n δ := by
  apply recover_level ((reduced_columns n δ).upper (frequency_sq n δ)) _ (kappa_pos hn δ)
  rw [plane_norm (ket_norm _) (ket_norm _) (by simp [read_ket,ket_at]),neg_sq,
    rho_sq,add_comm,kappa,mixing]

/-- The lower printed vector is also exact for the orthogonal model. -/
theorem equation_56 (hn : 0 < n) (δ : ℝ) :
    ‖lowerState n δ‖ = 1 ∧ op (reduced n δ) (lowerState n δ) =
      ((midpointEnergy δ - frequency n δ:ℝ):ℂ) • lowerState n δ := by
  rw [sub_eq_add_neg]
  apply recover_level ((reduced_columns n δ).lower (frequency_sq n δ)) _ (kappa_pos hn δ)
  rw [plane_norm (ket_norm _) (ket_norm _) (by simp [read_ket,ket_at]),rho_sq,kappa,mixing]

/-- Direct orthogonality of the two printed rays. -/
theorem printed_orthogonal (n : ℕ) (δ : ℝ) : ⟪lowerState n δ,upperState n δ⟫_ℂ = 0 := by
  simp only [lowerState,upperState,plane,inner_smul_left,inner_smul_right,inner_add_left,
    inner_add_right,read_ket,ket_at,Complex.ofReal_neg,Complex.conj_ofReal]
  norm_num
  right
  ring

/-- The difference of the two energies is twice the printed Ω. -/
theorem reduced_gap (n : ℕ) (δ : ℝ) :
    (midpointEnergy δ + frequency n δ) - (midpointEnergy δ - frequency n δ) =
      2 * frequency n δ := by ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
