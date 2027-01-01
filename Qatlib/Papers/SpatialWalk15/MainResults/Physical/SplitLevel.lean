/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SquareMotion
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChainClocks
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The centered two-state Hamiltonian for equations 55 through 57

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

/-- Signed energy difference δ. The two diagonal entries are −1
and −1+δ, respectively. The basis is marked, then unmarked. -/
def reduced (n : ℕ) (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-1, -(ρ n:ℂ); -(ρ n:ℂ), -1+(δ:ℂ)]

/-- Mean of the two energies. -/
def midpointEnergy (δ : ℝ) := -1+δ/2

/-- Half of the actual energy gap in the reduced Hamiltonian. -/
def frequency (n : ℕ) (δ : ℝ) := Real.sqrt (δ^2/4+1/(n:ℝ))

/-- Peak probability with the number of vertices as the scale. -/
def contrast (n : ℕ) (δ : ℝ) := 1/(1+(n:ℝ)*δ^2/4)

/-- Self-adjointness of the displayed model. -/
theorem reduced_hermitian (n : ℕ) (δ : ℝ) : (reduced n δ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [reduced]

/-- Centering the diagonal gives opposite detunings. -/
theorem reduced_columns (n : ℕ) (δ : ℝ) :
    TwoColumns (shifted (reduced n δ) (midpointEnergy δ)) (ket 0) (ket 1) (ρ n) (δ/2) := by
  constructor <;> ext1 i <;> rw [shifted_eval,PiLp.sub_apply,apply_column] <;>
    fin_cases i <;> simp [reduced,midpointEnergy,ket_at]
  ring

/-- The half-gap is positive for every positive size. -/
theorem frequency_pos (hn : 0 < n) (δ : ℝ) : 0 < frequency n δ := by
  unfold frequency
  positivity

/-- Squared half-gap. -/
theorem frequency_sq (n : ℕ) (δ : ℝ) : frequency n δ ^ 2 = (δ/2)^2 + ρ n^2 := by
  rw [frequency,Real.sq_sqrt (by positivity),rho_sq]
  ring

/-- The frequency is never smaller than the resonant value. -/
theorem frequency_lower (hn : 0 < n) (δ : ℝ) : ρ n ≤ frequency n δ := by
  have hs := frequency_sq n δ
  nlinarith [sq_nonneg (δ/2),frequency_pos hn δ]

/-- Conversion to the prefactor in terms of the number of vertices n. -/
theorem contrast_eq (hn : 0 < n) (δ : ℝ) :
    (ρ n / frequency n δ)^2 = contrast n δ := by
  rw [div_pow,frequency_sq,rho_sq,contrast]
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp
  ring

/-- Exact continuous-time success probability from the unmarked
coordinate of the orthogonal model. -/
theorem reduced_probability (hn : 0 < n) (δ t : ℝ) :
    ‖⟪ket 0,walk (reduced n δ) t (ket 1)⟫_ℂ‖^2 =
      contrast n δ * Real.sin (frequency n δ * t)^2 := by
  have hu : ⟪ket (0 : Fin 2),ket 1⟫_ℂ = 0 := by simp [read_ket,ket_at]
  rw [(reduced_columns n δ).sine (ket_norm _) hu (frequency_pos hn δ)
    (frequency_sq n δ),contrast_eq hn]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
