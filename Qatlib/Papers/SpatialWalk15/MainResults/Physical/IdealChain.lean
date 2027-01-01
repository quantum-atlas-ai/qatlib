/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChainWave
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact matrix evolution in equations (6) and (7)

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

/-- The printed three-site path, including both endpoint zeroes and
the common diagonal −1. -/
def chain (a : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-1, -(a:ℂ), 0; -(a:ℂ), -1, -(a:ℂ); 0, -(a:ℂ), -1]

/-- The ideal chain is Hermitian. -/
theorem chain_hermitian (a : ℝ) : (chain a).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [chain]

/-- The three exact exchange equations in the rotating frame. -/
theorem chain_exact (a : ℝ) :
    ChainTest (shifted (chain a) (-1)) (ket 0) (ket 1) (ket 2) a 0 := by
  unfold ChainTest
  refine ⟨?_,?_,?_⟩ <;> apply norm_le_zero_iff.mpr <;> ext1 i <;>
    rw [shifted_eval,PiLp.add_apply,PiLp.sub_apply,apply_column] <;> fin_cases i <;>
      simp [chain,ket_at]

/-- Exact full trajectory after restoring the physical phase. -/
theorem chain_motion (a : ℝ) (ht : 0 ≤ t) :
    walk (chain a) t (ket 0) =
      phase (-1) t • tripleWave (ket 0) (ket 1) (ket 2) a t := by
  have he := (chain_exact a).evolution (shifted_hermitian (chain_hermitian a) _) ht
  rw [mul_zero,norm_le_zero_iff,sub_eq_zero] at he
  rw [shift_phase _ (-1),he]

/-- The endpoint amplitude has the square of a sine, with a sign and
a common phase. -/
theorem chain_amplitude (a : ℝ) (ht : 0 ≤ t) :
    ⟪ket 2,walk (chain a) t (ket 0)⟫_ℂ =
      -phase (-1) t * ((Real.sin (Real.sqrt 2*a*t/2)^2:ℝ):ℂ) := by
  have h₀ : ⟪ket (2 : Fin 3),ket 0⟫_ℂ = 0 := by simp [read_ket,ket_at]
  have h₁ : ⟪ket (2 : Fin 3),ket 1⟫_ℂ = 0 := by simp [read_ket,ket_at]
  rw [chain_motion a ht,inner_smul_right,triple_end (ket_norm _) h₀ h₁]
  ring

/-- The modulus square gives a fourth power for the exact ideal matrix. -/
theorem chain_probability (a : ℝ) (ht : 0 ≤ t) :
    ‖⟪ket 2,walk (chain a) t (ket 0)⟫_ℂ‖^2 = Real.sin (Real.sqrt 2*a*t/2)^4 := by
  rw [chain_amplitude _ ht,norm_mul,norm_neg,phase_norm,one_mul,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  ring

/-- Perfect transfer is exact at the advertised phase crossing. -/
theorem chain_peak (ht : 0 ≤ t) (he : Real.sqrt 2*a*t = Real.pi) :
    walk (chain a) t (ket 0) = -phase (-1) t • ket 2 := by
  rw [chain_motion a ht,triple_peak _ _ _ he,smul_neg,neg_smul]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
