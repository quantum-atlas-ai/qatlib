/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Order
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Prepared
public import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From Hamiltonian entries to the error of the entire rotated evolution

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Basis

open BasisExact CubicSpectrum
variable {n : ℕ} {w : JohnsonVertex n 3} {γ t : ℝ}

open BasisChange Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv

/-- Symmetry holds for both rotated Hamiltonians, including the small
off-diagonal entry in the exact case. -/
theorem hermitians {m : ℝ} (hm : 6 ≤ m) (γ : ℝ) :
    (cx (changed γ m)).IsHermitian ∧ (cx (HprimeLead γ m)).IsHermitian := by
  rw [changed_eq hm,retained_eq]
  constructor <;> apply Matrix.IsHermitian.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [cx,full,transformed,retained,FourDefs.oracle]

/-- The integrated error of the Hamiltonian vanishes in operator norm.
All sixteen coordinates are controlled, with the matrix dimension fixed. -/
theorem accumulated :
    Tendsto (fun n : ℕ => clock n *
      ‖cx (changed (gammaC n) n) - cx (HprimeLead (gammaC n) n)‖) atTop (𝓝 0) := by
  let D (n : ℕ) := cx (changed (gammaC n) n) - cx (HprimeLead (gammaC n) n)
  have h : Tendsto (fun n : ℕ => (clock n:ℂ) • D n) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun n : ℕ => (clock n:ℂ) * D n i j) atTop (𝓝 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (integrated i j).congr (fun n => ?_)
    have hp : 0 ≤ clock n := by unfold clock; positivity
    simp only [D,Matrix.sub_apply,cx,Matrix.map_apply,← Complex.ofReal_sub,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  rw [tendsto_zero_iff_norm_tendsto_zero] at h
  refine h.congr (fun n => ?_)
  have hp : 0 ≤ clock n := by unfold clock; positivity
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]

/-- Duhamel's bound on arbitrary unit vectors in the rotated space. -/
theorem perturb {A B : Matrix (Fin 4) (Fin 4) ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ht : 0 ≤ t) {x : EuclideanSpace ℂ (Fin 4)} (hx : ‖x‖ = 1) :
    ‖walk A t x - walk B t x‖ ≤ t * ‖A-B‖ := by
  let D := HamiltonianEvolution A t - HamiltonianEvolution B t
  have h : ‖op D x‖ ≤ ‖D‖ * ‖x‖ := Matrix.l2_opNorm_mulVec D x
  rw [hx,mul_one] at h
  have he : op D x = walk A t x - walk B t x := by
    rw [show D = _ - _ from rfl,map_sub]
    rfl
  rw [← he]
  exact h.trans (norm_hermitian_exp_sub_le A B ha hb ht)

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
