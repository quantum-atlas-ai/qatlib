/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Walks.WalkSearch.RankOneSpectralSearch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The commuting odd half-layer in the DB-DOI compilation

Each bond in the odd half-layer of Appendix X evolves for the same half
step. A two-qubit XXZ bond distinguishes the printed full-time factors
from the required half-time factors.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GroundDBrak24.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
open scoped BigOperators Matrix Kronecker

/-- Each commuting factor in the odd half-layer uses the same half-time step. -/
theorem doi_commuting_layer {I ι : Type} [Fintype I] [DecidableEq I]
    (s : Finset ι) (H : ι → Matrix I I ℂ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (H i) (H j)) (u : ℝ) :
    HamiltonianEvolution (∑ i ∈ s, H i) u =
      s.noncommProd (fun i => HamiltonianEvolution (H i) u)
        (fun i hi j hj hij =>
          (((hc i hi j hj hij).smul_left (-Complex.I * (u : ℂ))).smul_right
            (-Complex.I * (u : ℂ))).exp) := by
  unfold HamiltonianEvolution
  rw [Finset.smul_sum]
  apply Matrix.exp_sum_of_commute
  intro i hi j hj hij
  exact ((hc i hi j hj hij).smul_left (-Complex.I * (u : ℂ))).smul_right (-Complex.I * (u : ℂ))

/-- The two-qubit bond of Eq. (47) in the product basis. -/
noncomputable def doiXXZBond : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
  let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  X ⊗ₖ X + Y ⊗ₖ Y + Z ⊗ₖ Z

/-- Half and full time in the printed Eq. (51) give distinct matrices even
for a single valid odd XXZ bond, after fixing the bond index. -/
theorem doi_odd_half_ne_full :
    HamiltonianEvolution doiXXZBond Real.pi ≠ HamiltonianEvolution doiXXZBond (2*Real.pi) := by
  let v : (Fin 2 × Fin 2) → ℂ := Pi.single (0,0) 1
  have hv : doiXXZBond *ᵥ v = (↑(1 : ℝ) : ℂ) • v := by
    rw [Matrix.mulVec_single_one]
    ext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;>
      simp [doiXXZBond, v, Matrix.col_apply, Complex.I_mul_I]
  have hhalf := hamiltonianEvolution_eigenvector doiXXZBond v 1 Real.pi hv
  have hfull := hamiltonianEvolution_eigenvector doiXXZBond v 1 (2*Real.pi) hv
  intro h
  have he := congrFun (hhalf.symm.trans ((congrArg (fun H : Matrix _ _ ℂ => H *ᵥ v) h).trans hfull)) (0,0)
  have h1 : -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) := by ring
  have h2 : -(Complex.I * (2 * (Real.pi : ℂ))) = -2 * ((Real.pi : ℂ) * Complex.I) := by ring
  have h3 : Complex.exp (-(2 * ((Real.pi : ℂ) * Complex.I))) = 1 := by
    rw [show -(2 * ((Real.pi : ℂ) * Complex.I)) =
      -((Real.pi : ℂ) * Complex.I) + -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_add, Complex.exp_neg_pi_mul_I]
    norm_num
  have impossible : (-1 : ℂ) = 1 := by
    simpa [v, h1, h2, h3, Complex.exp_neg_pi_mul_I] using he
  exact (by norm_num : (-1 : ℂ) ≠ 1) impossible

end Qatlib.Papers.GroundDBrak24.MainResults
