/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.TracelessLine
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A transverse commutator on both ordered lines of the initial qubit
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- Relate a commutator with a traceless qubit Hamiltonian to the
commutator with its ordered rank-one spectral projector. -/
theorem qubit_level_bracket {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hh : H.IsHermitian) (htr : trace H = 0) (i : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖pfComm A H‖ = 2*‖H‖*‖pfComm A (level hh i)‖ := by
  have he : pfComm A H = (hh.eigenvalues i:ℂ) •
      ((2:ℂ) • pfComm A (level hh i)) := by
    calc
      _ = pfComm A ((hh.eigenvalues i:ℂ) • (level hh i + level hh i - 1)) :=
        congrArg (pfComm A) (qubit_level hh htr i)
      _ = _ := by
        rw [pfComm,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,two_smul,pfComm]
        congr 1
        noncomm_ring
  rw [he,norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    qubit_magnitude hh htr,Complex.norm_ofNat]
  ring

/-- The mixing strength of the two Pauli endpoints has norm two. -/
theorem xz_norm : ‖pfComm pauliX pauliZ‖ = 2 := by
  rw [pfComm,pauliX_mul_pauliZ,pauliZ_mul_pauliX,← sub_smul,norm_smul,
    show -Complex.I-Complex.I = -2*Complex.I by ring,
    CStarRing.norm_of_mem_unitary QubitPauli.pauliY_unitary]
  norm_num [norm_mul]

/-- The bracket in the order of (26) has a second bracket equal
to minus four times the final endpoint. -/
theorem zxz_bracket :
    pfComm (pfComm pauliZ pauliX) pauliZ = (-4:ℂ)•pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pfComm,pauliX,pauliZ,Matrix.mul_apply]

/-- Both spectral lines of Z see precisely the same transverse
bracket norm, including the initial ground state. -/
theorem transverse_z (hz : pauliZ.IsHermitian) (i : Fin 2) :
    ‖pfComm (pfComm pauliZ pauliX) (level hz i)‖ = 2 := by
  have hh := qubit_level_bracket hz pauliZ_trace i (pfComm pauliZ pauliX)
  rw [zxz_bracket,norm_smul,norm_neg,Complex.norm_ofNat,
    CStarRing.norm_of_mem_unitary QubitPauli.pauliX_unitary,
    CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary] at hh
  linarith only [hh]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
