/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RelativeRate
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RotatedBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two ordered lines of a traceless qubit Hamiltonian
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

/-- The two eigenvalues of a traceless Hermitian qubit operator
are negatives of one another, in either order. -/
theorem opposite_energy {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hh : H.IsHermitian) (htr : trace H = 0) {i j : Fin 2} (hne : j ≠ i) :
    hh.eigenvalues j = -hh.eigenvalues i := by
  rw [hh.trace_eq_sum_eigenvalues,Fin.sum_univ_two] at htr
  change (hh.eigenvalues 0:ℂ) + (hh.eigenvalues 1:ℂ) = 0 at htr
  rw [← Complex.ofReal_add,
    Complex.ofReal_eq_zero] at htr
  fin_cases i <;> fin_cases j <;> first
    | exact (hne rfl).elim
    | exact eq_neg_iff_add_eq_zero.mpr htr
    | exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans htr)

/-- In a traceless Hermitian two-level system the absolute value
of either ordered eigenvalue is the full operator norm. -/
theorem qubit_magnitude {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hh : H.IsHermitian) (htr : trace H = 0) (i : Fin 2) :
    |hh.eigenvalues i| = ‖H‖ := by
  refine le_antisymm ((hermitian_basis hh).bounded i)
    ((hermitian_basis hh).norm_le (abs_nonneg _) (fun j => ?_))
  by_cases hj : j = i
  · rw [hj]
  rw [opposite_energy hh htr hj,abs_neg]

/-- A lower bound on the norm gives the full two-sided gap on
both ranks of a traceless Hermitian qubit. -/
theorem qubit_separation {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hh : H.IsHermitian) (htr : trace H = 0) (i : Fin 2) (hx : gap ≤ 2*‖H‖) :
    EnergyGap hh.eigenvalues {i} gap := by
  intro j hj k hk
  obtain rfl := Finset.mem_singleton.mp hj
  have hne := mt Finset.mem_singleton.mpr hk
  rw [opposite_energy hh htr hne,show ∀ x : ℝ, -x-x = -(x+x) from fun x => by ring,abs_neg,← two_mul,abs_mul,
    qubit_magnitude hh htr,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact hx

/-- Either spectral rank determines the traceless generator.
This expression makes no choice of eigenvector phases. -/
theorem qubit_level {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hh : H.IsHermitian) (htr : trace H = 0) (i : Fin 2) :
    H = (hh.eigenvalues i:ℂ) • (level hh i + level hh i - 1) := by
  apply matrix_ext hh.eigenvectorBasis
  intro j
  rw [hermitian_basis hh j,map_smul,_root_.smul_apply,act_sub,act_one,
    map_add,_root_.add_apply,level,region_basis]
  by_cases hj : j = i
  · simp [hj]
  simp [hj,opposite_energy hh htr hj]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
