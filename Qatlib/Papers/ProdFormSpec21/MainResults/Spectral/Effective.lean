/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The principal effective Hamiltonian of the actual step
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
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


/-- The effective generator of (3) on the principal phase
branch. The exponential and the branch condition are both
imposed on the actual product matrix S. -/
def Effective (S F : Matrix (Fin D) (Fin D) ℂ) (t : ℝ) :=
  F.IsHermitian ∧ HamiltonianEvolution F t = S ∧
    ∃ (f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (u : Fin D → ℝ),
      Energies F f u ∧ ∀ i, -t*u i = (phases u t i).arg

/-- The energy attached to a unitary eigenvalue by the
principal logarithm. -/
def energyOf (t : ℝ) (a : ℂ) := -a.arg/t

/-- Principal energies exponentiate to the unitary
eigenvalues, with the chosen branch recorded exactly. -/
theorem energy_phase (ht : 0 < t) (ha : ‖a‖ = 1) :
    -t * energyOf t a = a.arg ∧ phase (-t * energyOf t a) = a := by
  have he : -t * energyOf t a = a.arg := by unfold energyOf;field_simp
  refine ⟨he,?_⟩
  rw [he,phase,mul_comm Complex.I]
  simpa only [ha,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I a

/-- Every finite physical unitary has a principal generator
at any positive step. This constructs it from the actual
unitary spectrum, without taking derivatives of eigenvectors. -/
theorem effective_exists (hs : S ∈ unitaryGroup (Fin D) ℂ) (ht : 0 < t) :
    ∃ F, Effective S F t := by
  obtain ⟨f,r,hd,hr⟩ := unitary_basis hs
  let u := fun i => energyOf t (r i)
  have hh : phases u t = r := funext (fun i => (energy_phase ht (hr i)).2)
  have hx : Diagonalizes S f (phases u t) := hh.symm ▸ hd
  refine ⟨assemble f u,assembled_hermitian _ _,reconstructed hx,f,u,assembled_energies _ _,?_⟩
  intro i
  rw [hh]
  exact (energy_phase ht (hr i)).1

/-- The norm of any unitary eigenvalue minus one is bounded
by the distance of the operator from the identity. -/
theorem eigen_distance (hd : Diagonalizes S f r) (i : Fin D) : ‖r i-1‖ ≤ ‖S-1‖ := by
  have hh := act_le (S-1) (f i)
  rw [act_sub,act_one,hd i,show r i • f i - f i = (r i-1) • f i by rw [sub_smul,one_smul],norm_smul,f.orthonormal.1 i,
    mul_one,mul_one] at hh
  exact hh

/-- A dimension-independent norm estimate for the chosen
logarithm, using the actual step's distance from the identity. -/
theorem Effective.norm_le (h : Effective S F t) (ht : 0 < t) :
    ‖F‖ ≤ 4*‖S-1‖/t := by
  obtain ⟨_,hS,f,u,he,hh⟩ := h
  have h₁ := he.evolution t
  rw [hS] at h₁
  refine he.norm_le (by positivity) (fun i => ?_)
  rw [le_div_iff₀ ht,mul_comm]
  have hi := argument_le (phases u t i)
  rw [← hh i,abs_mul,abs_neg,abs_of_pos ht] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (eigen_distance h₁ i) (by norm_num))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
