/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EchoNorm
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChordRemainder
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.WeightedReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Why the normalization needs to control the decomposition as well as its sum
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

/-- Every principal energy in the one-site echo differs from
the target value +1 by a quadratic coefficient that can grow
without bound as the decomposition changes. -/
theorem echo_energy {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hδ : 0 < δ) (hr : (m:ℝ)*δ ≤ 1) (he : Effective (productStep δ (echoList m)) H δ)
    (j : Fin 2) :
    ((m:ℝ)^2/8-3)*δ^2 ≤ |he.1.eigenvalues j-zEnergy 0| := by
  have hl := echo_loss hδ hr
  have hu : ‖productStep δ (echoList m) - 1‖ ≤ δ := by
    linarith only [hl,mul_nonneg (sq_nonneg (m*δ)) hδ.le]
  have hh := principal_chord_bound he hδ hu (hermitian_basis he.1) j
  rw [show zEnergy 0 = 1 by simp [zEnergy]]
  apply le_of_mul_le_mul_left _ hδ
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (he.1.eigenvalues j)) hδ.le
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (he.1.eigenvalues j-1)) hδ.le
  linarith only [hh,hl,h₁,h₂]

/-- Even the real-layer cancellation assumption holds on the
target line for every member of the family. -/
theorem echo_cancels (m : ℕ) : Cancels (echoList m) (computational 0) := by
  apply real_cancels (echo_layers m).1 (echo_layers m).2.1 _ (by norm_num : (0:ℝ)<2)
    z_energy_gap
  rw [echo_sum]
  exact z_energies

/-- The additional terms create unbounded
local interaction weight as m grows, despite constant norm of
the Hamiltonian. -/
theorem echo_mass (m : ℕ) : mass (echoList m) = 2*(m:ℝ)+1 := by
  have hp (xs ys : List (Matrix (Fin 2) (Fin 2) ℂ)) : mass (xs++ys) = mass xs + mass ys := by
    induction xs with
    | nil => simp [mass]
    | cons A xs ih => rw [List.cons_append,mass,mass,ih,add_assoc]
  have hr (F : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
      mass (List.replicate n F) = n*‖F‖ := by
    induction n with
    | zero => simp [mass]
    | succ n ih =>
      rw [List.replicate_succ,mass,ih,Nat.cast_succ]
      ring
  rw [echoList,hp,hp,hp,hr,hr,mass,mass,norm_smul,norm_neg,
    CStarRing.norm_of_mem_unitary QubitPauli.pauliX_unitary,
    CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary]
  norm_num
  ring

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
