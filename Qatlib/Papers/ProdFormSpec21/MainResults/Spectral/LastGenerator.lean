/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.BoundedPath
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Switching from the physical path to a right-endpoint Hamiltonian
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
variable {i j : Fin D} {J : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set Filter
open scoped Topology
variable {K K₁ K₂ P₁ R₁ A₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {η : ℝ → ℝ}


/-- Evolution up to s, followed by the constant fractional cell
ending at y with the right-endpoint Hamiltonian. -/
def finishCell (H : Matrix (Fin D) (Fin D) ℂ)
    (U : ℝ → Matrix (Fin D) (Fin D) ℂ) (t y s : ℝ) :=
  HamiltonianEvolution H (t*(y-s)) * U s

/-- Moving the switch from exact to frozen evolution differentiates
to a unitary sandwich of the Hamiltonian mismatch. -/
theorem finish_derivative (hu : Propagates K U₁ t) (hs : s ∈ Icc (0:ℝ) 1)
    (H : Matrix (Fin D) (Fin D) ℂ) (y : ℝ) :
    HasDerivAt (finishCell H U₁ t y)
      (speed t • (HamiltonianEvolution H (t*(y-s)) * (K s-H) * U₁ s)) s := by
  have hd : HasDerivAt (fun r : ℝ => t*(y-r)) (-t) s := by
    simpa using (((hasDerivAt_id' s).const_sub y).const_mul t)
  have hh := (generator_right H (t*(y-s))).scomp s hd
  have hi (B : Matrix (Fin D) (Fin D) ℂ) : -t • rotate B = (-speed t) • B := by
    ext i j
    simp [rotate,speed,Matrix.smul_apply,Complex.real_smul]
    ring
  rw [hi] at hh
  convert! hh.mul (hu.2 s hs) using 1
  simp only [Function.comp_apply,Matrix.smul_mul,Matrix.mul_smul,mul_sub,sub_mul,Matrix.mul_assoc]
  rw [neg_smul,smul_sub]
  abel

/-- Uniform derivative estimate on one physical cell. -/
theorem finish_rate (h : ControlledPath K) (hu : Propagates K U₁ t)
    (ht : 0 ≤ t) (hs : s ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxs : x ≤ s) (hsy : s ≤ y) :
    ‖speed t • (HamiltonianEvolution (K y) (t*(y-s)) *
      (K s-K y) * U₁ s)‖ ≤ 12*t*(y-x) := by
  rw [norm_smul,speed_norm ht,CStarRing.norm_mul_mem_unitary _ (hu.unitary h.1 hs),
    CStarRing.norm_mem_unitary_mul _ (hamiltonianEvolution_unitary (h.1 y) _),norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left (h.2.2 s hs y hy hsy) ht).trans
    (by linarith only [mul_le_mul_of_nonneg_left hxs ht])

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
