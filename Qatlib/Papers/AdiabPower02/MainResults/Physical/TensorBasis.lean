/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.BitBasis
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.InitialField
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A complete diagonalizer for the unperturbed Hamming interpolation

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitExport
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
variable {n : ℕ} {s : ℝ}


namespace Hamming

open Qatlib.Papers.AdiabPower02.GapExamples IndependentRegister

/-- The instantaneous change of basis in all dimensions. Its columns are tensor products
of the one-site energy eigenvectors chosen by the individual bits. -/
def frame (n : ℕ) (s : ℝ) := tensorPower n (bitFrame s)

/-- Coordinate formula for every eigenvector, with all signs fixed. -/
theorem coordinates (x y : Reg n) (s : ℝ) :
    frame n s x y = ∏ i, if y i then IndependentBit.upperState s (x i)
      else IndependentBit.lowerState s (x i) := rfl

/-- The columns give an orthonormal basis of the entire register. -/
theorem frame_unitary (n : ℕ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    frame n s ∈ Matrix.unitaryGroup (Reg n) ℂ :=
  unitary n (bit_unitary hs)

/-- Column energy indexed by the excitation pattern. -/
def energy (s : ℝ) (y : Reg n) := tensorEigen (lam0 s) (lam1 s) y

/-- The source energy formula, counting the number of higher-level factors. -/
theorem formula (s : ℝ) (y : Reg n) :
    energy s y = ((n:ℝ) - boolWeight y) * lam0 s + boolWeight y * lam1 s :=
  tensorEigen_eq_weight _ _ _

/-- The matrix eigenvalue equations hold simultaneously for all 2ⁿ columns. -/
theorem diagonalizes (n : ℕ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ham n s * frame n s = frame n s * costHamiltonian (energy s) := by
  rw [ham_sites]
  exact sum_sites n (bitFrame s) (IndependentBit.ham s)
    (fun b => if b then lam1 s else lam0 s) (bit_eigen hs)

/-- Each individual column is a physical eigenstate of the original interpolation. -/
theorem eigenpair (y : Reg n) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    path cost s *ᵥ (fun x => frame n s x y) =
      (energy s y : ℂ) • (fun x => frame n s x y) := by
  rw [original]
  funext x
  change (ham n s * frame n s) x y = (energy s y : ℂ) * frame n s x y
  rw [diagonalizes n hs, costHamiltonian, Matrix.mul_diagonal, mul_comm]

/-- Exact factorization of the full characteristic polynomial, retaining multiplicities. -/
theorem factors (n : ℕ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (ham n s).charpoly = ∏ y : Reg n, (Polynomial.X - Polynomial.C (energy s y : ℂ)) := by
  have hu := frame_unitary n hs
  have hr := Matrix.mem_unitaryGroup_iff.mp hu
  have hl := Matrix.mem_unitaryGroup_iff'.mp hu
  rw [← Matrix.charpoly_diagonal]
  calc
    _ = (ham n s * frame n s * star (frame n s)).charpoly := by rw [mul_assoc, hr, mul_one]
    _ = (star (frame n s) * (frame n s * costHamiltonian (energy s))).charpoly := by
      rw [diagonalizes n hs, Matrix.charpoly_mul_comm]
    _ = _ := by rw [← mul_assoc, hl, one_mul]; rfl

end Hamming

end Qatlib.Papers.AdiabPower02.MainResults.Physical
