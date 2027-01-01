/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.OneWire
public import Qatlib.Papers.AdiabPower02.GapExamples.QubitSpectrum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An orthonormal pair for the physical one-qubit Hamiltonian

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
open Qatlib.Papers.AdiabPower02.GapExamples

namespace Hamming

open IndependentBit

/-- The single-wire square root equals the source expression on the whole real line. -/
theorem gap_eq (s : ℝ) : gap s = gapFun s := by
  rw [gap, gapFun]
  congr 1
  ring

/-- The two real columns of the instantaneous diagonalizer. -/
def bitFrame (s : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun x b => if b then upperState s x else lowerState s x

/-- Squared moduli of the two real entries sum to one. -/
theorem circle (hs : s ∈ Set.Icc (0:ℝ) 1) :
    oneAmplitude s ^ 2 + zeroAmplitude s ^ 2 = 1 := by
  have hn : Normalized (lowerState s) := IndependentBit.path.ground_norm _ hs
  simpa [Normalized, lowerState, Fintype.sum_bool, Complex.norm_real, Real.norm_eq_abs] using hn

/-- The ordered pair gives a unitary at both endpoints and in the interior. -/
theorem bit_unitary (hs : s ∈ Set.Icc (0:ℝ) 1) :
    bitFrame s ∈ Matrix.unitaryGroup Bool ℂ := by
  have h : (oneAmplitude s : ℂ)^2 + (zeroAmplitude s : ℂ)^2 = 1 := by
    exact_mod_cast circle hs
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  cases x <;> cases y <;>
    simp [bitFrame, lowerState, upperState, Matrix.mul_apply,
      RCLike.star_def] <;> first | ring1 | linear_combination h

/-- The lower and higher columns carry the exact two energies in Section 7.1. -/
theorem bit_eigen (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ham s * bitFrame s =
      bitFrame s * diagonal (fun b : Bool => ((if b then lam1 s else lam0 s : ℝ) : ℂ)) := by
  have g : ham s *ᵥ lowerState s = (((1 - gap s)/2 : ℝ):ℂ) • lowerState s :=
    IndependentBit.path.ground_eigen _ hs
  have e : ham s *ᵥ upperState s = (((1 + gap s)/2 : ℝ):ℂ) • upperState s :=
    IndependentBit.path.excited_eigen _ hs
  rw [gap_eq] at g e
  ext i j
  rw [Matrix.mul_diagonal, mul_comm]
  cases j
  · exact congrFun g i
  · exact congrFun e i

end Hamming

end Qatlib.Papers.AdiabPower02.MainResults.Physical
