/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.RegisterLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A normalized real ground column and its amplitude at the marked corner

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
open Qatlib.Papers.UnstrRandom10.MainResults.Physical

namespace Hamming

open IndependentRegister

/-- The product column with no excited factors. -/
def vector (n : ℕ) (s : ℝ) : QState (Reg n) :=
  fun x => frame n s x (ZeroStr n)

/-- The ground vector is a product of the normalized single-bit states. -/
theorem product (n : ℕ) (s : ℝ) :
    vector n s = productState n (IndependentBit.path.ground s) := by
  funext x
  simp [vector, coordinates, ZeroStr, productState, IndependentBit.path]

/-- Every column is normalized by unitarity of the tensor basis. -/
theorem normalized (y : Reg n) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Normalized (fun x => frame n s x y) := by
  apply (normalized_iff_inner_self _).mpr
  have hu := Matrix.mem_unitaryGroup_iff'.mp (frame_unitary n hs)
  rw [Matrix.star_eq_conjTranspose] at hu
  have hj := congrArg (fun A : Matrix (Reg n) (Reg n) ℂ => A y y) hu
  simpa only [inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, Matrix.one_apply_eq] using hj

/-- This specific product, with the phase fixed by the bit formula, has least energy. -/
theorem lowest (hn : 0 < n) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Normalized (vector n s) ∧ ham n s *ᵥ vector n s =
      (complexLow (ham_hermitian n s) : ℂ) • vector n s := by
  refine ⟨normalized (ZeroStr n) hs, ?_⟩
  have e := eigenpair (ZeroStr n) hs
  have he : energy s (ZeroStr n) = (n:ℝ) * lam0 s := (tensor_gap s hn).2.1
  rw [original, he, ← (ordered hn hs).1] at e
  exact e

/-- The one-wire amplitude equals the normalized component in the existing record. -/
theorem amp (s : ℝ) : IndependentBit.oneAmplitude s = amp1 s := by
  rw [IndependentBit.oneAmplitude, IndependentBit.scale, gap_eq, amp1, v0NormSq]

/-- The overlap estimate holds for the actual normalized ground state at every path point. -/
theorem corner (n : ℕ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    vector n s (allOnes n) = (amp1 s : ℂ)^n ∧
    ‖vector n s (allOnes n)‖ ≤ (1 / Real.sqrt 2)^n := by
  have he : vector n s (allOnes n) = (amp1 s : ℂ)^n := by
    simp [vector, coordinates, ZeroStr, allOnes, IndependentBit.lowerState, amp]
  refine ⟨he, ?_⟩
  rw [he, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (amp1_nonneg hs.2)]
  exact ground_amplitude_bound hs.1 hs.2 n

/-- The initial physical state for this path is uniform over all assignments. -/
theorem starts (n : ℕ) : vector n 0 = Uniform (Reg n) := by
  rw [product, IndependentBit.initial, plus_product]

end Hamming

end Qatlib.Papers.AdiabPower02.MainResults.Physical
