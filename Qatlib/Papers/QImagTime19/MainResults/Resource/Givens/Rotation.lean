/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination
public import Qatlib.Concepts.Linear.Access.MatrixAccess.KnownFrameSynth.KnownFrameLocalSynthesis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Computing the elimination rotations for a known local unitary

For the circuit-decomposition part of Eq. (36) of arXiv:1901.07653v3,
start with the entries of the desired unitary. Count real arithmetic,
a real zero test and the nonnegative square root at unit cost. Real
and imaginary projections, moving data and indexing are free. The
intermediates of `DenseElimination.Run.bind` are shared. This exact
real-arithmetic cost does not bound bit complexity.

The blocks and two-level semantics come from the library's
`KnownFrameLocalSynthesis` and [BarencoEtAl1995]. The zero-norm
branch explicitly uses an identity block without dividing by zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open DenseElimination

/-- Two real multiplications and one addition give a squared modulus. -/
def square (z : ℂ) : Run ℝ := ⟨z.re * z.re + z.im * z.im, 3⟩

/-- The norm of a two-coordinate column, with one sum and one square
root after computing the two squared moduli. -/
def radius (a b : ℂ) : Run ℝ :=
  (square a).bind fun x => (square b).bind fun y => ⟨Real.sqrt (x+y), 2⟩

theorem radius_value (a b : ℂ) :
    (radius a b).value = Real.sqrt (‖a‖^2 + ‖b‖^2) := by
  rw [Complex.sq_norm, Complex.sq_norm]
  rfl

/-- The numerator entries with their real sign changes. -/
def numerator (a b : ℂ) : Bool → Bool → Run ℂ
  | false, false => ⟨star a, 1⟩
  | false, true => ⟨star b, 1⟩
  | true, false => ⟨-b, 2⟩
  | true, true => ⟨a, 0⟩

/-- Form both components using real division by the same radius. -/
def block (a b : ℂ) (r : ℝ) : Run (Matrix Bool Bool ℂ) :=
  let rows := tabulate fun i => tabulate fun j =>
    (numerator a b i j).bind fun z => (⟨⟨z.re / r, z.im / r⟩, 2⟩ : Run ℂ)
  ⟨Matrix.of rows.value, rows.work⟩

theorem block_value (a b : ℂ) (r : ℝ) : (block a b r).value = knownGivensBlock a b r := by
  ext i j
  cases i <;> cases j <;> apply Complex.ext <;>
    simp only [block, tabulate, Matrix.of_apply, Run.bind, numerator, knownGivensBlock,
      Complex.div_ofReal_re, Complex.div_ofReal_im]

theorem block_work (a b : ℂ) (r : ℝ) : (block a b r).work = 12 := by
  simp [block, tabulate, numerator, Run.bind]

/-- Rotation for the given pivot and entry. If the radius is zero
there is no phase or column information to recover in this pair. -/
def rotation (a b : ℂ) : Run (Matrix Bool Bool ℂ) :=
  (radius a b).bind fun r =>
    if r = 0 then ⟨1, 1⟩ else (block a b r).bind fun B => ⟨B, 1⟩

/-- The zero pair takes nine operations and every other pair takes
twenty-one. -/
theorem rotation_work (a b : ℂ) :
    (rotation a b).work = if (radius a b).value = 0 then 9 else 21 := by
  have h : (radius a b).work = 8 := rfl
  rw [rotation, Run.bind, h]
  split <;> simp [Run.bind, block_work]

/-- The computed block is unitary and clears its second coordinate,
including when either or both inputs vanish. -/
theorem rotation_correct (a b : ℂ) :
    let B := (rotation a b).value
    B ∈ unitaryGroup Bool ℂ ∧ B true false * a + B true true * b = 0 := by
  let r := (radius a b).value
  have hr : r^2 = ‖a‖^2 + ‖b‖^2 := by
    rw [show r = _ from radius_value a b, Real.sq_sqrt (by positivity)]
  by_cases h : r = 0
  · have hb : b = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a‖, norm_nonneg b])
    have he : (rotation a b).value = 1 := by rw [rotation, Run.bind, ite_eq_left h]
    rw [he]
    exact ⟨(unitaryGroup Bool ℂ).one_mem, by simp [hb]⟩
  · have hh : star a*a + star b*b = (r:ℂ)^2 := by
      change (starRingEnd ℂ) a*a + (starRingEnd ℂ) b*b = _
      rw [Complex.conj_mul', Complex.conj_mul']
      exact_mod_cast hr.symm
    have he : (rotation a b).value = knownGivensBlock a b r := by
      rw [rotation, Run.bind, ite_eq_right h]
      exact block_value _ _ _
    rw [he]
    refine ⟨knownGivensBlock_unitary a b r h hh, ?_⟩
    have hv := congrFun (knownGivensBlock_eliminate a b r h hh) true
    simpa [Matrix.mulVec, dotProduct, add_comm] using! hv

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
