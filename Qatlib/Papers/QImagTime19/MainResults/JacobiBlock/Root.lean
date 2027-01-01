/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Rotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compute a two-coordinate eigenvector using one real square root
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.JacobiBlock

open Matrix
open scoped ComplexConjugate
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth (knownGivensBlock)

/-- Shift of the larger eigenvalue from the first diagonal entry.
The scalar charge covers subtraction, squaring, modulus squared, scaling,
addition, square root and the last two arithmetic operations. -/
def offset (a d : ℝ) (b : ℂ) : Run ℝ :=
  let t := a-d
  (Givens.square b).bind fun y => ⟨(Real.sqrt (t*t+4*y)-t)/2,7⟩

theorem offset_work (a d : ℝ) (b : ℂ) : (offset a d b).work = 10 := rfl

theorem offset_root (a d : ℝ) (b : ℂ) :
    let t := (offset a d b).value
    t^2 + (a-d)*t = ‖b‖^2 := by
  have h : (Givens.square b).value = ‖b‖^2 := by rw [Complex.sq_norm]; rfl
  have hs := Real.sq_sqrt (show 0 ≤ (a-d)*(a-d)+4*‖b‖^2 from
    add_nonneg (mul_self_nonneg _) (by positivity))
  dsimp only [offset,Run.bind]
  rw [h]
  linarith only [hs]

variable {M : Matrix Bool Bool ℂ}

theorem diagonal_real (hm : M.IsHermitian) (i : Bool) : ((M i i).re : ℂ) = M i i := by
  apply Complex.conj_eq_iff_re.mp
  exact congrFun (congrFun hm.eq i) i

theorem relation (hm : M.IsHermitian) :
    let t : ℂ := (offset (M false false).re (M true true).re (M false true)).value
    M true false * M false true + (M true true - M false false)*t - t^2 = 0 := by
  have he : M true false = conj (M false true) :=
    (congrFun (congrFun hm.eq true) false).symm
  have h := congrArg Complex.ofReal
    (offset_root (M false false).re (M true true).re (M false true))
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,
    diagonal_real hm] at h
  dsimp only
  rw [he,Complex.conj_mul']
  rw [← h]
  ring

end Qatlib.Papers.QImagTime19.MainResults.JacobiBlock
