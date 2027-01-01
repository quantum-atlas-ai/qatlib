/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.JacobiBlock.Turn
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A Givens diagonalization of a Hermitian two-coordinate block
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

/-- The first row is the conjugate of a normalized eigenvector whenever
the pair has nonzero radius. The zero pair uses the identity. -/
def eigen (M : Matrix Bool Bool ℂ) :=
  (offset (M false false).re (M true true).re (M false true)).bind fun t =>
    turn (M false true) t

theorem eigen_work (M : Matrix Bool Bool ℂ) : (eigen M).work ≤ 31 := by
  rw [eigen,Run.bind]
  exact Nat.add_le_add (offset_work _ _ _).le (turn_work _ _)

private theorem vanish {M : Matrix Bool Bool ℂ} {t : ℝ}
    (h : M true false * M false true + (M true true - M false false)*(t:ℂ) - (t:ℂ)^2 = 0)
    (r : ℝ) :
    let U := knownGivensBlock (M false true) t r
    (U*M*Uᴴ) true false = 0 := by
  dsimp only
  simp only [Matrix.mul_apply,Fintype.sum_bool,Matrix.conjTranspose_apply,
    knownGivensBlock,Complex.star_def,map_div₀,Complex.conj_ofReal,starRingEnd_self_apply]
  calc
    _ = (M false true / (r:ℂ)^2) *
        (M true false * M false true + (M true true - M false false)*(t:ℂ) - (t:ℂ)^2) := by
          ring
    _ = 0 := by rw [h,mul_zero]

theorem eigen_correct {M : Matrix Bool Bool ℂ} (hm : M.IsHermitian) :
    let U := (eigen M).value.val
    (U * M * Uᴴ) true false = 0 := by
  let t := (offset (M false false).re (M true true).re (M false true)).value
  let b := M false true
  change ((turn b t).value.val * M * (turn b t).value.valᴴ) true false = 0
  by_cases h : (Givens.radius b t).value = 0
  · obtain ⟨hb,_,hu⟩ := zero _ _ h
    have he : M true false = conj b := (congrFun (congrFun hm.eq true) false).symm
    rw [hu,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one,he,hb,map_zero]
  rw [nonzero _ _ h]
  exact vanish (relation hm) _

end Qatlib.Papers.QImagTime19.MainResults.JacobiBlock
