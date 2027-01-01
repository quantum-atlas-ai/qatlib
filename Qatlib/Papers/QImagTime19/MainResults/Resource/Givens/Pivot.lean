/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixing one coordinate of a unitary

After a sweep the pivot column has only one nonzero entry. Its
modulus is one by unitarity. Correct that phase, and output the
inverse sweep in the order required for later reconstruction of the
original matrix. This works even when the initial diagonal was zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open DenseElimination

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Correct a column and retain the inverse instructions, including
the residual diagonal phase. Four real sign changes form each block
adjoint. Transposition and list reversal only move stored data. -/
def pivot (x : I) (ys : List I) (U : Matrix I I ℂ) :
    Run (Matrix I I ℂ × List (TwoLevelInstruction I)) :=
  let r := sweep x ys U
  let W := r.value.1
  let ts := r.value.2
  let V := phaseRow x W
  ⟨(V.value, .phase x (W x x) :: ts.reverse.map twoLevelAdjoint),
    r.work + V.work + 4 * ts.length⟩

theorem pivot_length (x : I) (ys : List I) (U : Matrix I I ℂ) :
    (pivot x ys U).value.2.length = ys.length + 1 := by
  simp only [pivot, List.length_cons, List.length_map, List.length_reverse, sweep_length]

theorem pivot_work (x : I) (ys : List I) (U : Matrix I I ℂ) :
    (pivot x ys U).work ≤ (25 + 28 * Fintype.card I) * ys.length + 1 + 6 * Fintype.card I := by
  dsimp only [pivot]
  rw [phaseRow_work, sweep_length]
  linarith only [sweep_work x ys U]

private theorem fixed_row {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (x : I) (hx : ∀ i, U i x = (1 : Matrix I I ℂ) i x) : U x = (1 : Matrix I I ℂ) x := by
  funext j
  have h := congrArg (fun M : Matrix I I ℂ => M x j) (show Uᴴ*U = 1 from hu.1)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hx] at h
  simpa [Matrix.one_apply, eq_comm] using h

private theorem modulus {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (x : I) (hx : ∀ i, i ≠ x → U i x = 0) :
    star (U x x) * U x x = 1 := by
  have h := congrArg (fun M : Matrix I I ℂ => M x x) (show Uᴴ*U = 1 from hu.1)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at h
  rw [Finset.sum_eq_single x] at h
  · exact h
  · intro i _ hi
    rw [hx i hi, mul_zero]
  · simp

/-- One step reduces a unitary supported on `x :: ys` to a unitary
supported on `ys`. Appending the returned instructions after that
smaller program recovers the input exactly. -/
theorem pivot_spec {x : I} {ys : List I} (hx : x ∉ ys)
    {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (hfix : ∀ i, i ∉ x :: ys → U i = (1 : Matrix I I ℂ) i) :
    let r := (pivot x ys U).value
    r.1 ∈ unitaryGroup I ℂ ∧ (∀ i, i ∉ ys → r.1 i = (1 : Matrix I I ℂ) i) ∧
    (∀ g ∈ r.2, twoLevelLegal g) ∧ twoLevelProgram r.2 * r.1 = U := by
  let W := (sweep x ys U).value.1
  let ts := (sweep x ys U).value.2
  let E := twoLevelProgram ts
  let z := W x x
  let P := twoLevelMatrix (TwoLevelInstruction.phase x z)
  let V := (phaseRow x W).value
  obtain ⟨hleg, hmat, hzero, hout⟩ := sweep_spec hx U
  have hE : E ∈ unitaryGroup I ℂ := twoLevelProgram_unitary ts hleg
  have hW : W ∈ unitaryGroup I ℂ := by
    rw [show W = E * U from hmat]
    exact (unitaryGroup I ℂ).mul_mem hE hu
  have fixed (i : I) (hi : i ≠ x) (hy : i ∉ ys) : W i = (1 : Matrix I I ℂ) i :=
    (hout i hi hy).trans (hfix i (by simp [hi, hy]))
  have hcol (i : I) (hi : i ≠ x) : W i x = 0 := by
    by_cases hy : i ∈ ys
    · exact hzero i hy
    rw [fixed i hi hy, Matrix.one_apply_ne hi]
  have hz : star z * z = 1 := modulus hW x hcol
  have hP : P ∈ unitaryGroup I ℂ := twoLevel_phase_unitary x z hz
  have hP' : twoLevelMatrix (.phase x (star z)) = Pᴴ :=
    (twoLevelAdjoint_spec (.phase x z) hz).2
  have hV : V = Pᴴ * W := (phaseRow_value x W).trans (by rw [← hP'])
  have hv : V ∈ unitaryGroup I ℂ := by
    rw [hV]
    exact (unitaryGroup I ℂ).mul_mem (Unitary.star_mem hP) hW
  obtain ⟨hlegal, hinv⟩ := twoLevelProgram_adjoint ts hleg
  change V ∈ unitaryGroup I ℂ ∧ (∀ i, i ∉ ys → V i = (1 : Matrix I I ℂ) i) ∧
    (∀ g ∈ TwoLevelInstruction.phase x z :: ts.reverse.map twoLevelAdjoint, twoLevelLegal g) ∧
    twoLevelProgram (.phase x z :: ts.reverse.map twoLevelAdjoint) * V = U
  refine ⟨hv, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i = x
    · subst i
      apply fixed_row hv x
      intro j
      change (phaseRow x W).value j x = _
      by_cases hj : j = x
      · subst j
        simp only [phaseRow, Run.bind, Matrix.of_apply, ite_true, tabulate, Matrix.one_apply]
        exact hz
      simp only [phaseRow, Run.bind, Matrix.of_apply, ite_eq_right hj, Matrix.one_apply, hcol j hj]
    · funext j
      change (phaseRow x W).value i j = _
      simp only [phaseRow, Run.bind, Matrix.of_apply, ite_eq_right h, fixed i h hi]
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hz
    · exact hlegal _ hg
  · rw [twoLevelProgram_cons, hinv, hV]
    change Eᴴ * P * (Pᴴ * W) = U
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, show P * Pᴴ = 1 from hP.2, Matrix.one_mul,
      show W = E * U from hmat, ← Matrix.mul_assoc, show Eᴴ * E = 1 from hE.1, Matrix.one_mul]

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
