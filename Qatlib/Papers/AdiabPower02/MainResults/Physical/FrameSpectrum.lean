/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.FrameDeletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The lowest two levels of the displayed matrix B

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}
open Crossing
variable {V : Type} [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}


namespace Erasure

/-- Rotation preserves the ordered spectrum, including multiplicities. -/
theorem conjugate_levels {M : Matrix (Reg n) (Reg n) ℂ} (h : M.IsHermitian)
    (hs : s ∈ Icc (0:ℝ) 1) :
    (symmetric_frame h s).eigenvalues = h.eigenvalues := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Hamming.frame_unitary n hs)
  rw [Matrix.star_eq_conjTranspose] at hu
  have cp : (conjugate s M).charpoly = M.charpoly := by
    rw [conjugate, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hu, one_mul]
  have he : (symmetric_frame h s).eigenvalues₀ = h.eigenvalues₀ := by
    apply List.ofFn_injective
    rw [← (symmetric_frame h s).sort_roots_charpoly_eq_eigenvalues₀,
      ← h.sort_roots_charpoly_eq_eigenvalues₀, cp]
  exact funext fun i => congrFun he ((ordering (Reg n)).symm i)

/-- Hermiticity of the exact input and erased matrices. -/
theorem frame_pair (f : Reg n → ℝ) (s : ℝ) :
    (matrixA f s).IsHermitian ∧ (matrixB f s).IsHermitian :=
  ⟨symmetric_frame (hermitian f s) s, symmetric_frame (lift_hermitian (hermitianB f s)) s⟩

/-- The original gap is invariant under the instantaneous rotation. -/
theorem gapA (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    Levels.separation (frame_pair f s).1 = upper f s - bottom f s := by
  rw [← separation f s]
  have e : (frame_pair f s).1.eigenvalues = (hermitian f s).eigenvalues :=
    conjugate_levels (hermitian f s) hs
  rw [Levels.separation,Levels.separation,complexLow,complexLow,e]

/-- The erased gap also agrees with its real expression. -/
theorem gapB (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    Levels.separation (frame_pair f s).2 = second (hermitianB f s) - low (hermitianB f s) := by
  have e : (frame_pair f s).2.eigenvalues = (hermitianB f s).eigenvalues :=
    (conjugate_levels (lift_hermitian (hermitianB f s)) hs).trans (lift_list (hermitianB f s))
  rw [Levels.separation,complexLow,e]
  rfl

/-- At an interior point the first two eigenvalues of the displayed B equal A's
retained diagonal entry. This does not assume a continuous eigenvector for B. -/
theorem critical_B [NeZero n] {y : Reg n} (hy : f y < f (ZeroStr n)) :
    ∃ s ∈ Ioo (0:ℝ) 1,
      (complexLow (frame_pair f s).2 : ℂ) = matrixA f s (ZeroStr n) (ZeroStr n) ∧
      Levels.separation (frame_pair f s).2 = 0 := by
  obtain ⟨s,hs,hl,hu⟩ := meeting hy
  have ht := Ioo_subset_Icc_self hs
  have e : (frame_pair f s).2.eigenvalues = (hermitianB f s).eigenvalues :=
    (conjugate_levels (lift_hermitian (hermitianB f s)) ht).trans (lift_list (hermitianB f s))
  refine ⟨s,hs,?_,by rw [gapB f ht,hu,hl,sub_self]⟩
  rw [(retained f ht).1,complexLow,e]
  exact congrArg Complex.ofReal hl

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
