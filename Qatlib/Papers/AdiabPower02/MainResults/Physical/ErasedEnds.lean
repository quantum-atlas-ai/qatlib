/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ErasedPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unchanged endpoints and the change of ground block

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

/-- The retained state is already an eigenstate of the actual starting field. -/
theorem initial (f : Reg n → ℝ) : pathB f 0 = field f 0 ∧ corner f 0 = 0 := by
  have he : field f 0 = field (weightPot (n := n)) 0 := by simp [field]
  apply unchanged (trial_unit n (left_mem_Icc.mpr zero_le_one))
  rw [he, trial_action (left_mem_Icc.mpr zero_le_one)]
  norm_num [lam0,gapFun]

/-- At the end only the zero string can have nonzero unperturbed amplitude. -/
theorem supported {x : Reg n} (hx : x ≠ ZeroStr n) : trialVector n 1 x = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have ht : x i = true := by simpa [ZeroStr] using hi
  unfold trialVector
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ht,IndependentBit.oneAmplitude])

/-- A diagonal final Hamiltonian is unchanged by erasure, with no restriction on cost. -/
theorem last (f : Reg n → ℝ) : pathB f 1 = field f 1 ∧ corner f 1 = f (ZeroStr n) := by
  apply unchanged (trial_unit n (right_mem_Icc.mpr zero_le_one))
  funext x
  by_cases hx : x = ZeroStr n
  · simp [field,mulVec_diagonal,hx]
  · simp [field,mulVec_diagonal,supported hx]

/-- Hermiticity throughout the path, in real coordinates. -/
theorem hermitianB (f : Reg n → ℝ) (s : ℝ) : (pathB f s).IsHermitian :=
  symmetric (field_hermitian f s) _

/-- Endpoint transfer of the sum of the ordered levels when the coupling vanishes. -/
theorem restore [NeZero n] (h : pathB f s = field f s) :
    low (hermitianB f s) + second (hermitianB f s) = bottom f s + upper f s := by
  suffices ∀ p : (pathB f s).IsHermitian, low p + second p = bottom f s + upper f s from
    this (hermitianB f s)
  rw [h]
  exact fun _ => rfl

/-- Signed displacement of the chosen corner from the midpoint of the bottom pair. -/
def displacement [NeZero n] (f : Reg n → ℝ) (s : ℝ) :=
  low (hermitianB f s) + second (hermitianB f s) - 2 * corner f s

/-- Whenever another output is strictly preferable, the displacement changes sign. -/
theorem bracketing [NeZero n] {y : Reg n} (hy : f y < f (ZeroStr n)) :
    0 < displacement f 0 ∧ displacement f 1 < 0 := by
  have hi : low (hermitianB f 0) + second (hermitianB f 0) = 1 := by
    rw [restore (initial f).1, (start f).1, (start f).2, zero_add]
  obtain ⟨hl,hu⟩ := finish hy
  unfold displacement
  rw [hi,(initial f).2,restore (last f).1,(last f).2]
  constructor <;> linarith

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
