/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ErasedEnds
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.EntryVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact interior degeneracy of the decoupled path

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

/-- Continuity of the comparison includes every crossing and both ends. -/
theorem continuous_displacement [NeZero n] (f : Reg n → ℝ) :
    ContinuousOn (displacement f) (Icc 0 1) :=
  (continuous_sum (hermitianB f) (entries f)).sub
    (continuousOn_const.mul (corner_continuous f))

/-- A better endpoint forces two bottom levels of B to meet at its retained corner.
The proof compares continuous ordered levels and uses the exact eigenvalue equation. -/
theorem meeting [NeZero n] {y : Reg n} (hy : f y < f (ZeroStr n)) :
    ∃ s ∈ Ioo (0:ℝ) 1, low (hermitianB f s) = corner f s ∧
      second (hermitianB f s) = corner f s := by
  obtain ⟨p,q⟩ := bracketing hy
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' zero_le_one (continuous_displacement f)
    (show (0:ℝ) ∈ Icc (displacement f 1) (displacement f 0) from ⟨q.le,p.le⟩)
  refine ⟨s,⟨hs.1.lt_of_ne ?_,hs.2.lt_of_ne ?_⟩,
    coincide (field_hermitian f s) (trial_unit n hs) (sub_eq_zero.mp he)⟩
  · exact fun e => p.ne' (e.symm ▸ he)
  · exact fun e => q.ne (e ▸ he)

/-- The same degeneracy holds for the full complex Hamiltonian. -/
theorem zero_gap [NeZero n] {y : Reg n} (hy : f y < f (ZeroStr n)) :
    ∃ s ∈ Ioo (0:ℝ) 1, complexLow (lift_hermitian (hermitianB f s)) = corner f s ∧
      Levels.separation (lift_hermitian (hermitianB f s)) = 0 := by
  obtain ⟨s,hs,hl,hu⟩ := meeting hy
  refine ⟨s,hs,(lift_low (hermitianB f s)).trans hl,?_⟩
  rw [Levels.separation,lift_gap (hermitianB f s),hl,hu,sub_self]

/-- The specific corner perturbation of Section 7.2 meets the strict endpoint test. -/
theorem marked [NeZero n] :
    ∃ s ∈ Ioo (0:ℝ) 1,
      Levels.separation (lift_hermitian (hermitianB (perturbedPot (n := n)) s)) = 0 := by
  obtain ⟨p,q⟩ := endpoints (n := n)
  obtain ⟨s,hs,_,hg⟩ := zero_gap (show perturbedPot (allOnes n) < perturbedPot (ZeroStr n)
    from by rw [p,q]; norm_num)
  exact ⟨s,hs,hg⟩

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
