/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Decoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuity of the erased Hamiltonian in computational coordinates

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

/-- The unperturbed column depends continuously on time including both endpoints. -/
theorem column_continuous (x : Reg n) :
    ContinuousOn (fun s => trialVector n s x) (Icc 0 1) := by
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : IndependentBit.scale s ≠ 0 := by
    have hg : 0 < IndependentBit.gap s :=
      (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 1/2)).trans_le (IndependentBit.gap_bound s)
    have := hs.1
    unfold IndependentBit.scale
    exact ne_of_gt (by positivity)
  have hg : ContinuousOn IndependentBit.gap (Icc 0 1) := by
    unfold IndependentBit.gap
    fun_prop
  have hm : ContinuousOn IndependentBit.scale (Icc 0 1) := by
    unfold IndependentBit.scale IndependentBit.gap
    fun_prop
  unfold trialVector
  refine continuousOn_finsetProd _ fun i _ => ?_
  by_cases hi : x i = true
  · simp only [hi, ite_true, IndependentBit.oneAmplitude]
    exact (continuousOn_const.sub continuousOn_id).div hm hp
  · simp only [hi, IndependentBit.zeroAmplitude]
    exact (hg.add continuousOn_id).div hm hp

/-- Evaluation of a single real matrix entry along the physical path. -/
theorem hamiltonian_continuous (f : Reg n → ℝ) (x y : Reg n) :
    ContinuousOn (fun s => field f s x y) (Icc 0 1) := by
  by_cases h : x = y
  · subst y
    simp only [field_diagonal]
    fun_prop
  · simp only [field_off _ _ h]
    fun_prop

/-- Continuity of the action on the unperturbed ground vector. -/
theorem action_continuous (f : Reg n → ℝ) (x : Reg n) :
    ContinuousOn (fun s => (field f s *ᵥ trialVector n s) x) (Icc 0 1) :=
  continuousOn_finsetSum _ fun y _ => (hamiltonian_continuous f x y).mul (column_continuous y)

/-- Energy of the retained corner in B. -/
def corner (f : Reg n → ℝ) (s : ℝ) := qform (field f s) (trialVector n s)

/-- The retained corner is continuous without any nondegeneracy assumption. -/
theorem corner_continuous (f : Reg n → ℝ) : ContinuousOn (corner f) (Icc 0 1) :=
  continuousOn_finsetSum _ fun x _ => (column_continuous x).mul (action_continuous f x)

/-- The symmetric realization of the erased matrix along the path. -/
def pathB (f : Reg n → ℝ) (s : ℝ) := erased (field f s) (trialVector n s)

/-- Every entry is continuous, despite the motion of the erased direction. -/
theorem entries (f : Reg n → ℝ) (x y : Reg n) :
    ContinuousOn (fun s => pathB f s x y) (Icc 0 1) := by
  have hr (i : Reg n) :
      ContinuousOn (fun s => defect (field f s) (trialVector n s) i) (Icc 0 1) :=
    (action_continuous f i).sub ((corner_continuous f).mul (column_continuous i))
  exact (hamiltonian_continuous f x y).sub
    (((hr x).mul (column_continuous y)).add ((column_continuous x).mul (hr y)))

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
