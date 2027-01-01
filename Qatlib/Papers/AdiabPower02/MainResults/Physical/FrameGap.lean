/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.FormProjection
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.ProjectionLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transfer from the erased crossing to the minimum physical gap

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

open scoped Matrix.Norms.L2Operator

/-- At every parameter, the ordered gap of A exceeds that of B by at most twice
the operator norm of the two deleted blocks. -/
theorem comparison [NeZero n] (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    Levels.separation (frame_pair f s).1 ≤ Levels.separation (frame_pair f s).2 +
      2 * ‖matrixA f s - matrixB f s‖ := by
  rw [gapA f hs,gapB f hs,← Real.sqrt_sq (norm_nonneg _),operator _ hs]
  exact lost_gap (field_hermitian f s) (trial_unit n hs)

/-- Physical gap estimate at the very same point at which B has two ground states. -/
theorem transfer [NeZero n] {y : Reg n} (hy : f y < f (ZeroStr n)) :
    ∃ s ∈ Ioo (0:ℝ) 1, Levels.separation (frame_pair f s).2 = 0 ∧
      minimumGap f ≤ Levels.separation (hermitian f s) ∧
      Levels.separation (hermitian f s) ≤ 2 * ‖matrixA f s - matrixB f s‖ := by
  obtain ⟨s,hs,_,he⟩ := critical_B hy
  obtain ⟨_,_,_,hm⟩ := attains f
  have hc := Ioo_subset_Icc_self hs
  have hg := comparison f hc
  rw [he,zero_add,gapA f hc,← separation] at hg
  exact ⟨s,hs,he,hm s hc,hg⟩

/-- A projection cannot increase the unprojected error in equation (6). -/
theorem unprojected (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖matrixA f s - matrixB f s‖ ≤ s * Real.sqrt (mass f s) := by
  apply le_of_sq_le_sq _ (mul_nonneg hs.1 (Real.sqrt_nonneg _))
  rw [operator _ hs,mul_pow,Real.sq_sqrt (mass_nonneg _ _),← projection f hs]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The source's special family admits the stated upper bound even after the
strict correction of the intervening equality. -/
theorem at_marked_crossing (n : ℕ) [NeZero n] :
    let f := perturbedPot (n := n)
    ∃ s ∈ Ioo (0:ℝ) 1, Levels.separation (frame_pair f s).2 = 0 ∧
      minimumGap f ≤ 2 * s * (n+1:ℝ) * (1/Real.sqrt 2)^n := by
  obtain ⟨p,q⟩ := endpoints (n := n)
  obtain ⟨s,hs,hb,hm,hg⟩ := transfer (show perturbedPot (allOnes n) < perturbedPot (ZeroStr n)
    from by rw [p,q]; norm_num)
  have hc := Ioo_subset_Icc_self hs
  refine ⟨s,hs,hb,hm.trans (hg.trans ?_)⟩
  refine (mul_le_mul_of_nonneg_left (unprojected _ hc) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [corner_mass n hc,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (ground_amplitude_bound hc.1 hc.2 n)
    (by have := hc.1; positivity)

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
