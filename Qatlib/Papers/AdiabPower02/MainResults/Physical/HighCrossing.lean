/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.FrameGap
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.TailMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical error and the simultaneous high-weight crossing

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


namespace Tail

open Crossing Erasure

/-- The actual interpolation includes a multiplier s in the perturbing Hamiltonian. -/
theorem full_action (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖(WithLp.toLp 2 ((Hamming.path f s - Hamming.path weightPot s) *ᵥ
        Hamming.vector n s) : EuclideanSpace ℂ (Reg n))‖ =
      s * Real.sqrt (mass f s) := by
  rw [Hamming.path,Hamming.path,add_sub_add_left_eq_sub,← smul_sub,smul_mulVec,
    WithLp.toLp_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1,physical]

/-- Equation (6) for the time-dependent Hamiltonians, uniformly in interpolation time. -/
theorem equation_six (ha : Agrees f ε) (hc : Controlled f M) (he : 0 ≤ ε)
    (hs : s ∈ Icc (0:ℝ) 1) :
    ‖(WithLp.toLp 2 ((Hamming.path f s - Hamming.path weightPot s) *ᵥ
        Hamming.vector n s) : EuclideanSpace ℂ (Reg n))‖ ≤
      s * M * Real.exp (-n*ε^2) := by
  rw [full_action _ hs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (root_bound ha hc he hs) hs.1

/-- For the general family, the true minimum and the gap at the crossing of B
are both exponentially small under a polynomial bound on the perturbation. -/
theorem erased_high [NeZero n] (ha : Agrees f ε) (hc : Controlled f M) (he : 0 ≤ ε)
    {y : Reg n} (hy : f y < f (ZeroStr n)) :
    ∃ s ∈ Ioo (0:ℝ) 1, Levels.separation (frame_pair f s).2 = 0 ∧
      minimumGap f ≤ Levels.separation (hermitian f s) ∧
      Levels.separation (hermitian f s) ≤ 2 * s * M * Real.exp (-n*ε^2) := by
  obtain ⟨u,hu,hb,hm,hg⟩ := transfer hy
  have h := Ioo_subset_Icc_self hu
  refine ⟨u,hu,hb,hm,hg.trans ?_⟩
  rw [mul_assoc (2 * u),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((unprojected f h).trans
    (mul_le_mul_of_nonneg_left (root_bound ha hc he h) h.1)) (by norm_num)

end Tail

end Qatlib.Papers.AdiabPower02.MainResults.Physical
