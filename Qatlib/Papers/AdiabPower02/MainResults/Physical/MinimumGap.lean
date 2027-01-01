/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An attained minimum of the ordered physical gap for every finite cost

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


namespace Crossing

/-- Lowest instantaneous separation along the closed interval in physical units. -/
def minimumGap (f : Reg n → ℝ) :=
  sInf ((fun r => Levels.separation (hermitian f r)) '' Icc (0:ℝ) 1)

/-- The actual gap is continuous even when the cost has ties. -/
theorem gap_continuous [NeZero n] (f : Reg n → ℝ) :
    Continuous (fun r => Levels.separation (hermitian f r)) := by
  simp only [separation]
  exact (continuous_levels f).2.sub (continuous_levels f).1

/-- A minimizer exists on the closed interpolation path. -/
theorem attains [NeZero n] (f : Reg n → ℝ) :
    ∃ r ∈ Icc (0:ℝ) 1, minimumGap f = Levels.separation (hermitian f r) ∧
      ∀ t ∈ Icc (0:ℝ) 1, minimumGap f ≤ Levels.separation (hermitian f t) := by
  obtain ⟨r,hr,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (gap_continuous f).continuousOn
  have hmin : IsLeast ((fun t => Levels.separation (hermitian f t)) '' Icc (0:ℝ) 1)
      (Levels.separation (hermitian f r)) := by
    refine ⟨mem_image_of_mem _ hr, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact h ht
  exact ⟨r,hr,hmin.csInf_eq,fun t ht => hmin.csInf_eq.trans_le (h ht)⟩

/-- The minimum includes multiplicities and cannot be negative. -/
theorem nonneg [NeZero n] (f : Reg n → ℝ) : 0 ≤ minimumGap f := by
  obtain ⟨r,_,e,_⟩ := attains f
  rw [e, separation]
  exact sub_nonneg.mpr (low_le (field_hermitian f r) (nextIndex _))

end Crossing

end Qatlib.Papers.AdiabPower02.MainResults.Physical
