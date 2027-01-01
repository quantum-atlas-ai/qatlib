/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.RealTrial
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Lipschitz
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.TrialEnergy
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.IdentityPath
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An interior spectral crossing relative to the unperturbed ground energy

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

/-- The driver spectrum at time zero is independent of all subsequent costs. -/
theorem start [NeZero n] (f : Reg n → ℝ) : bottom f 0 = 0 ∧ upper f 0 = 1 := by
  suffices ∀ h : (field f 0).IsHermitian, low h = 0 ∧ second h = 1 from
    this (field_hermitian _ _)
  let p := Equiv.refl (Bits n)
  have he : field f 0 = model p 0 := by simp [model, field]
  rw [he]
  intro h
  have hl : low h = 0 := initial_zero p
  have hh : second h - low h = 1 := ProductState.initial_gap p
  exact ⟨hl, by linarith⟩

/-- The reference string is orthogonal to every terminal ground state when
a strictly better solution exists. This also handles a tied best cost. -/
theorem finish {x y : Reg n} (hxy : f y < f x) :
    bottom f 1 < f x ∧ upper f 1 ≤ f x := by
  let h := field_hermitian f 1
  have hl : low h < f x := by
    refine (entry_upper h y).trans_lt ?_
    simpa [field_diagonal] using hxy
  have hz : ground h x = 0 := by
    have e := congrFun (ground_eq h) x
    have hv (z : Reg n → ℝ) : (field f 1 *ᵥ z) x = f x * z x := by
      simp [field, mulVec_diagonal]
    rw [hv, Pi.smul_apply, smul_eq_mul] at e
    exact (mul_eq_mul_right_iff.mp e).resolve_left hl.ne'
  have he := penalty h (Pi.single x 1)
  rw [qform, single_dotProduct, Pi.single_eq_same, single_dotProduct, one_mul,
    mulVec_single_one, Matrix.col_apply, one_mul, mul_one, single_dotProduct, hz,
    field_diagonal] at he
  exact ⟨hl, by simpa [upper, h] using he⟩

/-- A continuous scalar comparison against both true levels. -/
def balance (f : Reg n → ℝ) (s : ℝ) :=
  bottom f s + upper f s - 2 * ((n:ℝ) * lam0 s)

/-- The comparison remains continuous through all level degeneracies. -/
theorem balance_continuous [NeZero n] (f : Reg n → ℝ) : Continuous (balance f) := by
  obtain ⟨l,u⟩ := continuous_levels f
  apply (l.add u).sub
  unfold lam0 gapFun
  fun_prop

/-- Existence of a parameter where the reference energy is the arithmetic
mean of the lowest two physical levels, without a continuous basis choice. -/
theorem interior [NeZero n] {x y : Reg n} (hx : f x = 0) (hxy : f y < f x) :
    ∃ s ∈ Ioo (0:ℝ) 1, bottom f s + upper f s = 2 * (n * lam0 s) := by
  obtain ⟨hl,hu⟩ := start f
  obtain ⟨hl',hu'⟩ := finish hxy
  have a : 0 < balance f 0 := by norm_num [balance, hl, hu, lam0, gapFun]
  have b : balance f 1 < 0 := by
    norm_num [balance, lam0, gapFun]
    linarith
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' zero_le_one (balance_continuous f).continuousOn
    (show (0:ℝ) ∈ Icc (balance f 1) (balance f 0) from ⟨b.le,a.le⟩)
  refine ⟨r,⟨hr.1.lt_of_ne ?_, hr.2.lt_of_ne ?_⟩,sub_eq_zero.mp he⟩
  · exact fun e => a.ne' (e.symm ▸ he)
  · exact fun e => b.ne (e ▸ he)

end Crossing

end Qatlib.Papers.AdiabPower02.MainResults.Physical
