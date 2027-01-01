/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.ThetaSums.Spectral
public import Qatlib.Papers.SpatialSearch03.MainResults.LatticeDefs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Periodic steps and finite Fourier characters

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

/-- Both the vertices and the reciprocal lattice have this index type. -/
abbrev V (n d : ℕ) := Fin d → ZMod n

/-- Coordinate length to the dimension power is the physical volume. -/
theorem volume (n d : ℕ) [NeZero n] : Fintype.card (V n d) = n^d := by
  simp [V,ZMod.card]

/-- A single positive periodic step along one coordinate. -/
def step (n : ℕ) (i : Fin d) : V n d := Pi.single i 1

/-- Characters written with one common modulus. -/
def wave (m x : V n d) := ZMod.stdAddChar (∑ i, m i * x i)

theorem wave_unit (m x : V n d) : ‖wave m x‖ = 1 := by
  rw [wave,ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem wave_comm (m x : V n d) : wave m x = wave x m := by
  simp only [wave,mul_comm]

theorem wave_add (m x y : V n d) : wave m (x+y) = wave m x * wave m y := by
  simp only [wave,Pi.add_apply,mul_add,sum_add_distrib,AddChar.map_add_eq_mul]

@[simp] theorem wave_zero (m : V n d) : wave m 0 = 1 := by
  simp [wave]

@[simp] theorem zero_wave (m : V n d) : wave 0 m = 1 := by rw [wave_comm,wave_zero]

theorem wave_step (m : V n d) (j : Fin d) : wave m (step n j) = ZMod.stdAddChar (m j) := by
  rw [wave,sum_eq_single_of_mem j (mem_univ j)]
  · simp [step]
  · intro i _ hi
    simp [step,hi]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
