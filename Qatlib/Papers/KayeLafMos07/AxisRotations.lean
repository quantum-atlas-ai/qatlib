/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AnyonicSpin06.MainResults.TwoAxis

/-!
# A half-turn missed by three rotations

[KayeLaflammeMosca2007], Theorem 4.2.2 and [NielsenChuang2010], Exercise 4.11
allow nonparallel axes. In the unit-quaternion model the two lifts of a half-turn
about the transverse axis are both excluded. Thus the obstruction survives passage
to rotations of the Bloch sphere, where scalar gate phases act trivially.
The matrix proof uses the same axis separation: the top-left entry remains
nonzero throughout the three-factor family and vanishes on every scalar
multiple of the target half-turn.
-/

@[expose] public section

namespace Qatlib.Papers.KayeLafMos07.AxisRotations

open Qatlib.Papers.AnyonicSpin06.MainResults.SU2Euler
open Qatlib.Papers.AnyonicSpin06.MainResults.TwoAxis
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2

/-- With axes separated by sixty degrees no three-factor word reaches either lift
of the transverse half-turn, for any three real half-angles. -/
theorem sixty_degree_word_misses_half_turn (a b c : ℝ) :
    let q := expUnit a Iq * expUnit b (vv (Real.pi / 3)) * expUnit c Iq
    q ≠ Jq ∧ q ≠ -Jq := by
  dsimp only
  have h := two_axis_offaxis_le a b c (Real.pi / 3)
  rw [Real.sq_sin_pi_div_three] at h
  constructor <;> intro he <;> rw [he] at h <;> norm_num [Jq] at h

/-- A tilted rotation with nonzero axial component has nonzero top-left entry. -/
private theorem diagonal_entry_ne_zero (t k : ℝ) (hk : k ≠ 0) :
    (Real.cos t : ℂ) - Complex.I * ((k * Real.sin t : ℝ) : ℂ) ≠ 0 := by
  intro h
  have hc := congrArg Complex.re h
  have hs := congrArg Complex.im h
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin] at hc hs
  have hsin : Real.sin t = 0 := hs.resolve_left hk
  have hunit := Real.sin_sq_add_cos_sq t
  simp [hc, hsin] at hunit

/-- Even up to a global phase, the three rotations about the north axis and a
unit axis inclined at sixty degrees miss a half-turn about the y-axis. -/
theorem tilted_axis_word_ne_scalar_half_turn (a b c : ℝ) (phase : ℂ) :
    axisRot 0 0 1 a * axisRot (Real.sin (Real.pi / 3)) 0 (1 / 2) b * axisRot 0 0 1 c ≠
      phase • axisRot 0 1 0 Real.pi := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [axisRot, su2, Matrix.mul_apply, Fin.sum_univ_two] at he
  have ha := diagonal_entry_ne_zero (a / 2) 1 one_ne_zero
  have hb := diagonal_entry_ne_zero (b / 2) (1 / 2) (by norm_num)
  have hc := diagonal_entry_ne_zero (c / 2) 1 one_ne_zero
  simp at ha hb hc
  exact he.elim (fun hab => hab.elim ha hb) hc

end Qatlib.Papers.KayeLafMos07.AxisRotations
