/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A necessary pulse charge near zero time
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}
open EvenCore.Population
open scoped Real

/-- For a small positive time the state-norm distance from
the vacuum to its evolved state is larger than t/8. -/
theorem vacuum_motion (ht : 0 < t) (hb : t ≤ 1) :
    let v := inclusion 1 (mode 0)
    t/8 < ‖evolution 1 t v - v‖ := by
  let a : ℂ := (t:ℂ)*frequency 0
  have ha : ‖a‖ = t/2 := by
    simp [a,frequency,abs_of_pos ht,div_eq_mul_inv]
  have hh := Complex.norm_exp_sub_one_sub_id_le
    (show ‖a‖ ≤ 1 by rw [ha];linarith)
  have hl := norm_sub_norm_le a (Complex.exp a - 1)
  rw [norm_sub_rev a _,ha] at hl
  rw [ha] at hh
  dsimp only
  have hv (b : ℂ) (v : Hilbert 1) : b • v - v = (b-1) • v := by rw [sub_smul,one_smul]
  rw [eigenphase,hv,norm_smul,(number_mode 0).norm,mul_one]
  change t/8 < ‖Complex.exp a - 1‖
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hb)]

/-- Even for the normalized vacuum the trivial empty word cannot
meet accuracy t/8 as t tends to zero through positive values. -/
theorem needs_pulse (ht : 0 < t) (hb : t ≤ 1) (w : List (Gate (Hilbert 1)))
    (h : ‖evolution 1 t (inclusion 1 (mode 0)) - product w (inclusion 1 (mode 0))‖ ≤ t/8) :
    1 ≤ (w.length : ℝ) := by
  cases w with
  | nil => exact ((vacuum_motion ht hb).not_ge h).elim
  | cons f w => simp

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
