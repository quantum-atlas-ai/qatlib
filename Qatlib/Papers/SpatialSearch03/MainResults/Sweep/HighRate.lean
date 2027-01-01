/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.MassBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Concentration before crossing a finite hopping threshold

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open ThetaSums

/-- At large hopping rate the energy budget and the inverse moment
keep the marked amplitude close to its initial scale. -/
theorem high_rate_signal (w : V n d) {v : QState (V n d)}
    {R : ℝ} (hv : Normalized v) (hr : 4*latSum1 n d ≤ R)
    (he : R * kinetic v ≤ ‖v w‖^2) :
    ‖v w‖^2 * (n:ℝ)^d ≤ 4 := by
  have hx := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hr (kinetic_nonneg v)).trans he) (volume_pos n d).le
  linarith [mark_probability w hv,sum_le_energy v]

/-- Beyond the threshold the uniform coordinate has lost at most
one sixteenth of the desired success probability. -/
theorem high_rate_uniform [NeZero d] (w : V n d) {v : QState (V n d)} {p R : ℝ}
    (hv : Normalized v) (hr : 4*latSum1 n d ≤ R) (hp : 0 < R)
    (hs : 4*(n:ℝ)^2 ≤ p * (R*(n:ℝ)^d))
    (he : R * kinetic v ≤ ‖v w‖^2) : 1-p/16 ≤ mag v 0 := by
  have h0 := high_rate_signal w hv hr he
  have h1 := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (mass_le_energy v) hp.le).trans he)
    (volume_pos n d).le
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h2 : R * (16 * excitation v) * (n:ℝ)^d ≤ 4*(n:ℝ)^2 := by
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h0) (sq_nonneg (n:ℝ))
    convert h3 using 1
    field_simp
  have hh : excitation v ≤ p/16 := by
    apply le_of_mul_le_mul_left _ (mul_pos hp (volume_pos n d))
    linarith
  have hmag : 0 ≤ mag v 0 := norm_nonneg _
  nlinarith [mag_split hv,mag_le hv 0]

/-- Concentration for the actual walk up to the first crossing.
The initial value of γ may be arbitrarily large. -/
theorem uniform_before [NeZero d] (w : V n d) {γ : ℝ → ℝ} (h : Continuous γ)
    {p R t : ℝ} (ht : 0 ≤ t) (hm : AntitoneOn γ (Set.Icc 0 t))
    (hr : 4*latSum1 n d ≤ R) (hp : 0 < R)
    (hs : 4*(n:ℝ)^2 ≤ p * (R*(n:ℝ)^d)) (hg : R ≤ γ t) :
    1-p/16 ≤ mag (searchState w γ t) 0 :=
  high_rate_uniform w (searchState_normalized w h t) hr hp hs
    ((mul_le_mul_of_nonneg_right hg (kinetic_nonneg _)).trans (kinetic_control w h ht hm))

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
