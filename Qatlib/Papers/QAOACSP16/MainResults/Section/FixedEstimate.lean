/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.BlockScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit forms of (A.6) and (A.7) for fixed supports

The cosine error is at most 2/D. The sine response keeps the
variance coefficient and loses at most 4/(D√D). Coincident
supports need no additional separation assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Fixed

open Readout Estimate Greedy

variable {V P : Type} [DecidableEq V] [Fintype P] [DecidableEq P]
variable {m D : ℕ} {A : Drive V P m}

private theorem product {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

variable (ha : A.bounded) (hc : A.centered) (hd : A.degree (D+1)) (hD : 0 < D)
include ha hc hd hD

/-- Equation (A.6) with an explicit constant, for a marked coefficient
correlated with the phase on its own coordinate. -/
theorem equationA6 (u : Fin m) :
    |A.samples.expect (fun ω =>
      A.amplitude u (ω u) * Real.cos (2*phaseAngle D*merged A u ω))| ≤ 2/D := by
  let S := others A u
  have hi : u ∉ S := Finset.notMem_erase _ _
  have hp := (phase_scale hD).1.le
  simp only [restore]
  rw [cosine_step A _ hi]
  refine (abs_sub _ _).trans ?_
  have h₁ := product (marked_cosine ha hp hc u) (unit A (phaseAngle D) S)
  have h₂ := product (marked_sine ha hp u) (small_sine ha hc hD (size hd u))
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← sq,(phase_scale hD).2.2.2]
  ring

/-- Equation (A.7), allowing any common variance upper bound M. -/
theorem equationA7 (u : Fin m) {M : ℝ} (hM : ∀ i, A.second i ≤ M) :
    2*A.second u*Real.exp (-2*M)/Real.sqrt D - 4/(D*Real.sqrt D) ≤
      A.samples.expect (fun ω =>
        A.amplitude u (ω u) * Real.sin (2*phaseAngle D*merged A u ω)) := by
  let S := others A u
  let g := phaseAngle D
  have hi : u ∉ S := Finset.notMem_erase _ _
  have hp := (phase_scale hD).1.le
  have hu := (phase_scale hD).2.1
  have hg : g^3 = 1/((D:ℝ)*Real.sqrt D) := by
    rw [pow_succ,show g^2 = 1/(D:ℝ) from (phase_scale hD).2.2.2]
    unfold g phaseAngle
    ring
  have he : 0 ≤ 2*g*A.second u :=
    mul_nonneg (mul_nonneg (by norm_num) hp) (second_nonneg A u)
  have hb : 2*g*A.second u ≤ g := by
    linarith only [mul_le_mul_of_nonneg_left (quarter ha u) hp,hp,show g = phaseAngle D from rfl]
  have h₁ := (abs_le.mp (product (linear ha hp hu u) (unit A g S))).1
  have h₂ := (abs_le.mp (product (marked_cosine ha hp hc u)
    (small_sine ha hc hD (size hd u)))).1
  have h₃ := mul_le_mul_of_nonneg_left (large_cosine ha hc hD (size hd u)
    ((second_nonneg A u).trans (hM u)) (fun i _ => hM i)) he
  have h₄ := mul_le_mul_of_nonneg_right hb (sq_nonneg g)
  have hm : 2*A.second u*Real.exp (-2*M)/Real.sqrt D =
      2*g*A.second u*Real.exp (-2*M) := by unfold g phaseAngle;ring
  have hr : 4/((D:ℝ)*Real.sqrt D) = 4*g^3 := by rw [hg];ring
  simp only [restore]
  rw [sine_step A _ hi,hm,hr]
  unfold g S at *
  linarith only [h₁,h₂,h₃,h₄]

end Qatlib.Papers.QAOACSP16.MainResults.Fixed
