/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Optimal.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An integer restart lower bound uniform in the number of iterations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Optimal

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Concepts.SearchStopping.RestartLaw


/-- Success probability for an attempt using j Grover iterations. -/
def prob (θ : ℝ) (j : ℕ) := Real.sin ((2*(j:ℝ)+1)*θ)^2

/-- With additive per-attempt charge d, count θ(j+d) divided by success.
For d=0 the optimization is over positive iteration counts, since a free
zero-iteration test would make the iteration-only minimum degenerate. -/
def scaled (θ d : ℝ) (j : ℕ) := θ * ((j:ℝ)+d) / prob θ j

/-- A zero-iteration trial must include at least half a unit of charge.
This permits both the bit model (j+1) and the table model (2j+1) after
rescaling by the number of lookups in an iteration. -/
def Allowed (θ d : ℝ) (j : ℕ) := (0 < j ∨ 1/2 ≤ d) ∧ 0 < prob θ j

variable {θ z d : ℝ} {j : ℕ}

/-- The leading coefficient is a sharp lower bound even at finite
density when paying for the final verification. -/
theorem paid (hz : Root z) (hθ : 0 < θ) (hd : 1/2 ≤ d)
    (hp : 0 < prob θ j) :
    coefficient z ≤ scaled θ d j := by
  have h := support hz (by positivity : 0 ≤ (2*(j:ℝ)+1)*θ)
  rw [scaled,le_div_iff₀ hp]
  unfold prob
  linarith only [h,mul_le_mul_of_nonneg_left hd hθ.le]

/-- Very short positive attempts are inefficient because success grows
at most quadratically with jθ. -/
theorem short (hθ : 0 < θ) (hj : 0 < j) (hs : θ*j ≤ 1/10) :
    prob θ j ≤ θ*j := by
  have hp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hu : (2*(j:ℝ)+1)*θ ≤ 3*(θ*j) := by
    linarith only [mul_le_mul_of_nonneg_left hp hθ.le]
  have he : prob θ j ≤ ((2*(j:ℝ)+1)*θ)^2 := Real.sin_sq_le_sq
  refine (he.trans (pow_le_pow_left₀ (by positivity) hu 2)).trans ?_
  have hq : 0 ≤ θ*j := by positivity
  linarith only [mul_le_mul_of_nonneg_left hs hq,hq]

/-- A uniform lower bound for all viable attempts. This excludes all
unexamined integers, including those far beyond the first success peak. -/
theorem lower (hz : Root z) (hθ : 0 < θ) (hd : 0 ≤ d) (hj : Allowed θ d j) :
    coefficient z / (1+5*θ) ≤ scaled θ d j := by
  have hc := coarse hz
  have ha : coefficient z / (1+5*θ) ≤ coefficient z :=
    div_le_self hc.1.le (by linarith)
  rcases hj with ⟨h|h,hp⟩
  · rcases le_total (θ*j) (1/10) with he|he
    · refine ha.trans ((show coefficient z ≤ 1 by linarith [hc.2]).trans ?_)
      rw [scaled,one_le_div hp]
      exact (short hθ h he).trans (by linarith only [mul_nonneg hθ.le hd])
    rw [scaled,div_le_div_iff₀ (by positivity) hp]
    have hv := support hz (by positivity : 0 ≤ (2*(j:ℝ)+1)*θ)
    unfold prob
    linarith only [hv,mul_le_mul_of_nonneg_left he hθ.le,
      mul_nonneg (by positivity : 0 ≤ θ*(1+5*θ)) hd]
  · exact ha.trans (paid hz hθ h hp)

end Qatlib.Papers.QSearchBoyer98.MainResults.Optimal
