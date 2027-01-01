/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Example.Input

@[expose] public section

/-!
# The actual means, phases and variances of the two-coordinate family
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Example

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt cos sin)
variable {w : ℝ}

private theorem single {t : ℝ} (ht : 0 < t) (x : ℂ) :
    scale t (mean (fun _ : Unit => (sqrt t : ℂ)) (fun _ => x)) = x := by
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hs : (sqrt t:ℂ)^2 = t := by exact_mod_cast Real.sq_sqrt ht.le
  simp only [scale,mean,overlap,mass,Fintype.sum_unique,Complex.star_def,Complex.conj_ofReal,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht.le]
  field_simp
  linear_combination x*hs

/-- First coordinate as the scaled marked mean. -/
theorem marked_mean (hw : 0 < w) : scale w (k (reference w) input) = (h:ℂ) :=
  single hw _

/-- Second coordinate as the scaled unmarked mean. -/
theorem unmarked_mean (hu : w < 1) :
    scale (1-w) (l (reference w) input) = phase (pi/4)*h :=
  single (sub_pos.mpr hu) _

/-- At the chosen equal angles the leading approximation has real transfer h. -/
theorem leading (hu : w < 1) : lead (pi/2) w (l (reference w) input) = h := by
  rw [lead,unmarked_mean hu,← mul_assoc,← phase_add,show -(pi/2/2)+pi/4 = 0 by ring]
  simp [phase]

/-- The marked residual is identically zero. -/
theorem no_residual (hw : 0 < w) :
    mass (residual (good (reference w)) (good input)) = 0 := by
  have he := marked_mean hw
  change (sqrt w:ℂ) * mean (good (reference w)) (good input) = h at he
  have hr (i : Unit) : residual (good (reference w)) (good input) i = 0 := sub_eq_zero.mpr he.symm
  simp [mass,hr]

/-- The unmarked residual is also zero. -/
theorem no_bad (hu : w < 1) :
    mass (residual (bad (reference w)) (bad input)) = 0 := by
  have he := unmarked_mean hu
  change (sqrt (1-w):ℂ) * mean (bad (reference w)) (bad input) = phase (pi/4)*h at he
  have hr (i : Unit) : residual (bad (reference w)) (bad input) i = 0 := sub_eq_zero.mpr he.symm
  simp [mass,hr]

end Qatlib.Papers.RecurGrover00.MainResults.Example
