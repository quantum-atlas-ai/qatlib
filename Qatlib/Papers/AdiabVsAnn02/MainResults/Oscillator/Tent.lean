/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Rotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A linear cutoff in the scaled position and its squared losses
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

/-- A compactly supported cutoff of slope at most ε on the oscillator line. -/
def tent (ε x : ℝ) := max 0 (1-ε*|x|)

/-- A physical vector projected to the root ground spin and cut off in position. -/
def project (n : ℕ) (s ε : ℝ) (F : ℕ → ℝ × ℝ) (i : ℕ) :=
  tent ε (point n i)*pair₂ (ray n s i) (F i)

/-- The projection is linear in the physical vector. -/
theorem project_linear (n : ℕ) (s ε : ℝ) (F G : ℕ → ℝ × ℝ) (a b : ℝ) :
    project n s ε (a • F+b • G) = a • project n s ε F+b • project n s ε G := by
  funext i
  simp only [project,pair₂,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- The cutoff is a contraction. -/
theorem tent_unit (he : 0 ≤ ε) (x : ℝ) : tent ε x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (mul_nonneg he (abs_nonneg _)))⟩

/-- The cutoff vanishes outside a bounded interval. -/
theorem tent_zero (he : 0 < ε) (hx : 1/ε ≤ |x|) : tent ε x = 0 :=
  max_eq_left (sub_nonpos.mpr ((div_le_iff₀' he).mp hx))

/-- Cutoff mass loss is bounded by the confining weight times ε. -/
theorem tent_loss (he : 0 ≤ ε) (x : ℝ) : 1-tent ε x^2 ≤ ε*(x^2+1) := by
  have hh : 1-ε*|x| ≤ tent ε x := le_max_right _ _
  have hv : 2*|x| ≤ x^2+1 := by
    have ht := sq_nonneg (|x|-1)
    rw [sub_sq,sq_abs] at ht
    linarith only [ht]
  linarith only [hh,sq_nonneg (1-tent ε x),mul_le_mul_of_nonneg_left hv he]

/-- The signed cutoff difference is at most ε times the distance. -/
theorem tent_diff (he : 0 ≤ ε) (x y : ℝ) : tent ε x-tent ε y ≤ ε*|x-y| := by
  have hh := mul_le_mul_of_nonneg_left
    (show |y|-|x| ≤ |x-y| by rw [abs_sub_comm];exact abs_sub_abs_le_abs_sub _ _) he
  apply sub_le_iff_le_add'.mpr
  have ha : 0 ≤ tent ε y := (tent_unit he y).1
  have hb : 1-ε*|y| ≤ tent ε y := le_max_right _ _
  exact max_le (add_nonneg ha (mul_nonneg he (abs_nonneg _))) (by linarith only [hh,hb])

/-- Squared differences of the cutoff on one physical link. -/
theorem tent_step (he : 0 ≤ ε) (n i : ℕ) :
    (tent ε (point n (i+1))-tent ε (point n i))^2 ≤ ε^2*mesh n^2 := by
  have ha := tent_diff he (point n (i+1)) (point n i)
  have hb := tent_diff he (point n i) (point n (i+1))
  rw [abs_sub_comm] at hb
  have ht := pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith only [hb],ha⟩) 2
  rw [sq_abs,mul_pow,sq_abs,increment,add_sub_cancel_left] at ht
  rw [increment]
  exact ht

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
