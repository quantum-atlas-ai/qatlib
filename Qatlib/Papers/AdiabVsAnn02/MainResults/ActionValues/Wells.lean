/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Physical
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Phase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Contact geometry and the physical phase
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real

open Triple ActionRate

variable {q : ℕ} {s a b x θ φ : ℝ}

/-- Both angles lie strictly to their own side of the equator in weight
coordinates. -/
theorem sides (h : Wells q s θ φ) : weight θ < 1/2 ∧ 1/2 < weight φ := by
  have hm : π/2 ∈ Set.Icc (0:ℝ) π := ⟨pi_div_two_pos.le,by linarith only [pi_pos]⟩
  have he : weight (π/2) = 1/2 := by rw [weight,cos_pi_div_two,sub_zero]
  exact ⟨(weight_strict h.2.2.2.1.1 hm h.2.1).trans_eq he,
    he.symm.trans_lt (weight_strict hm h.2.2.2.2.1 h.2.2.1)⟩

/-- Reflection orders the two kinetic energies and hence the heights
of the semicircle. -/
theorem ordered_arc (hq : 3 ≤ q) (h : Wells q s θ φ) :
    √(arc (weight θ)) < √(arc (weight φ)) := by
  have ht := (below hq h.1.1.le h.2.2.2.2.scaled
    (show 37/80 ≤ weight φ by linarith only [(sides h).2])).trans
    (above hq h.1.1.le h.2.2.2.1.scaled (sides h).1)
  unfold K at ht
  unfold arc
  linarith only [ht]

/-- The slope through the two wells is positive. -/
theorem secant_pos (hq : 3 ≤ q) (h : Wells q s θ φ) :
    0 < (auxiliary q s).secant (weight θ) (weight φ) := by
  have he := (auxiliary q s).increment (weight θ) (weight φ)
  rw [touches h.1.2 h.2.2.2.2.scaled,touches h.1.2 h.2.2.2.1.scaled] at he
  exact pos_of_mul_pos_right ((sub_pos.mpr (ordered_arc hq h)).trans_eq he)
    (sub_pos.mpr (locations h).2.2).le

/-- The sum of the two weights lies strictly to the left of one. -/
theorem sum_lt_one (hq : 3 ≤ q) (h : Wells q s θ φ) :
    weight θ+weight φ < 1 := by
  have he : arc (weight θ) < arc (weight φ) :=
    lt_of_not_ge (fun hn => (ordered_arc hq h).not_ge (sqrt_le_sqrt hn))
  have hh : 0 < (weight φ-weight θ)*(1-(weight θ+weight φ)) := by
    unfold arc at he
    linarith only [he]
  exact sub_pos.mp (pos_of_mul_pos_right hh (sub_pos.mpr (locations h).2.2).le)

/-- Kinetic normalization identifies the inverse hyperbolic cosine
in the actual phase. -/
theorem physical_phase (q : ℕ) (hs : s < 1) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    momentum q s x = arcosh ((auxiliary q s).ratio x) := by
  have hr : 0 < arc x := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hz := (sqrt_pos.mpr hr).ne'
  have ht := (sub_pos.mpr hs).ne'
  rw [momentum,Cubic.ratio,height q hs x,bond]
  unfold arc at hz ⊢
  congr 1
  field_simp
  ring

/-- The physical phase vanishes at either well. -/
theorem phase_zero (hb : Best q s x) : momentum q s x = 0 := by
  rw [momentum,hb.value,sub_self,zero_div,add_zero,arcosh_zero]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
