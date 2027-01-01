/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitDisplay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Calibrated ordinate bounds for all 21 displayed sizes

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Finset Real
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

variable {N H M J B L U : ℕ} {ξ η : ℝ}

namespace Display

open Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.NumericTriple (diamonds ordinate)

/-- Directed checks of the printed ordinate against both possible scales. -/
def agrees (p : Row × ℕ × ℕ) :=
  let d := direct p.1 p.2.2
  let u := normalized p.1 p.2.2
  decide (3 ≤ p.1.n) && decide (1778*scaleBox.hi < 1000*d.lo) &&
    decide (-scaleBox.lo < 2000*u.lo) && decide (2000*u.hi < scaleBox.lo)

/-- Vertical comparison in physical log units. -/
def Close (n y : ℕ) :=
  1.778 < logb 10 (symGap 3 n)-ordinate y ∧
    |logb 10 (symGap 3 n/n)-ordinate y| < 0.0005

private theorem log_scale (x : ℝ) :
    factor*logb 10 x = 440102*((precision:ℝ)*log x) := by
  have hp := (log_pos (by norm_num : (1:ℝ) < 10)).ne'
  unfold factor logb
  field_simp

private theorem direct_has {w : Row} (hw : w.Sound 3) (y : ℕ) :
    (direct w y).Has (factor*(logb 10 (symGap 3 w.n)-ordinate y)) := by
  refine (((Box.integer 440102).times hw.2).minus (shown_sound y)).congr ?_
  rw [mul_sub,log_scale]
  push_cast
  rfl

private theorem normalized_has {w : Row} (hw : w.Sound 3) (hn : 3 ≤ w.n) (y : ℕ) :
    (normalized w y).Has (factor*(logb 10 (symGap 3 w.n/w.n)-ordinate y)) := by
  refine (((Box.integer 440102).times (hw.2.minus hw.1)).minus (shown_sound y)).congr ?_
  rw [mul_sub factor,log_scale,log_div (Tunneling.symmetric_positive (by norm_num : 3 ≤ 3)
    hn).ne' (by positivity)]
  push_cast
  ring

/-- Translate a checked integer row into the physical inequalities. -/
theorem agrees_sound {p : Row × ℕ × ℕ} (h : p ∈ graph) (hc : agrees p = true) :
    Close p.1.n p.2.2 := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hn,hd⟩,hl⟩,hu⟩ := hc
  have hx := row_sound h
  have ht := direct_has hx p.2.2
  have hs := normalized_has hx hn p.2.2
  have h₁ : (1778:ℝ)*scaleBox.hi < 1000*(direct p.1 p.2.2).lo := by exact_mod_cast hd
  have h₂ : -(scaleBox.lo:ℝ) < 2000*(normalized p.1 p.2.2).lo := by exact_mod_cast hl
  have h₃ : (2000:ℝ)*(normalized p.1 p.2.2).hi < scaleBox.lo := by exact_mod_cast hu
  unfold Close
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ factor_pos.le
    linarith only [h₁,scale_box.2,ht.1]
  constructor <;> apply lt_of_mul_lt_mul_left _ factor_pos.le <;>
    linarith only [h₂,h₃,scale_box.1,hs.1,hs.2]

/-- Every calibrated marker obeys both comparisons at its paired size. -/
theorem all_markers :
    ∀ p ∈ sizes.zip diamonds, Close p.1 p.2.2 := by
  have hc : graph.all agrees = true := by decide +kernel
  rw [← graph_grid.2.2]
  intro p hp
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
  exact agrees_sound hw ((List.all_eq_true.mp hc) w hw)

end Display

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
