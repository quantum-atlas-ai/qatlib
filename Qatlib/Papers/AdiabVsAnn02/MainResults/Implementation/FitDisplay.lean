/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitReport3
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.FigureThree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scale calibration for every point of the page-seven plot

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

/-- Both PDF streams have the same 21 vertical center coordinates in
hundredths of a drawing unit. The horizontal center identifies the size. -/
def graph := Data3.rows.zip diamonds

/-- Certify alignment with the displayed sizes, without losing any point to a zip. -/
theorem graph_grid :
    graph.length = 21 ∧ diamonds.length = 21 ∧
      graph.map (fun p => (p.1.n,p.2)) = sizes.zip diamonds := by
  decide +kernel

/-- Original calibration, with an integral common denominator. -/
def vertical (i : ℕ) : ℤ := 7*((i:ℤ)-494320)-7*440102

/-- Correspondence with the earlier calibrated axis. -/
theorem ordinate_eq (i : ℕ) : ordinate i = (vertical i:ℝ)/440102 := by
  unfold ordinate vertical
  push_cast
  ring

/-- Interval for the conversion between natural and common logs. -/
def decade : Box := ⟨2302585092994044,2302585092994048⟩

/-- The conversion constant has its own analytic proof. -/
theorem decade_log : decade.Has ((precision:ℝ)*log 10) := by
  have h := range_valid (by decide +kernel :
    rangeCheck 10 8 10 223143551314209 223143551314210 = true)
    (x := (10:ℝ)/8) (by norm_num)
  have ht := h.plus ((Box.integer 3).times log_two)
  change decade.Has _ at ht
  apply ht.congr
  rw [log_div (by norm_num) (by norm_num),show (8:ℝ) = 2^3 by norm_num,log_pow]
  push_cast
  ring

/-- Vertical log-gap errors are multiplied by the same positive number. -/
def factor := 440102*(precision:ℝ)*log 10

/-- Interval for the scale factor. -/
def scaleBox := (Box.exactInt 440102).times decade

/-- Projected printed ordinate in natural log units, retaining the scale. -/
def shown (i : ℕ) := (Box.exactInt (vertical i)).times decade

/-- Difference between the true log of the unscaled gap and the ordinate. -/
def direct (w : Row) (i : ℕ) :=
  ((Box.exactInt 440102).times w.logY).minus (shown i)

/-- Difference in the convention that divides the gap by n. -/
def normalized (w : Row) (i : ℕ) :=
  ((Box.exactInt 440102).times (w.logY.minus w.logX)).minus (shown i)

/-- The certified scale is positive. -/
theorem factor_pos : 0 < factor := by
  exact mul_pos (mul_pos (by norm_num) precision_pos) (log_pos (by norm_num))

/-- The denominator for comparing intervals has the same normalization. -/
theorem scale_box : scaleBox.Has factor := by
  refine ((Box.integer 440102).times decade_log).congr ?_
  push_cast
  unfold factor
  ring

/-- The printed value in these units is also enclosed. -/
theorem shown_sound (i : ℕ) : (shown i).Has (factor*ordinate i) := by
  refine ((Box.integer (vertical i)).times decade_log).congr ?_
  rw [factor,ordinate_eq]
  ring

/-- Each size and its log-gap estimates are recovered from the corresponding row. -/
theorem row_sound {p : Row × ℕ × ℕ} (hp : p ∈ graph) : p.1.Sound 3 := by
  exact Data3.checked _ (List.of_mem_zip hp).1

end Display

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
