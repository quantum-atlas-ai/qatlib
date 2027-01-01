/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Mean
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Coercive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Constant loss in the exponential from both endpoint locations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {L : ℝ}

/-- Numerator of the error when moving a primitive endpoint from
its limiting well to any finite local maximum in the band. -/
def areaConstant (q : ℕ) (t a b L : ℝ) := L*peakRadius q t a b (margin a b) L

/-- The primitive at any such peak lies in the interval between the
two limiting values, enlarged by at most C/n on both sides. -/
theorem Frame.area (hw : Wells q t θ φ) (h : Frame q n s t (weight θ) (weight φ) x)
    (hr : Regularity q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L)
    (hi : Peak n x i) (hu : position n i ∈ band (margin (weight θ) (weight φ))) :
    let C := areaConstant q t (weight θ) (weight φ) L
    primitive q t (position n i) ∈ Set.Icc
      (primitive q t (weight θ)-C/n) (primitive q t (weight φ)+C/n) := by
  intro C
  have ha := admissible hw
  have hc := ha.1
  obtain ⟨h₁,h₂⟩ := ha.wells
  obtain ⟨h₃,h₄,h₅⟩ := locations hw
  have hm := primitive_mono q hw.1.2 h₃ h₄ h₅.le
  have ht := mul_le_mul_of_nonneg_left (h.localize hw hr hi hu) hr.pos.le
  rw [← mul_div_assoc] at ht
  change _ ≤ C/n at ht
  unfold nearest at ht
  rcases le_total |position n i-weight θ| |position n i-weight φ| with hl|hl
  · rw [min_eq_left hl] at ht
    have he := abs_le.mp ((hr.quadratic hw.1.2 hc h₁ hu hw.2.2.2.1.scaled).trans ht)
    constructor <;> linarith only [he.1,he.2,hm]
  rw [min_eq_right hl] at ht
  have he := abs_le.mp ((hr.quadratic hw.1.2 hc h₂ hu hw.2.2.2.2.scaled).trans ht)
  constructor <;> linarith only [he.1,he.2,hm]

/-- The cost of propagation between any two peaks differs from the full
instanton action in the exponent by at most a constant on the upper side. -/
theorem Frame.action_bound (hw : Wells q t θ φ) (h : Frame q n s t (weight θ) (weight φ) x)
    (hr : Regularity q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L)
    (hi : Peak n x i) (hj : Peak n x j)
    (hu : position n i ∈ band (margin (weight θ) (weight φ)))
    (hv : position n j ∈ band (margin (weight θ) (weight φ))) :
    n*(primitive q t (position n j)-primitive q t (position n i)) ≤
      n*instantonAction q t θ φ+2*areaConstant q t (weight θ) (weight φ) L := by
  have h₁ := (h.area hw hr hi hu).1
  have h₂ := (h.area hw hr hj hv).2
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := h.1; omega)
  rw [action_eq hw]
  have hh : primitive q t (position n j)-primitive q t (position n i) -
      (primitive q t (weight φ)-primitive q t (weight θ)) ≤
      (2*areaConstant q t (weight θ) (weight φ) L)/n := by
    rw [mul_div_assoc]
    linarith only [h₁,h₂]
  linarith only [(le_div_iff₀ hn).mp hh]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
