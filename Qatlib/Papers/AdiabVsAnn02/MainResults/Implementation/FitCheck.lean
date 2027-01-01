/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitTotals
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitBest
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of the exponential coefficient by nine exact interval sums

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

namespace Totals

variable (m : Totals)

/-- Interval forms of the two centered sums of squares and three mixed sums. -/
def varX := (m.count.times m.xx).minus (m.x.times m.x)

/-- Centered cross product of the predictors. -/
def covXZ := (m.count.times m.xz).minus (m.x.times m.z)

/-- Centered square of the second predictor. -/
def varZ := (m.count.times m.zz).minus (m.z.times m.z)

/-- Response cross product with the first predictor. -/
def covXY := (m.count.times m.xy).minus (m.x.times m.y)

/-- Response cross product with the second predictor. -/
def covZY := (m.count.times m.zy).minus (m.z.times m.y)

/-- Common positive denominator of the regression coefficient. -/
def det := (m.varX.times m.varZ).minus (m.covXZ.times m.covXZ)

/-- Numerator corresponding to the coefficient of the negative size. -/
def num := (m.varX.times m.covZY).minus (m.covXZ.times m.covXY)

/-- Check the three positive pivots and the directed coefficient bounds.
The final reported integer bounds use a common scale of one billion. -/
def check (L U : ℕ) :=
  decide (0 < m.count.lo) && decide (0 < m.varX.lo) && decide (0 < m.det.lo) &&
  decide ((L:ℤ)*m.det.hi ≤ 1000000000*m.num.lo) &&
  decide (1000000000*m.num.hi ≤ (U:ℤ)*m.det.lo)

variable {m : Totals} {v : Moments}

/-- Decode the positivity and the two division tests. -/
theorem valid (h : m.Has v) (hc : m.check L U = true) :
    0 < v.count ∧ 0 < v.varX ∧ 0 < v.det ∧
      v.num/v.det ∈ Set.Icc ((L:ℝ)/1000000000) ((U:ℝ)/1000000000) := by
  have hv := (h.count.times h.xx).minus (h.x.times h.x)
  have hj := (h.count.times h.xz).minus (h.x.times h.z)
  have hw := (h.count.times h.zz).minus (h.z.times h.z)
  have hk := (h.count.times h.xy).minus (h.x.times h.y)
  have hl := (h.count.times h.zy).minus (h.z.times h.y)
  have hd : m.det.Has v.det := (hv.times hw).minus (hj.times hj)
  have hn : m.num.Has v.num := (hv.times hl).minus (hj.times hk)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hc,hx⟩,hp⟩,h₁⟩,h₂⟩ := hc
  have he : 0 < v.det := (Int.cast_pos.mpr hp).trans_le hd.1
  refine ⟨(Int.cast_pos.mpr hc).trans_le h.count.1,(Int.cast_pos.mpr hx).trans_le hv.1,he,?_,?_⟩
  · rw [div_le_div_iff₀ (by norm_num) he]
    have ht : (L:ℝ)*m.det.hi ≤ 1000000000*m.num.lo := by exact_mod_cast h₁
    linarith only [ht,mul_le_mul_of_nonneg_left hd.2 (Nat.cast_nonneg L),hn.1]
  rw [div_le_div_iff₀ he (by norm_num)]
  have ht : 1000000000*(m.num.hi:ℝ) ≤ U*(m.det.lo:ℝ) := by exact_mod_cast h₂
  linarith only [ht,mul_le_mul_of_nonneg_left hd.1 (Nat.cast_nonneg U),hn.2]

end Totals

/-- The explicit set of sizes used for the independent comparison. -/
def sizes := (List.range 21).map (fun i => 60+2*i)

/-- A global best log-linear fit over three unconstrained real parameters,
together with a certified interval for the exponential coefficient. -/
def Report (q L U : ℕ) :=
  ∃ a p c : ℝ, Optimal q sizes a p c ∧
    c ∈ Set.Icc ((L:ℝ)/1000000000) ((U:ℝ)/1000000000)

/-- Every row must bind to its actual physical gap. -/
theorem report {ws : List Row} (hs : ws.map Row.n = sizes)
    (h : ∀ w ∈ ws, w.Sound q) (hc : (totals ws).check L U = true) :
    Report q L U := by
  have ht := totals_sound h
  rw [hs] at ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Totals.valid ht hc
  obtain ⟨a,p,hp⟩ := unique_fit rfl h₁ h₂ h₃
  exact ⟨a,p,_,hp,h₄⟩

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
