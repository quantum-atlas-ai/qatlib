/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitObjective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer enclosures of all sufficient statistics of the physical data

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

/-- Scaled and centered first column. -/
def Row.first (w : Row) := w.logX.minus (Box.exactInt shift)

/-- Second column after the same change of coordinates. -/
def Row.second (w : Row) :=
  ((Box.exactInt 79).times w.first).plus (Box.exactInt (((80:ℤ)-w.n)*precision))

/-- The first predictor is computed with its exact centering. -/
theorem Row.Sound.first {w : Row} (h : w.Sound q) : w.first.Has (predictor w.n) :=
  h.1.minus (Box.integer shift)

/-- The second predictor may take either sign. -/
theorem Row.Sound.second {w : Row} (h : w.Sound q) : w.second.Has (residualSize w.n) := by
  refine (((Box.integer 79).times h.first).plus
    (Box.integer (((80:ℤ)-w.n)*precision))).congr ?_
  push_cast
  rfl

/-- Interval counterparts of the sufficient statistics. -/
structure Totals where
  /-- Sample count. -/
  count : Box
  /-- Sum of the first column. -/
  x : Box
  /-- Sum of second column. -/
  z : Box
  /-- Sum of log gaps. -/
  y : Box
  /-- Sum of squared first predictors. -/
  xx : Box
  /-- Product sum of predictors. -/
  xz : Box
  /-- Sum of squared second predictors. -/
  zz : Box
  /-- Product sum of the first column with response. -/
  xy : Box
  /-- Product sum of the second column with response. -/
  zy : Box

/-- Add one row of interval data. -/
def Totals.add (m : Totals) (X Z Y : Box) : Totals :=
  ⟨(Box.exactInt 1).plus m.count,X.plus m.x,Z.plus m.z,Y.plus m.y,
    (X.times X).plus m.xx,(X.times Z).plus m.xz,(Z.times Z).plus m.zz,
    (X.times Y).plus m.xy,(Z.times Y).plus m.zy⟩

/-- Exact integer accumulation of endpoint pairs. -/
def totals : List Row → Totals
  | [] =>
    let z := Box.exactInt 0
    ⟨z,z,z,z,z,z,z,z,z⟩
  | w::ws => (totals ws).add w.first w.second w.logY

/-- Meaning of the enclosure of all nine moments. -/
structure Totals.Has (m : Totals) (u : Moments) : Prop where
  count : m.count.Has u.count
  x : m.x.Has u.x
  z : m.z.Has u.z
  y : m.y.Has u.y
  xx : m.xx.Has u.xx
  xz : m.xz.Has u.xz
  zz : m.zz.Has u.zz
  xy : m.xy.Has u.xy
  zy : m.zy.Has u.zy

/-- A row-wise verified list gives moment enclosures for the physical sizes
in the original order. -/
theorem totals_sound {ws : List Row} (h : ∀ w ∈ ws, w.Sound q) :
    (totals ws).Has (moments q (ws.map Row.n)) := by
  induction ws with
  | nil =>
    have he : (Box.exactInt 0).Has 0 := by simpa using Box.integer 0
    exact ⟨he,he,he,he,he,he,he,he,he⟩
  | cons w ws ih =>
    have hu := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hw := h w (List.mem_cons_self)
    have hx := hw.first
    have hz := hw.second
    have hy := hw.2
    have ho : (Box.exactInt 1).Has 1 := by simpa using Box.integer 1
    exact ⟨ho.plus hu.count,hx.plus hu.x,hz.plus hu.z,hy.plus hu.y,
      (hx.times hx).plus hu.xx,(hx.times hz).plus hu.xz,(hz.times hz).plus hu.zz,
      (hx.times hy).plus hu.xy,(hz.times hy).plus hu.zy⟩

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
