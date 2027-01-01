/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Regression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The minimum of the polyline in Figure 9

Use the original page-fourteen vector path in hundredths of its drawing
units. Its minimum is a displayed measurement, distinct from minimization
of the continuous physical spectrum.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {t : ℝ}

open Inertia.Plot

/-- All ordered vertices of the Figure 9 polyline on the fixed page. -/
def curve : Data :=
  [(160965,714833),(161606,714367),(162831,713375),(165340,711392),(170356,707425),
   (180331,699550),(190306,691617),(200340,683742),(210315,675750),(220348,667758),
   (230323,659767),(240298,651658),(250331,643492),(260306,635267),(270340,626925),
   (280315,618525),(290290,610008),(300323,601317),(310298,592508),(320331,583525),
   (330306,574367),(340281,564975),(350314,555350),(360289,545492),(365306,540417),
   (375281,529975),(380298,524550),(385314,519009),(390273,513292),(395289,507342),
   (405264,495267),(406548,493925),(407773,492700),(409056,491767),(410281,491184),
   (410923,491125),(411564,491184),(412148,491417),(412789,491884),(413431,492584),
   (414014,493459),(414656,494509),(415298,495792),(416523,498767),(417806,502092),
   (420256,508800),(421539,511950),(424048,517900),(426556,523384),(429006,528517),
   (431514,533359),(434023,537967),(436531,542400),(439039,546659),(444056,554767),
   (449014,562525),(459048,577925),(460798,580842),(462606,583992),(464414,587433),
   (465289,589300),(466223,591400),(467098,593792),(468031,596533),(468614,598808),
   (469256,601492),(469898,604875),(470481,609250),(471123,615492),(471764,625058),
   (472406,642033),(472989,676333),(473398,714833)]

/-- The raw vertex with smallest vertical coordinate is unique. -/
theorem curve_min : (410923,491125) ∈ curve ∧ ∀ u ∈ curve,
    491125 ≤ u.2 ∧ (u.2 = 491125 → u.1 = 410923) := by
  decide +kernel

/-- Horizontal calibration of the plotted gap at n = 300. -/
def displayTime (x : ℝ) := (x-160965)/312433

/-- Vertical calibration of the plotted gap at n = 300. -/
def displayGap (y : ℝ) := (y-468375)/246458

/-- Raw affine interpolation of two coordinates. -/
def interpolate (u v : ℕ) (t : ℝ) := (1-t)*u+t*v

/-- Every segment, even between nonadjacent vertices, is above the
lowest vertex and can touch it only at its displayed time. -/
theorem curve_segment {u v : ℕ × ℕ} (hu : u ∈ curve) (hv : v ∈ curve)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    displayGap 491125 ≤ displayGap (interpolate u.2 v.2 t) ∧
      (displayGap (interpolate u.2 v.2 t) = displayGap 491125 →
        displayTime (interpolate u.1 v.1 t) = displayTime 410923) := by
  obtain ⟨hu₀,hu₁⟩ := curve_min.2 _ hu
  obtain ⟨hv₀,hv₁⟩ := curve_min.2 _ hv
  have ha : 0 ≤ (1-t)*((u.2:ℝ)-491125) :=
    mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (by exact_mod_cast hu₀))
  have hb : 0 ≤ t*((v.2:ℝ)-491125) := mul_nonneg ht.1 (sub_nonneg.mpr (by exact_mod_cast hv₀))
  unfold displayGap displayTime interpolate
  refine ⟨by linarith only [ha,hb],fun he => ?_⟩
  have hu' : (1-t)*((u.1:ℝ)-410923) = 0 := by
    rcases mul_eq_zero.mp (ha.antisymm' (by linarith only [hb,he])) with h|h
    · rw [h,zero_mul]
    rw [hu₁ (by exact_mod_cast sub_eq_zero.mp h)]
    norm_num
  have hv' : t*((v.1:ℝ)-410923) = 0 := by
    rcases mul_eq_zero.mp (hb.antisymm' (by linarith only [ha,he])) with h|h
    · rw [h,zero_mul]
    rw [hv₁ (by exact_mod_cast sub_eq_zero.mp h)]
    norm_num
  linarith only [hu',hv']

/-- The unique bottom of the Figure 9 trace rounds to 0.800. -/
theorem displayed_minimum :
    displayTime 410923 = 249958/312433 ∧ displayGap 491125 = 11375/123229 ∧
    0.7995 < displayTime 410923 ∧ displayTime 410923 < 0.8005 := by
  norm_num [displayTime,displayGap]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
