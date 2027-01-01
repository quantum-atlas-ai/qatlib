/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Moving link equations in the interior and in a shrinking terminal region
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}

/-- Deviations of the sum of both directed links from its continuum value
are bounded by the two row errors. -/
theorem Regular.links (h : Regular n s) (hi : i ≤ n) (b : Fin 2) :
    |leftHop n i s b+rightHop n i s b-(1-s)*middle n i| ≤
      uniformError n s+curvature n s (pos n i)+1/(N n*(1-s)) := by
  have he := abs_le.mp (h.accuracy hi b)
  have hh := correction_bound n i h.time
  have hp : 0 ≤ 1/(N n*(1-s)) := hh.1.trans hh.2
  unfold expanded valley site at he
  unfold correction at hh
  unfold middle
  exact abs_le.mpr ⟨by linarith only [he.2,hh.2],by linarith only [he.1,hh.1,hp]⟩

/-- Along a moving row the total kinetic coefficient is within bounded
distance of the continuum expression whenever the curvature cost is bounded. -/
theorem Setup.link_sum (g : Setup U S X) (hi : ∀ᶠ n in U, I n ≤ n)
    (hc : Limited U (fun n => curvature n (S n) (pos n (I n)))) (C : ℕ → Fin 2) :
    Limited U (fun n => leftHop n (I n) (S n) (C n)+rightHop n (I n) (S n) (C n)-
      (1-S n)*middle n (I n)) := by
  have he := limited ((fixed U 1).div_top g.field)
  apply (((limited g.small).add hc).add he).le
  filter_upwards [g.modes,hi] with n hn hh
  exact hn.path.links hh _

/-- Drift remains bounded when the field to transverse-span ratio does. -/
theorem Setup.link_diff (g : Setup U S X) (hi : ∀ᶠ n in U, I n ≤ n)
    (hr : Limited U (fun n => (1-S n)/span (pos n (I n)))) (C : ℕ → Fin 2) :
    Limited U (fun n => leftHop n (I n) (S n) (C n)-rightHop n (I n) (S n) (C n)) := by
  apply (hr.add (fixed U 1)).le
  filter_upwards [g.modes,hi] with n hn hh
  have ht := hn.path
  apply (hop_drift ht.size hh ht.time _ ht.field).trans
  apply add_le_add_left
  rw [le_div_iff₀ (span_pos (pos_range hh)),drive]
  have hc := sub_pos.mpr ht.time.2
  linarith only [mul_le_mul_of_nonneg_left (drift_span ht.size hh) hc.le,hc]

/-- If the physical kinetic scale diverges, the directed left link has
half the limiting total strength. -/
theorem Setup.left_limit (g : Setup U S X) (hi : ∀ᶠ n in U, I n ≤ n)
    (hc : Limited U (fun n => curvature n (S n) (pos n (I n))))
    (hr : Limited U (fun n => (1-S n)/span (pos n (I n)))) (C : ℕ → Fin 2)
    (ht : Tendsto F U atTop)
    (ha : Tendsto (fun n => (1-S n)*middle n (I n)/F n) U (𝓝 a)) :
    Tendsto (fun n => leftHop n (I n) (S n) (C n)/F n) U (𝓝 (a/2)) := by
  have hh := ((g.link_sum hi hc C).add (g.link_diff hi hr C)).div_top ht
  have he := (hh.add ha).div_const 2
  rw [zero_add] at he
  apply he.congr'
  exact Eventually.of_forall fun n => by ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
