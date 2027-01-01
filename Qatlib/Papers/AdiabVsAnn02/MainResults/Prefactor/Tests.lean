/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two strict comparison tests with logarithmic total correction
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

variable {L d σ H : ℝ}

/-- Positive tilt yields a strict lower comparison throughout the
interior, with no exception for a turning point. -/
theorem Frame.outward (hw : Wells q t θ φ)
    (hf : Frame q n s t (weight θ) (weight φ) x) (hc : 0 < c)
    (hr : Regularity q t (weight θ) (weight φ) c L)
    (hh : Suitable q t (weight θ) (weight φ) c L H) (h : Scale H n d)
    (hn : 1/(n:ℝ) ≤ c) (hu : position n i ∈ band (2*c)) :
    LowerTest q n s x (travel q t (weight θ) (weight φ) d 1 n) i := by
  have hi := (neighbors hc hn hu).2.2.1
  have hg := outward_gain (momentum_nonneg q hw.1.2 (interior hc hi))
    (shield_bounds h.2.2.1 _ _ _).1.le hr.1 (hr.2.2.1 _ hi) (shield_lower h.2.2.1 _ _ _)
  have ht := hh.gain hw.1.2 hc hi hr.pos h (show d^2 ≤ 4*L*(
      cosh (momentum q t (position n i)+shield d (weight θ) (weight φ) (position n i))-
      cosh (momentum q t (position n i))) by linarith only [hg,sq_nonneg d])
  have hm := hf.combined hw hc hi
  rw [budget,add_div] at ht
  intro e he
  have hx := (abs_le.mp (hf.transfer_error hw hc hr h (show |(1:ℝ)| = 1 by norm_num)
    hn hu he)).1
  rw [incline,one_mul] at hx
  constructor
  · linarith only [(abs_le.mp hm.1).2,ht,hx]
  linarith only [hm.2,ht,hx]

/-- The negative tilt gives the opposite strict comparison on the
central interval, with a boundary loss of order one over the square root of n. -/
theorem Frame.inward (hw : Wells q t θ φ)
    (hf : Frame q n s t (weight θ) (weight φ) x) (hc : 0 < c)
    (hr : Regularity q t (weight θ) (weight φ) c L)
    (hh : Suitable q t (weight θ) (weight φ) c L H) (h : Scale H n d)
    (hn : 1/(n:ℝ) ≤ c) (hu : position n i ∈ band (2*c))
    (hz : 2*L*d ≤ nearest (weight θ) (weight φ) (position n i)) :
    UpperTest q n s x (travel q t (weight θ) (weight φ) d (-1) n) i := by
  have hi := (neighbors hc hn hu).2.2.1
  have hs := shield_bounds h.2.2.1 (weight θ) (weight φ) (position n i)
  have hg := inward_gain hs.1.le hs.2 hr.1 h.2.2.1 (hr.2.2.1 _ hi)
    (shield_lower h.2.2.1 _ _ _) hz
  have ht := hh.gain hw.1.2 hc hi hr.pos h hg.2
  have hm := hf.combined hw hc hi
  rw [budget,add_div] at ht
  intro e he
  have hx := (abs_le.mp (hf.transfer_error hw hc hr h (show |(-1:ℝ)| = 1 by norm_num)
    hn hu he)).2
  rw [incline,neg_one_mul,← sub_eq_add_neg] at hx
  linarith only [(abs_le.mp hm.1).1,ht,hx]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
