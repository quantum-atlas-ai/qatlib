/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Grid
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform upper comparison on the moving lattice core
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

variable {z : ℝ}

/-- A fixed point between the wells eventually lies in the interior
of the rounded core together with the adjacent lattice step. -/
theorem corridor_eventually (hc : Admissible a b c) (hL : 1 ≤ L)
    (hH : 1 ≤ H) (hz : z ∈ Set.Ioo a b) :
    ∀ᶠ n : ℕ in atTop, ∃ i j, Corridor n a b z L (layerScale H n) i j := by
  have ht := (scale_limit H).const_mul (2*L+3)
  rw [mul_zero] at ht
  filter_upwards [scale_eventually hH,ht.eventually (gt_mem_nhds (sub_pos.mpr hz.1)),
    ht.eventually (gt_mem_nhds (sub_pos.mpr hz.2))] with n hn ha hb
  exact corridor hc hL hn (le_of_lt ha) (le_of_lt hb)

/-- Every site between these endpoints is sufficiently far from
both contacts for the reduced-phase comparison. -/
theorem Corridor.inside (h : Corridor n a b z L d i j) (hc : Admissible a b c)
    (hL : 1 ≤ L) (hd : 0 < d) (hi : i ≤ k) (hj : k ≤ j) :
    position n k ∈ band (2*c) ∧ 2*L*d ≤ nearest a b (position n k) := by
  have h₁ := h.2.2.2.1.trans (position_mono n hi)
  have h₂ := (position_mono n hj).trans h.2.2.2.2.1
  have he := mul_pos (zero_lt_one.trans_le hL) hd
  refine ⟨⟨?_,?_⟩,le_min ?_ ?_⟩
  · linarith only [hc.2.1,he,h₁]
  · linarith only [hc.2.2.2,he,h₂]
  · exact le_trans (by linarith only [h₁]) (le_abs_self _)
  exact le_trans (by linarith only [h₂]) (neg_le_abs _)

/-- Interior comparison for the positive finite mode on this corridor.
The two ends contribute the two decaying exponentials. -/
theorem Frame.core (hw : Wells q t θ φ)
    (hf : Frame q n s t (weight θ) (weight φ) x) (hc : Admissible (weight θ) (weight φ) c)
    (hr : Regularity q t (weight θ) (weight φ) c L)
    (hh : Suitable q t (weight θ) (weight φ) c L H) (h : Scale H n d)
    (hn : 1/(n:ℝ) ≤ c) (he : Corridor n (weight θ) (weight φ) z L d i j)
    (hi : i ≤ k) (hj : k ≤ j) :
    let f := travel q t (weight θ) (weight φ) d (-1) n
    x k ≤ exp (f i-f k)+exp (f k-f j) := by
  intro f
  apply hf.2.1.upper he.1 _ hi hj
  intro m h₁ h₂
  obtain ⟨hu,hv⟩ := he.inside hc hr.1 h.2.2.1 h₁.le h₂.le
  exact hf.inward hw hc.1 hr hh h hn hu hv

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
