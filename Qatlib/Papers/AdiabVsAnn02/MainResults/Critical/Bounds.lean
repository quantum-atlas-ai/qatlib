/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Limited
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stability of bounded quantities under the scale operations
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

/-- Any fixed real number is bounded. -/
theorem fixed (U : Ultrafilter ℕ) (a : ℝ) : Limited U (fun _ => a) :=
  limited tendsto_const_nhds

/-- Adding two bounded quantities preserves boundedness. -/
theorem Limited.add (h : Limited U F) (g : Limited U G) :
    Limited U (fun n => F n+G n) := by
  obtain ⟨_,hf⟩ := h.limit
  obtain ⟨_,hg⟩ := g.limit
  exact limited (hf.add hg)

/-- Subtracting two bounded quantities preserves boundedness. -/
theorem Limited.sub (h : Limited U F) (g : Limited U G) :
    Limited U (fun n => F n-G n) := by
  obtain ⟨_,hf⟩ := h.limit
  obtain ⟨_,hg⟩ := g.limit
  exact limited (hf.sub hg)

/-- Multiplying two bounded quantities preserves boundedness. -/
theorem Limited.mul (h : Limited U F) (g : Limited U G) :
    Limited U (fun n => F n*G n) := by
  obtain ⟨_,hf⟩ := h.limit
  obtain ⟨_,hg⟩ := g.limit
  exact limited (hf.mul hg)

/-- Natural powers preserve boundedness. -/
theorem Limited.pow (h : Limited U F) (p : ℕ) : Limited U (fun n => F n^p) := by
  obtain ⟨_,hf⟩ := h.limit
  exact limited (hf.pow p)

/-- Absolute values preserve boundedness. -/
theorem Limited.abs (h : Limited U F) : Limited U (fun n => |F n|) := by
  obtain ⟨_,hf⟩ := h.limit
  exact limited hf.abs

/-- A denominator with positive limiting value preserves boundedness. -/
theorem Limited.div (h : Limited U F) (hg : Tendsto G U (𝓝 b)) (hb : 0 < b) :
    Limited U (fun n => F n/G n) := by
  obtain ⟨_,hf⟩ := h.limit
  exact limited (hf.div hg hb.ne')

/-- Multiplication by a factor with positive limiting value cannot hide
an unbounded quantity. -/
theorem Limited.cancel (h : Limited U (fun n => F n*G n))
    (hg : Tendsto G U (𝓝 b)) (hb : 0 < b) : Limited U F := by
  apply (h.div hg hb).congr
  filter_upwards [hg.eventually (lt_mem_nhds hb)] with n hn
  exact mul_div_cancel_right₀ _ (ne_of_gt hn)

/-- Absolute domination by a vanishing quantity forces convergence to zero. -/
theorem goes_zero (h : Tendsto G U (𝓝 0)) (he : ∀ᶠ n in U, |F n| ≤ G n) :
    Tendsto F U (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero.mpr (by
    simp only [Real.dist_eq,sub_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) he h)

/-- A strictly positive denominator tends to infinity when its reciprocal tends to zero. -/
theorem from_inverse (hp : ∀ᶠ n in U, 0 < F n)
    (h : Tendsto (fun n => 1/F n) U (𝓝 0)) : Tendsto F U atTop := by
  have ht : Tendsto (fun n => 1/F n) U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,hp.mono fun _ hh => one_div_pos.mpr hh⟩
  exact ht.inv_tendsto_nhdsGT_zero.congr' (Eventually.of_forall fun n => by simp)

/-- Divergence of the full size. -/
theorem size_top (hU : (U : Filter ℕ) ≤ atTop) : Tendsto N U atTop :=
  tendsto_atTop_mono (show ∀ n : ℕ, (n:ℝ) ≤ N n from fun _ => le_add_of_nonneg_right zero_le_one)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left hU)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
