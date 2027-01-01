/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Coordinates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuity of the normalized field parameters and their slopes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}

variable {ι : Type*} {L : Filter ι} {S A B C D X : ι → ℝ}

/-- Both radical denominators remain positive throughout the open path. -/
theorem radial_pos (hs : s < 1) (u : ℝ) : 0 < radial s u :=
  (sub_pos.mpr hs).trans_le (radial_lower s u)

/-- Compact layer coordinates give a positive denominator even at zero. -/
theorem factor_den (hu : u ∈ Set.Icc (0:ℝ) 1) : 0 < √u+rootAtSplit*√(1-u) := by
  have hp := root_pos
  rcases hu.1.eq_or_lt with h|h
  · rw [← h]
    simp [hp]
  exact add_pos_of_pos_of_nonneg (sqrt_pos.mpr h) (by positivity)

/-- The change of layer coordinates is uniformly free of zeros on the interval. -/
theorem factor_positive (hu : u ∈ Set.Icc (0:ℝ) 1) : 0 < factor u rootAtSplit :=
  div_pos (by positivity) (factor_den hu)

/-- The spin span is continuous at either endpoint as well as inside. -/
theorem span_cont (hu : Tendsto A L (𝓝 u)) :
    Tendsto (fun n => span (A n)) L (𝓝 (span u)) :=
  (hu.mul (tendsto_const_nhds.sub hu)).sqrt

/-- Continuous radial splitting. -/
theorem radial_cont (hs : Tendsto S L (𝓝 s)) (hu : Tendsto A L (𝓝 u)) :
    Tendsto (fun n => radial (S n) (A n)) L (𝓝 (radial s u)) :=
  (((tendsto_const_nhds.sub hs).pow 2).add ((hs.mul hu).pow 2)).sqrt

/-- The divided differences used here extend continuously through the split. -/
theorem slope_cont {c f : ℝ} (ha : Tendsto A L (𝓝 a)) (hb : Tendsto B L (𝓝 b))
    (hc : Tendsto C L (𝓝 c)) (hd : Tendsto D L (𝓝 d)) (hf : Tendsto X L (𝓝 f))
    (hp : 0 < c) (hq : 0 < d) :
    Tendsto (fun n => slope (A n) (B n) (C n) (D n) (X n)) L (𝓝 (slope a b c d f)) :=
  (hb.sub ((ha.div hd hq.ne').mul hf)).div hc hp.ne'

/-- Both normalized coordinates and the slope of the unnormalized length
converge along every convergent choice of times. -/
theorem field_cont (hs : Tendsto S L (𝓝 s)) :
    Tendsto (fun n => length (S n)) L (𝓝 (length s)) ∧
      Tendsto (fun n => first (S n)) L (𝓝 (first s)) ∧
      Tendsto (fun n => second (S n)) L (𝓝 (second s)) ∧
      Tendsto (fun n => fieldSlope (S n)) L (𝓝 (fieldSlope s)) := by
  have hl : Tendsto (fun n => length (S n)) L (𝓝 (length s)) :=
    ((hs.pow 2).add ((tendsto_const_nhds.sub hs).pow 2)).sqrt
  have hp := length_pos s
  exact ⟨hl,hs.div hl hp.ne',(tendsto_const_nhds.sub hs).div hl hp.ne',
    (((hs.add_const critical).sub_const 1).const_mul 2).div (hl.add_const _)
      (add_pos hp (length_pos critical)).ne'⟩

/-- Continuous variation of the tilt. -/
theorem tilt_cont (hs : Tendsto S L (𝓝 s)) (hu : Tendsto A L (𝓝 u)) (ht : s < 1) :
    Tendsto (fun n => tilt (S n) (A n)) L (𝓝 (tilt s u)) := by
  have ha := radial_cont hs hu
  have hb := radial_cont hs (tendsto_const_nhds (x := center))
  have hp := radial_pos ht u
  have hq := radial_pos ht center
  exact ((hs.const_mul 3).div_const 4).mul
    (slope_cont (hs.mul_const _) hs ha hb
      (((hs.pow 2).mul (hu.add_const _)).div (ha.add hb) (add_pos hp hq).ne') hp hq)

/-- Continuous variation of the detuning coefficient. -/
theorem detuning_cont (hs : Tendsto S L (𝓝 s)) (hu : Tendsto A L (𝓝 u)) :
    Tendsto (fun n => detuning (S n) (A n)) L (𝓝 (detuning s u)) := by
  obtain ⟨hl,_,_,hf⟩ := field_cont hs
  have hh (a b : ℝ) := slope_cont (tendsto_const_nhds (x := a))
    (tendsto_const_nhds (x := b)) hl tendsto_const_nhds hf (length_pos s) (length_pos critical)
  exact (((hh _ _).neg).mul (span_cont hu)).add ((hh _ _).mul (tendsto_const_nhds.sub hu))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
