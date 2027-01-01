/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform control away from the turning point and at the rounded center

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}
variable {r : ℝ}

/-- The amplitudes vary continuously in both position and detuning. -/
theorem Wing.gain_cont (hw : Wing q t a b) (hx : x ∈ lane a b) (κ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => gain q t a b p.2 p.1) (x,κ) := by
  have h₁ := (hw.log_derivative hx 0).continuousAt
  have h₂ := (hw.log_derivative hx 1).continuousAt
  have ha : ContinuousAt (fun p : ℝ × ℝ => p.1) (x,κ) := continuousAt_fst
  have hb : ContinuousAt (fun p : ℝ × ℝ => p.2) (x,κ) := continuousAt_snd
  refine (((continuousAt_const (y := (1:ℝ))).sub hb).mul ?_).add (hb.mul ?_)
  · exact ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1) (x := (x,κ)) h₁ ha
  exact ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1) (x := (x,κ)) h₂ ha

/-- Bound the logarithm of the amplitude on a closed interval. -/
theorem Wing.gain_bound (hw : Wing q t a b) (hJ : Zone a b J) (M : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ J, ∀ κ : ℝ, |κ| ≤ M → |gain q t a b κ x| ≤ B := by
  obtain ⟨B,hb,h⟩ := bound_compact (hJ.compact.prod (isCompact_Icc (a := -M) (b := M)))
    (F := fun p => gain q t a b p.2 p.1)
    (fun p hp => hw.gain_cont (hJ.inside hp.1) p.2)
  exact ⟨B,hb,fun x hx κ hk => h (x,κ) ⟨hx,abs_le.mp hk⟩⟩

/-- Positive action bounded away from zero on a compact punctured region. -/
theorem Wing.path_floor (hw : Wing q t a b) (hJ : Zone a b J) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ J, r ≤ |x-a| → c ≤ path q t a b x := by
  let S := J ∩ {x | r ≤ |x-a|}
  have hc : IsCompact S := hJ.compact.inter_right (isClosed_le continuous_const (by fun_prop))
  by_cases h : S.Nonempty
  · obtain ⟨x,hx,he⟩ := hc.exists_isMinOn h (f := path q t a b)
      (fun _ hz => (hw.path_derivative (hJ.inside hz.1)).continuousAt.continuousWithinAt)
    have hn : x ≠ a := sub_ne_zero.mp (abs_pos.mp (hr.trans_le hx.2))
    exact ⟨_,hw.path_pos (hJ.inside hx.1) hn,fun _ hu hv => he ⟨hu,hv⟩⟩
  exact ⟨1,zero_lt_one,fun x hx he => (h ⟨x,hx,he⟩).elim⟩

/-- A cutoff in a fixed annulus costs only the square of the mesh even
for the unnormalized trial. -/
theorem Wing.annulus (hw : Wing q t a b) (hr : Window a b r) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ κ : ℝ, |κ| ≤ M → ∀ i : ℕ,
      |position n i-a| ∈ Set.Icc (r/2) (3*r) → |sample q n t a b κ 0 i| ≤ step n := by
  obtain ⟨B,_,hb⟩ := hw.gain_bound hr.zone M
  obtain ⟨c,hc,h⟩ := hw.path_floor hr.zone (half_pos hr.pos)
  filter_upwards [eventually_ge_atTop 1,
    absorb le_rfl tendsto_const_nhds (neg_neg_of_pos hc) (exp B) 1] with n hn ht
  intro κ hk i hi
  have hp := hr.pos
  have hx := mem_box.mpr (show |position n i-a| ≤ 4*r by linarith only [hi.2,hp])
  have hu := h _ hx hi.1
  have hv := (abs_le.mp (hb _ hx _ hk)).2
  rw [pow_one,mul_zero,exp_zero,mul_right_comm,← exp_add] at ht
  rw [abs_of_pos (sample_pos _ _ _ _ _ _ _ _),step,le_div_iff₀ (by positivity)]
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
  unfold sample wave
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n),hv]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
