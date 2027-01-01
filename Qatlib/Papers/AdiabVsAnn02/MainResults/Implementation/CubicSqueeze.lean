/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicPhysical
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sharp lower bound for every minimizing time and the matching upper bound at balance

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
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {I J₁ : ℕ → ℕ}
  {X Y : ℕ → ℕ → ℝ} {S T Z A B K₁ K₂ : ℕ → ℝ} {α β γ : ℝ}
open Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
  (margin band nearest nearest_nonneg margin_bounds potential_change)
variable {P : ℕ → Finset ℕ} {F G : ℝ → ℝ}
variable {μ ν p l₀ r₀ : ℝ}
variable {σ D H G₀ W : ℝ} {I₁ I₂ : ℕ → ℕ}
variable {e τ ρ ξ η : ℝ}

/-- Prefactor in physical energy units. -/
def prefactor (q : ℕ) (t a b c : ℝ) := kernel q t a b c/4

/-- Every sufficiently small physical gap has at least this normalized
size in the limit. -/
theorem Physical.lower (h : Physical U q t κ S A B X Y) (hw : Wells q t θ φ)
    (hq : 3 ≤ q) (hm : Median q t (weight θ) (weight φ) c (instantonAction q t θ φ/2))
    (hx : x < prefactor q t (weight θ) (weight φ) c) :
    ∀ᶠ n in U, x < reduced n (instantonAction q t θ φ) (symGapAt q n (whenAt n t (S n))) := by
  have hu := grid_limit h.first.large ((locations hw).1.1.trans hm.inner.1).le
  have ht := interior_right h.first.large (hm.inner.2.trans (locations hw).2.1.2) hu
  have he : 4*x < kernel q t (weight θ) (weight φ) c := by
    unfold prefactor at hx
    linarith only [hx]
  filter_upwards [(h.factored hw hq hm).eventually (lt_mem_nhds he),ht,h.first.low,
    h.second.low,h.positive,h.ortho,(eventually_ge_atTop 1).filter_mono h.first.large]
    with n hn hi hf hg hp ho hk
  have hv := overlap_bound hf.toState hg.toState ho hi.le
  have hr : 0 < reduced n (instantonAction q t θ φ) (symGapAt q n (whenAt n t (S n))) :=
    div_pos hp (gap_scale_pos hk _)
  linarith only [hn,mul_le_mul_of_nonneg_left hv (mul_pos (by norm_num : (0:ℝ) < 8) hr).le]

/-- A balanced point attains the limiting lower bound by saturation of
the off-diagonal projection. -/
theorem Physical.balanced (h : Physical U q t κ S A B X Y) (hw : Wells q t θ φ)
    (hq : 3 ≤ q) (hm : Median q t (weight θ) (weight φ) c (instantonAction q t θ φ/2))
    (hb : ∀ᶠ n in U, overlap (cut n) (X n) (X n) = 1/2) :
    Tendsto (fun n => reduced n (instantonAction q t θ φ) (symGapAt q n (whenAt n t (S n)))) U
      (𝓝 (prefactor q t (weight θ) (weight φ) c)) := by
  have hu := grid_limit h.first.large ((locations hw).1.1.trans hm.inner.1).le
  have ht := h.balanced_limit hw hq (I := grid c) ⟨c,hm.inner,hu⟩ hb
  have he := ((h.factored hw hq hm).div ht (by norm_num)).div_const 8
  rw [show kernel q t (weight θ) (weight φ) c/(1/2)/8 =
    prefactor q t (weight θ) (weight φ) c by unfold prefactor; ring] at he
  apply he.congr'
  filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  rw [Pi.div_apply,mul_div_cancel_right₀ _ hn.ne']
  ring

/-- Actual path minimum in the symmetric space, with convergence of the
ratio rather than its logarithm. -/
theorem symmetric_limit (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hm : Median q t (weight θ) (weight φ) c (instantonAction q t θ φ/2)) :
    Tendsto (fun n => reduced n (instantonAction q t θ φ) (symGap q n)) atTop
      (𝓝 (prefactor q t (weight θ) (weight φ) c)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    apply all_limits
    intro U hU
    choose T ht he using symmetric_attains q
    obtain ⟨S,hs⟩ := ActionRate.select (((minimizing_times hw hq).filter_mono hU).mono
      fun n hn => hn _ (ht n) (he n))
    obtain ⟨X,hp⟩ := ActionRate.select hs
    obtain ⟨κ,A,B,Y,h⟩ := physical hU (hp.mono fun _ hn => hn.1)
    filter_upwards [hp,h.lower hw hq hm hx] with n hn hh
    rwa [hn.2,he n] at hh
  intro y hy
  apply all_limits
  intro U hU
  obtain ⟨S,hs⟩ := ActionRate.select ((balanced_times hw hq).filter_mono hU)
  obtain ⟨X,hp⟩ := ActionRate.select hs
  obtain ⟨κ,A,B,Y,h⟩ := physical hU (hp.mono fun _ hn => hn.1)
  have hl := h.balanced hw hq hm (hp.mono fun _ hn => hn.2)
  filter_upwards [hp,hl.eventually (gt_mem_nhds hy),(eventually_ge_atTop 1).filter_mono hU]
    with n hn hh he
  have ht := hn.1.mode.time
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (minimum_le q n ⟨ht.1,ht.2.le⟩)
    (gap_scale_pos he _).le) hh

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
