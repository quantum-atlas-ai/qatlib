/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relative error comparison within a single directed interval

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

/-- The exponential tilt is nondecreasing along the directed interval. -/
theorem sample_growth (hD : 0 < D) (hx : widthAt n ≤ σ*(position n i-a))
    (q : ℕ) (t b κ : ℝ) :
    sample q n t a b κ 0 i ≤ sample q n t a b κ (σ*D*widthAt n) i := by
  have hp : 0 ≤ widthAt n := sqrt_nonneg _
  have hh := mul_nonneg (hp.trans hx) (mul_nonneg hD.le hp)
  unfold sample wave
  rw [exp_le_exp]
  linarith only [hh]

/-- Rewrite a residual using a strictly positive reference value. -/
theorem residual_factored (q n : ℕ) (s E : ℝ) (hf : 0 < f i) :
    residual q n s E f i = (localValue q n s f i-E)*f i := by
  rw [sub_mul,value_mul hf,residual]

private theorem compare_amplitudes (hε : 0 < ε) (hf : 0 < x) (hg : x ≤ y)
    (he : |E-z| ≤ C*h^2) (hu : |u-z| ≤ L*h^2)
    (hv : z+(C+|α| *(L+C)/ε)*h^2 ≤ v) :
    |α*((u-E)*x)| ≤ ε*((v-E)*y) := by
  have h₁ : |u-E| ≤ (L+C)*h^2 := by
    rw [add_mul]
    exact (abs_sub_le _ z _).trans
      (add_le_add hu ((abs_sub_comm _ _).trans_le he))
  have h₂ : |α| * |u-E| ≤ ε*(v-E) := by
    have he' : |α| *(L+C)/ε*h^2 ≤ v-E := by
      linarith only [hv,(abs_le.mp he).2]
    apply (mul_le_mul_of_nonneg_left h₁ (abs_nonneg α)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left he' hε.le)
    exact le_of_eq (by rw [← mul_assoc,← mul_assoc, mul_div_cancel₀ _ hε.ne'])
  rw [abs_mul,abs_mul,abs_of_pos hf,← mul_assoc,← mul_assoc ε]
  exact mul_le_mul h₂ hg hf.le ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans h₂)

/-- At distances at least one expanded unit, a sufficiently large but
vanishing tilt dominates the entire error of the untilted wave. -/
theorem Reach.dominate (h : Reach q t a b σ d G₀) (hU : (U : Filter ℕ) ≤ atTop)
    (hk : Tendsto S U (𝓝 κ)) (he : Accurate U q t a b S A) (α : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in U, ∀ i, Within (Set.uIcc a d) n i →
      widthAt n ≤ σ*(position n i-a) →
      |α*residual q n (whenAt n t (S n)) (A n) (sample q n t a b (S n) 0) i| ≤
        ε*residual q n (whenAt n t (S n)) (A n)
          (sample q n t a b (S n) (σ*D*widthAt n)) i := by
  obtain ⟨C,hc,he⟩ := he
  obtain ⟨L,hl,hu⟩ := h.untilted h.zone (|κ|+1)
  have hg : 0 < C+|α| *(L+C)/ε := by positivity
  obtain ⟨D,hd,hv⟩ := h.tilted h.zone (|κ|+1) hg
  have hs : |σ| = 1 := by rcases h.sign with rfl|rfl <;> simp
  refine ⟨D,hd,?_⟩
  filter_upwards [he,hu.filter_mono hU,hv.filter_mono hU,
    hk.abs.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))] with n hn hf ht hm
  intro i hi hx
  rw [residual_factored _ _ _ _ (sample_pos _ _ _ _ _ _ _ _),
    residual_factored _ _ _ _ (sample_pos _ _ _ _ _ _ _ _)]
  exact compare_amplitudes hε (sample_pos _ _ _ _ _ _ _ _) (sample_growth hd hx q t b (S n))
    hn (hf _ hm.le i hi) (ht _ hm.le i hi σ hs hx).1

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
