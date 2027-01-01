/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicReach
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential margins at the two artificial edges of the comparison waves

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

/-- Cut a wave beyond the common action median. D=0 gives the reference
wave and D>0 provides the one-sided comparison. -/
def capped (q n : ℕ) (t a b σ d κ D : ℝ) (i : ℕ) :=
  if σ*(position n i-d) ≤ 0 then sample q n t a b κ (σ*D*widthAt n) i else 0

/-- Natural magnification for the defect at the cap. -/
def enlarge (n : ℕ) (G₀ : ℝ) := (n:ℝ)^2*exp (n*G₀)

/-- Tolerance for one cap, smaller than the scale of the central amplitudes. -/
def toll (n : ℕ) (G₀ : ℝ) := step n^2*exp (-(n*G₀))

/-- Exact inverse scales. -/
theorem enlarge_toll (hn : 0 < n) (G₀ : ℝ) : enlarge n G₀*toll n G₀ = 1 := by
  rw [enlarge,toll,mul_mul_mul_comm,← mul_pow,size_step hn,← exp_add,add_neg_cancel]
  simp

/-- Nonnegative samples even at a discontinuity of the cutoff. -/
theorem capped_nonneg (q n : ℕ) (t a b σ d κ D : ℝ) (i : ℕ) :
    0 ≤ capped q n t a b σ d κ D i := by
  unfold capped
  split
  · exact (sample_pos _ _ _ _ _ _ _ _).le
  exact le_rfl

/-- At the cap even the enlarged profile tends to zero, so no smoothing of
the cutoff is necessary. -/
theorem Reach.at_cap (h : Reach q t a b σ d G₀) (hl : l ≤ atTop)
    (hk : Tendsto S l (𝓝 κ)) (D : ℝ)
    (hx : Tendsto (fun n => position n (I n)) l (𝓝 d)) :
    Tendsto (fun n => enlarge n G₀*capped q n t a b σ d (S n) D (I n)) l (𝓝 0) := by
  have hp := (h.path_derivative h.cap).continuousAt.tendsto.comp hx
  have he := absorb hl (hp.const_sub G₀) (sub_neg.mpr h.loss) 1 3
  have hg := (h.gain_cont h.cap κ).tendsto.comp (hx.prodMk_nhds hk)
  have hz := ((width_limit.mono_left hl).const_mul (σ*D)).mul (hx.sub_const a)
  have hu := (step_limit.mono_left hl).mul (hg.add hz).rexp
  rw [zero_mul] at hu
  apply squeeze_zero' _ _ hu
  · exact Eventually.of_forall fun n => mul_nonneg
      (by unfold enlarge; positivity) (capped_nonneg _ _ _ _ _ _ _ _ _ _)
  filter_upwards [he,(eventually_ge_atTop 1).filter_mono hl] with n ht hn
  simp only [Function.comp_def,mul_zero,exp_zero,one_mul] at ht
  unfold capped
  split
  · unfold enlarge sample wave
    simp only [Function.comp_def]
    have hh : (n:ℝ)^2*exp (n*(G₀-path q t a b (position n (I n)))) ≤ step n := by
      rw [step,le_div_iff₀ (by positivity),mul_right_comm,← pow_succ]
      exact ht
    apply le_trans _ (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
    rw [mul_assoc ((n:ℝ)^2),← exp_add,mul_assoc ((n:ℝ)^2),← exp_add]
    exact le_of_eq (by congr 2; ring)
  rw [mul_zero]
  exact mul_nonneg (step_pos hn).le (exp_pos _).le

/-- A limit on or past the cap is enough for negligibility. -/
theorem Reach.off_end (h : Reach q t a b σ d G₀) (hl : l ≤ atTop)
    (hk : Tendsto S l (𝓝 κ)) (D : ℝ)
    (hx : Tendsto (fun n => position n (I n)) l (𝓝 x)) (hd : 0 ≤ σ*(x-d)) :
    Tendsto (fun n => enlarge n G₀*capped q n t a b σ d (S n) D (I n)) l (𝓝 0) := by
  rcases hd.eq_or_lt with he|he
  · have hn : σ ≠ 0 := by rcases h.sign with rfl|rfl <;> norm_num
    have : x = d := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hn)
    subst x
    exact h.at_cap hl hk D hx
  apply tendsto_const_nhds.congr'
  filter_upwards [((hx.sub_const d).const_mul σ).eventually (lt_mem_nhds he)] with n hn
  rw [capped,ite_eq_right hn.not_ge,mul_zero]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
