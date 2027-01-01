/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicGaussian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separate trial states give a second-order upper bound at either minimum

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

/-- Squared mass after cutting off to the chosen well. -/
def retained (a r : ℝ) (n : ℕ) (f : ℕ → ℝ) :=
  portion n (fun i => mask a r n i*f i)

/-- One sample already gives a fixed lower bound for the trial norm. -/
theorem Wing.trial_mass (hw : Wing q t a b) (hr : 0 < r) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ κ : ℝ, |κ| ≤ M →
      1/4 ≤ retained a r n (sample q n t a b κ 0) := by
  apply all_limits
  intro U hU
  apply all_choices
  intro S
  apply Ultrafilter.eventually_imp.mpr
  intro hs
  obtain ⟨κ,_,hk⟩ := compact_limit (S := S) (hs.mono fun _ he => abs_le.mp he)
  have hg := hw.gaussian hU hk (tendsto_const_nhds (x := (0:ℝ))) (zoom_center hU hw.start.1)
  simp only [bell,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,neg_zero,exp_zero] at hg
  have hp := interior_right hU hw.start.2 (grid_limit hU hw.start.1.le)
  filter_upwards [hg.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),hp,
    (eventually_ge_atTop 1).filter_mono hU,
    (step_limit.mono_left hU).eventually (gt_mem_nhds hr)] with n he hn hi ht
  have hm : mask a r n (grid a n) = 1 :=
    bump_full hr ((Prefactor.adjacent_error hi hw.start.1.le).1.trans ht.le)
  unfold retained portion
  apply le_trans _ (single_le_sum
    (f := fun i => (mask a r n i*sample q n t a b (S n) 0 i)^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_of_lt hn)))
  rw [hm,one_mul]
  exact (show (1:ℝ)/4 = (1/2)^2 by norm_num).trans_le
    (pow_le_pow_left₀ (by norm_num) he.le 2)

/-- The normalization and the cutoff error convert a pointwise residual
into an upper bound on the actual ground energy at the prescribed time. -/
theorem Wing.trial (hw : Wing q t a b) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ κ : ℝ, |κ| ≤ M →
      ∀ f : ℕ → ℝ, Mode q n (whenAt n t κ) f →
        Prefactor.level q n (whenAt n t κ) f ≤
          bottom q t+step n*orderOne q t a b κ+C*step n^2 := by
  obtain ⟨r,hr⟩ := hw.window
  obtain ⟨B,hb,he⟩ := hw.untilted hr.zone M
  have hc := budget_pos hr.pos
  refine ⟨B+4*budget r,by positivity,?_⟩
  filter_upwards [he,hw.trial_mass hr.pos M,hw.annulus hr M,eventually_ge_atTop 1000000,
    step_limit.eventually (gt_mem_nhds (half_pos hr.pos))] with n h hm hv hn hh
  intro κ hk f hf
  have hc' := profile_cost hn hf.time hr.pos hh.le (hv κ hk)
  have ha := test_upper (χ := mask a r n) (E := bottom q t+step n*orderOne q t a b κ+B*step n^2)
    hf (sample_pos q n t a b κ 0) (fun i _ hi => sub_le_iff_le_add'.mp
      (abs_le.mp (h κ hk i (hr.stencil hh.le hi))).2)
  have hp := hm κ hk
  unfold retained at hp
  have ht := ha.trans hc'
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hp)
  linarith only [ht,mul_le_mul_of_nonneg_left hp
    (mul_nonneg hc.le (sq_nonneg (step n)))]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
