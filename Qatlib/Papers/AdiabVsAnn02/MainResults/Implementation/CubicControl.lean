/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted variation and the energy mismatch paid by each occupied well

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

/-- A finite state at most one squared mesh above the true ground energy. -/
structure LowState (q n : ℕ) (s E : ℝ) (f : ℕ → ℝ) : Prop extends State q n s E f where
  near : ∃ g, Mode q n s g ∧ E ≤ Prefactor.level q n s g+step n^2

/-- The path parameter is physical. -/
theorem LowState.time (hf : LowState q n s E f) : s ∈ Set.Ico (0:ℝ) 1 := by
  obtain ⟨_,h,_⟩ := hf.near
  exact h.time

/-- The retained mass is between zero and one. -/
theorem State.retained_bounds (hf : State q n s E f) (a r : ℝ) :
    retained a r n f ∈ Set.Icc (0:ℝ) 1 := by
  unfold retained portion
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),le_trans ?_ hf.unit.le⟩
  apply sum_le_sum
  intro i _
  have h : mask a r n i ∈ Set.Icc (0:ℝ) 1 := bump_bounds _ _ _
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h.1 h.2)

/-- Sample the first-order approximation to the energy. -/
def guess (q n : ℕ) (t a b κ : ℝ) := bottom q t+step n*orderOne q t a b κ

/-- Variation of the ratio in the local transform. -/
def variation (n : ℕ) (s : ℝ) (w χ f : ℕ → ℝ) :=
  ∑ i ∈ range n, jump n s w (fun j => χ j*f j/w j) i

/-- The bound is nonnegative even if the eigenfunction changes sign. -/
theorem variation_nonneg (n : ℕ) (hs : s ≤ 1) (hw : ∀ i, 0 < w i) (χ f : ℕ → ℝ) :
    0 ≤ variation n s w χ f := sum_nonneg fun _ _ => jump_nonneg hs hw _ _

private theorem combine_control {F A B G P : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hP : P ∈ Set.Icc (0:ℝ) 1)
    (hu : E ≤ F+B*h^2+h^2)
    (hl : (F-A*h^2-E)*P+G ≤ C*h^2) :
    |E-F| *P+G ≤ (A+2*(B+1)+C)*h^2 := by
  have ha := mul_le_mul_of_nonneg_left hP.2 (mul_nonneg hA.le (sq_nonneg h))
  have hb := mul_le_mul_of_nonneg_left hP.2
    (mul_nonneg (show 0 ≤ B+1 by positivity) (sq_nonneg h))
  have hu' := mul_le_mul_of_nonneg_right hu hP.1
  rcases le_total F E with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    linarith only [ha,hb,hl,hu']
  rw [abs_of_nonpos (sub_nonpos.mpr he)]
  linarith only [ha,hl,mul_nonneg hB.le (sq_nonneg h),sq_nonneg h]

/-- Uniform energy mismatch times mass, plus the entire ratio variation.
This estimate holds at each well separately without a prior hypothesis
about the distribution of mass between wells. -/
theorem Wing.control (hw : Wing q t a b) (hr : Window a b r) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ κ : ℝ, |κ| ≤ M →
      ∀ E : ℝ, ∀ f : ℕ → ℝ, LowState q n (whenAt n t κ) E f →
        |E-guess q n t a b κ| *retained a r n f+
          variation n (whenAt n t κ) (sample q n t a b κ 0) (mask a r n) f ≤ C*step n^2 := by
  obtain ⟨A,ha,he⟩ := hw.untilted hr.zone M
  obtain ⟨B,hb,ht⟩ := hw.trial M
  have hc := budget_pos hr.pos
  refine ⟨A+2*(B+1)+budget r,by positivity,?_⟩
  filter_upwards [he,ht,eventually_ge_atTop 1000000,
    step_limit.eventually (gt_mem_nhds (half_pos hr.pos))] with n h hu hn hh
  intro κ hk E f hf
  obtain ⟨g,hg,he⟩ := hf.near
  have hp := sample_pos q n t a b κ 0
  have hl := hf.toState.test_lower (χ := mask a r n) (L := guess q n t a b κ-A*step n^2)
    hp (by
      intro i _ hi
      have h₁ := (abs_le.mp (h κ hk i (hr.stencil hh.le hi))).1
      unfold guess
      linarith only [h₁])
  exact combine_control ha hb (hf.toState.retained_bounds a r)
    (he.trans (add_le_add_left (hu κ hk g hg) _))
    (hl.trans (hf.toState.mask_cost hn hf.time a hr.pos))

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
