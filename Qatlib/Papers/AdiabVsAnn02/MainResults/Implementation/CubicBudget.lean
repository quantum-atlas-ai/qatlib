/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicAnnulus
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicQuadratic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform cutoff costs for normalized states and localized trials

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

/-- Cost constant for localization to a radius r. -/
def budget (r : ℝ) := 8/r^2

/-- Radius positivity suffices for this constant. -/
theorem budget_pos (hr : 0 < r) : 0 < budget r := by unfold budget; positivity

private theorem local_cost (hn : 1000000 ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1) (hi : i < n)
    (hr : 0 < r) (hu : 0 ≤ u) (hm : mask a r n (i+1) ≠ mask a r n i → f i*f (i+1) ≤ u) :
    jump n s f (mask a r n) i ≤ 4*u*(step n/r)^2 := by
  by_cases he : mask a r n (i+1) = mask a r n i
  · rw [jump,he,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  have he' := mul_le_mul_of_nonneg_left (hm he) (next_nonneg n i hs.2.le)
  have hb := he'.trans (mul_le_mul_of_nonneg_right (bond_cap hn hs hi.le) hu)
  have hz := pow_le_pow_left₀ (abs_nonneg _) (mask_step hr a n i) 2
  rw [sq_abs] at hz
  rw [jump,mul_assoc (nextBond n i s)]
  exact mul_le_mul hb hz (sq_nonneg _) (by positivity)

/-- The cutoff of any normalized state costs at most a constant times h². -/
theorem State.mask_cost (hf : State q n s E f) (hn : 1000000 ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (a : ℝ) (hr : 0 < r) :
    ∑ i ∈ range n, jump n s f (mask a r n) i ≤ budget r*step n^2 := by
  have ht := sum_le_sum (s := range n) (fun i hi =>
    local_cost (a := a) (f := f) hn hs (mem_range.mp hi) hr
      (show 0 ≤ f i^2+f (i+1)^2 by positivity)
      (fun _ => by nlinarith only [sq_nonneg (f i-f (i+1)),sq_nonneg (f i+f (i+1))]))
  rw [← sum_mul,← mul_sum,sum_add_distrib] at ht
  have h₁ := hf.unit
  have h₂ := hf.unit
  rw [sum_range_succ] at h₁
  rw [sum_range_succ'] at h₂
  have hu : (∑ i ∈ range n, f i^2)+(∑ i ∈ range n, f (i+1)^2) ≤ 2 := by
    linarith only [h₁,h₂,sq_nonneg (f n),sq_nonneg (f 0)]
  refine ht.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg _)).trans_eq ?_)
  unfold budget
  ring

/-- For a decaying comparison profile it suffices to be smaller than
the mesh size in the annulus. No global norm estimate is needed. -/
theorem profile_cost (hn : 1000000 ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hr : 0 < r) (hh : step n ≤ r/2)
    (hw : ∀ i, |position n i-a| ∈ Set.Icc (r/2) (3*r) → |w i| ≤ step n) :
    ∑ i ∈ range n, jump n s w (mask a r n) i ≤ budget r*step n^2 := by
  have h₀ : 0 < n := by omega
  have ht : (∑ i ∈ range n, jump n s w (mask a r n) i) ≤
      ∑ _i ∈ range n, 4*(step n)^2*(step n/r)^2 := by
    apply sum_le_sum
    intro i hi
    apply local_cost hn hs (mem_range.mp hi) hr (sq_nonneg _)
    intro he
    obtain ⟨h₁,h₂⟩ := varying_edge hr hh he
    apply (le_abs_self _).trans
    rw [abs_mul,sq]
    exact mul_le_mul (hw _ h₁) (hw _ h₂) (abs_nonneg _) (step_pos h₀).le
  rw [sum_const,card_range,nsmul_eq_mul] at ht
  refine ht.trans ?_
  rw [show (n:ℝ)*(4*step n^2*(step n/r)^2) =
    4*((n:ℝ)*step n)*step n*(step n/r)^2 by ring,size_step h₀]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 4*1*step n ≤ 8 by linarith only [step_le_one h₀]) (sq_nonneg _))
  exact le_of_eq (by unfold budget; ring)

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
