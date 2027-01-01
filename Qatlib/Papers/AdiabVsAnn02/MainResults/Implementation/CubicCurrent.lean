/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicLevels
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite Wronskian identity and the sharp bound on the off-diagonal projection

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

/-- Antisymmetric product with the physical edge coefficient in scaled units. -/
def current (n : ℕ) (s : ℝ) (f g : ℕ → ℝ) (i : ℕ) :=
  nextBond n i s*(g i*f (i+1)-f i*g (i+1))

/-- The exact two-level relation at any cut, with no asymptotic assumption. -/
theorem wronskian (hf : State q n s E₀ f) (hg : State q n s E₁ g) (hk : k ≤ n) :
    (E₁-E₀)*overlap k f g = current n s f g k := by
  induction k with
  | zero =>
    have h₁ := hf.row 0 hk
    have h₂ := hg.row 0 hk
    simp only [applyRow,prevBond,ite_true,zero_mul,sub_zero] at h₁ h₂
    rw [overlap,sum_range_one,current]
    linear_combination g 0*h₁ - f 0*h₂
  | succ k ih =>
    have h₁ := hf.row (k+1) hk
    have h₂ := hg.row (k+1) hk
    have hh := ih (by omega)
    simp only [applyRow,prevBond,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at h₁ h₂
    rw [overlap,sum_range_succ,mul_add]
    rw [overlap] at hh
    rw [hh,current,current]
    linear_combination g (k+1)*h₁ - f (k+1)*h₂

/-- Probability of the first k+1 layers. -/
def portion (k : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range (k+1), f i^2

/-- Nonnegative summands make this monotone in the cut. -/
theorem portion_mono (f : ℕ → ℝ) : Monotone (fun k => portion k f) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hij))
    (fun _ _ _ => sq_nonneg _)

/-- Exact polarization on the retained side. -/
theorem polarize (k : ℕ) (f g : ℕ → ℝ) (u : ℝ) :
    portion k (fun i => f i+u*g i) =
      portion k f+u^2*portion k g+2*u*overlap k f g := by
  simp only [portion,overlap,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The off-diagonal entry of an orthogonal projection in two orthogonal
unit directions has absolute value at most one half. -/
theorem overlap_bound (hf : State q n s E₀ f) (hg : State q n s E₁ g)
    (ho : overlap n f g = 0) (hk : k ≤ n) : |overlap k f g| ≤ 1/2 := by
  have hl := portion_mono (fun i => f i+1*g i) hk
  have hr := portion_mono (fun i => f i+(-1)*g i) hk
  have hp (u : ℝ) : 0 ≤ portion k (fun i => f i+u*g i) := sum_nonneg fun _ _ => sq_nonneg _
  have h₁ := hp 1
  have h₂ := hp (-1)
  have hu : portion n f = 1 := hf.unit
  have hv : portion n g = 1 := hg.unit
  simp only [polarize,hu,hv,ho] at h₁ h₂ hl hr
  rw [abs_le]
  constructor <;> linarith only [hl,hr,h₁,h₂]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
