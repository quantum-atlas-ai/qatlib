/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicCurrent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact localization identity for the scaled weight chain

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

/-- Quadratic form in scaled units. -/
def form (q n : ℕ) (s : ℝ) (f : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), f i*applyRow q n s f i

/-- Weighted cost of one increment in a test function. -/
def jump (n : ℕ) (s : ℝ) (w χ : ℕ → ℝ) (i : ℕ) :=
  nextBond n i s*w i*w (i+1)*(χ (i+1)-χ i)^2

/-- The contribution of the left edge is precisely a shifted right-edge sum. -/
theorem sum_left (n : ℕ) (s : ℝ) (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (n+1), prevBond n i s*F i (i-1)) =
      ∑ i ∈ range n, nextBond n i s*F (i+1) i := by
  rw [sum_range_succ']
  simp only [prevBond,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true,zero_mul,add_zero]

/-- Removal of the external bond does not change the sum. -/
theorem sum_right (n : ℕ) (s : ℝ) (F : ℕ → ℝ) :
    (∑ i ∈ range (n+1), nextBond n i s*F i) = ∑ i ∈ range n, nextBond n i s*F i := by
  rw [sum_range_succ,next_last,zero_mul,add_zero]

/-- Discrete localization or ground-state transform, valid for an arbitrary
real reference vector, including one that changes sign or has zeros. -/
theorem localize (q n : ℕ) (s : ℝ) (w χ : ℕ → ℝ) :
    form q n s (fun i => χ i*w i) =
      (∑ i ∈ range (n+1), χ i^2*w i*applyRow q n s w i)+∑ i ∈ range n, jump n s w χ i := by
  let F := fun i j => w i*w j*χ i*(χ i-χ j)
  rw [← sub_eq_iff_eq_add',form,← sum_sub_distrib]
  have he : ∀ i, χ i*w i*applyRow q n s (fun k => χ k*w k) i-χ i^2*w i*applyRow q n s w i =
      nextBond n i s*F i (i+1)+prevBond n i s*F i (i-1) := by
    intro i
    unfold applyRow F
    ring
  simp only [he,sum_add_distrib]
  rw [sum_left n s F,sum_right n s (fun i => F i (i+1)),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold F jump
  ring

/-- Exact formula after cutting off an eigenvector. -/
theorem State.localize (hf : State q n s E f) (χ : ℕ → ℝ) :
    form q n s (fun i => χ i*f i) =
      E*portion n (fun i => χ i*f i)+∑ i ∈ range n, jump n s f χ i := by
  rw [TunnelingRate.localize,portion,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [hf.row _ (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

/-- Apply the same identity in the other direction for a positive, possibly
approximate eigenvector. -/
theorem represent (q : ℕ) (s : ℝ) (f : ℕ → ℝ) (hw : ∀ i, 0 < w i) :
    form q n s f = (∑ i ∈ range (n+1), localValue q n s w i*f i^2)+
      ∑ i ∈ range n, jump n s w (fun i => f i/w i) i := by
  have he := localize q n s w (fun i => f i/w i)
  simp only [div_mul_cancel₀ _ (hw _).ne'] at he
  rw [he]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold localValue
  have hp := (hw i).ne'
  field_simp

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
