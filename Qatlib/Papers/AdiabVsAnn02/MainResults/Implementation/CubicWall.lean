/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicLock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict comparison for both signs of a finite low mode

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

/-- Defect in the eigenvalue equation, usable for both levels. -/
def residual (q n : ℕ) (s E : ℝ) (f : ℕ → ℝ) (i : ℕ) := applyRow q n s f i-E*f i

/-- A mode annihilates its own residual. -/
theorem State.exact (hf : State q n s E f) (hi : i ≤ n) : residual q n s E f i = 0 :=
  sub_eq_zero.mpr (hf.row _ hi)

/-- At a positive interior maximum a diagonally dominant row is nonnegative. -/
theorem maximum_row (hs : s ≤ 1) (hf : E ≤ floorAt q n s i)
    (hp : 0 < f i) (hl : f (i-1) ≤ f i) (hr : f (i+1) ≤ f i) :
    0 ≤ residual q n s E f i := by
  unfold floorAt at hf
  unfold residual applyRow
  linarith only [mul_le_mul_of_nonneg_right hf hp.le,
    mul_le_mul_of_nonneg_left hl (prev_nonneg n i hs),
    mul_le_mul_of_nonneg_left hr (next_nonneg n i hs)]

/-- Maximum principle with strict row inequalities and weak endpoint inequalities. -/
theorem maximum (hs : s ≤ 1) (hl : f i ≤ 0) (hr : f j ≤ 0)
    (he : ∀ m, i < m → m < j → E ≤ floorAt q n s m ∧ residual q n s E f m < 0)
    (hi : i ≤ k) (hj : k ≤ j) : f k ≤ 0 := by
  obtain ⟨m,hm,h⟩ := exists_max_image (Icc i j) f ⟨k,mem_Icc.mpr ⟨hi,hj⟩⟩
  have hk := h k (mem_Icc.mpr ⟨hi,hj⟩)
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
  by_contra! hp
  have hp' := hp.trans_le hk
  have h₃ : i < m := h₁.lt_of_ne (by rintro rfl; exact hl.not_gt hp')
  have h₄ : m < j := h₂.lt_of_ne (by rintro rfl; exact hr.not_gt hp')
  obtain ⟨hf,hg⟩ := he m h₃ h₄
  exact hg.not_ge (maximum_row hs hf hp' (h (m-1) (mem_Icc.mpr ⟨by omega,by omega⟩))
    (h (m+1) (mem_Icc.mpr ⟨by omega,by omega⟩)))

/-- The same positive function controls both signs of an approximation error. -/
theorem absolute_barrier (hs : s ≤ 1) (hl : |f i| ≤ g i) (hr : |f j| ≤ g j)
    (he : ∀ m, i < m → m < j → E ≤ floorAt q n s m ∧
      |residual q n s E f m| < residual q n s E g m) (hi : i ≤ k) (hj : k ≤ j) :
    |f k| ≤ g k := by
  rw [abs_le]
  constructor
  · suffices -f k-g k ≤ 0 by linarith only [this]
    apply maximum (n := n) (q := q) (E := E) (f := fun m => -f m-g m) hs
      (by linarith only [(abs_le.mp hl).1]) (by linarith only [(abs_le.mp hr).1]) _ hi hj
    intro m h₁ h₂
    obtain ⟨ha,hb⟩ := he m h₁ h₂
    refine ⟨ha,?_⟩
    have ht := (abs_lt.mp hb).1
    unfold residual applyRow at ht ⊢
    linarith only [ht]
  apply sub_nonpos.mp
  apply maximum (n := n) (q := q) (E := E) (f := fun m => f m-g m) hs
    (sub_nonpos.mpr (abs_le.mp hl).2) (sub_nonpos.mpr (abs_le.mp hr).2) _ hi hj
  intro m h₁ h₂
  obtain ⟨ha,hb⟩ := he m h₁ h₂
  refine ⟨ha,?_⟩
  have ht := (abs_lt.mp hb).2
  unfold residual applyRow at ht ⊢
  linarith only [ht]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
