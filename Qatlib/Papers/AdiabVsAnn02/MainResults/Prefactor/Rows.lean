/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform reciprocal errors for every row in a fixed interior band
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

/-- Common bound for the diagonal and peak estimates. -/
def rowConstant (q : ℕ) (a b : ℝ) :=
  diagonalConstant q+peakConstant q (margin a b)+2*(width q a b*bound q)

/-- Common bound for both directions of the kinetic coupling. -/
def bondConstant (q : ℕ) (a b c : ℝ) := edgeConstant c+width q a b*2

/-- The finite diagonal excess is uniformly close to the continuum one
at the limiting switch. -/
theorem Frame.row (hw : Wells q t θ φ) (h : Frame q n s t (weight θ) (weight φ) x)
    (hi : i ≤ n) :
    |excess q n i s x-(ActionRate.onsite q t (position n i)-bottom q t)| ≤
      rowConstant q (weight θ) (weight φ)/n := by
  obtain ⟨h₁,h₂⟩ := diagonal h.2.1 h.1 hi
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h.energy hw)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (onsite_change q h.2.2.1
    (Tracking.position_bounds (by have := h.1; omega : 0 < n) hi))
  have hp := div_nonneg (show 0 ≤ diagonalConstant q by unfold diagonalConstant; positivity)
    (Nat.cast_nonneg (α := ℝ) n)
  simp only [abs_le,rowConstant,add_div,mul_div_assoc (2:ℝ)] at h₃ h₄ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hp]

/-- A moving peak is within reciprocal potential height of its limiting value. -/
theorem Frame.at_peak (hw : Wells q t θ φ) (h : Frame q n s t (weight θ) (weight φ) x)
    (hi : Peak n x i) (hu : position n i ∈ band (margin (weight θ) (weight φ))) :
    V q t (position n i)-bottom q t ≤ rowConstant q (weight θ) (weight φ)/n := by
  have hc := (margin_bounds hw).1
  have h₁ := peak_lower h.1 h.2.1 hi hc hu
  have h₂ := (abs_le.mp (potential_change q h.2.2.1
    (Set.Ioo_subset_Icc_self (interior hc hu)))).1
  have h₄ := coherent_bound h.1 ⟨h.2.1.time.1,h.2.1.time.2.le⟩
    h.2.1.ground hw.2.2.2.1.scaled.1
  have h₅ := (abs_le.mp (potential_change q h.2.2.1 hw.2.2.2.1.scaled.1)).2
  have hp := div_nonneg (show 0 ≤ diagonalConstant q by unfold diagonalConstant; positivity)
    (Nat.cast_nonneg (α := ℝ) n)
  simp only [rowConstant,add_div,mul_div_assoc (2:ℝ)]
  unfold level at h₁
  linarith only [h₁,h₂,h₄,h₅,hp,hw.2.2.2.1.scaled.value]

/-- First-order error for the left kinetic coefficient at the reference time. -/
theorem Frame.left (h : Frame q n s t a b x) (hc : 0 < c) (hu : position n i ∈ band c) :
    |prevBond n i s-bond t (position n i)| ≤ bondConstant q a b c/n := by
  rw [bondConstant,add_div]
  exact (abs_sub_le _ _ _).trans
    (add_le_add (prev_error h.1 h.2.1.time hc hu) (bond_change h.2.2.1 hc hu))

/-- First-order error for the right kinetic coefficient at the reference time. -/
theorem Frame.right (h : Frame q n s t a b x) (hc : 0 < c) (hu : position n i ∈ band c) :
    |nextBond n i s-bond t (position n i)| ≤ bondConstant q a b c/n := by
  rw [bondConstant,add_div]
  exact (abs_sub_le _ _ _).trans
    (add_le_add (next_error h.1 h.2.1.time hc hu) (bond_change h.2.2.1 hc hu))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
