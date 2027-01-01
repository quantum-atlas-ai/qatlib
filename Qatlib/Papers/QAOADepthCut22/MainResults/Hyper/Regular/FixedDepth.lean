/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Path
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the classical constraints to the fixed-degree coefficient

First choose a finite edit mesh for the given arity, degree and
depth. Keep it fixed while increasing the number of clauses and
shrinking the proportion of non-tree centers. The hypotheses below
refer to graphs and classical solution sets only.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

open Sampling

/-- Arbitrarily large finite grids, with few exceptional centers
at every point of the same grid. The size threshold N and the
error allowance ε can be imposed simultaneously. -/
def grids (k D p L : ℕ) (ρ a b c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℝ, ∃ n m : ℕ, N < (↑(m+1:ℕ) : ℝ) ∧
    ∃ (H : ℕ → Fin (m+1) → Finset (Fin (n+1))) (J : ℕ → Fin (m+1) → Bool),
      Barrier H J k D L ρ a b c ∧
      ∀ i ≤ L, (↑(faults (H i) p).card : ℝ) / (m+1:ℕ) < ε

variable {k D p L : ℕ} [NeZero k] {ρ a b c B : ℝ} (β γ : Fin p → ℝ)

/-- The mean predicted by the depth-p tree recurrence cannot
exceed the threshold for the classical overlap gap. -/
theorem tree_bound (hD : 0 < D) (hab : a < b) (hb : b < 1)
    (hstep : 4 * ρ * (↑(((k+1)*(D+1))^p * (k+1)) : ℝ) ≤ b - a)
    (hg : grids k D p L ρ a b c) :
    target k D (finiteValue k β γ D).re ≤ c := by
  by_contra! h
  let y := target k D (finiteValue k β γ D).re
  let δ := (y-c)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr h)
  let K := ((k+1)*(D+1))^(p+p+1)
  let u : ℝ := (1 / (L+1:ℕ)) * δ^2
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨n,m,hm,H,J,hB,hf⟩ :=
    hg (min 1 δ) (lt_min zero_lt_one hδ) ((K:ℝ)/u)
  have hsize : (K:ℝ) < u * Fintype.card (Fin (m+1)) := by
    rw [Fintype.card_fin]
    exact (div_lt_iff₀' hu).mp hm
  obtain ⟨i,hi,hmean⟩ := some_small_mean β γ hB hab hb hstep hδ hsize
  have he := hf i hi
  have hf' : (faults (H i) p).card < Fintype.card (Fin (m+1)) := by
    rw [Fintype.card_fin]
    exact Nat.cast_lt (α := ℝ) |>.mp ((div_lt_one (by positivity)).mp
      (he.trans_le (min_le_left _ _)))
  have herr := fraction_error (J i) β γ (hB.arity i hi) (hB.degree i hi) hD hf'
  rw [Fintype.card_fin] at herr
  have he' : |fraction (H i) (J i) D β γ - y| < δ :=
    herr.trans_lt (he.trans_le (min_le_right _ _))
  have hlow := (abs_lt.mp he').1
  unfold δ at hlow hmean
  linarith

/-- If the edit mesh can be chosen arbitrarily fine, choose one
using the deterministic light-cone bound. Its length may depend
on p and D. It is fixed before the size limit. -/
theorem coefficient_le (hD : 0 < D) (hab : a < b) (hb : b < 1)
    (hg : ∀ ρ : ℝ, 0 < ρ → ∃ L, grids k D p L ρ a b (target k D B)) :
    (finiteValue k β γ D).re ≤ B := by
  let M : ℝ := ↑(((k+1)*(D+1))^p * (k+1))
  have hm : 0 < M := by unfold M; positivity
  let ρ := (b-a)/(4*M)
  have hρ : 0 < ρ := div_pos (sub_pos.mpr hab) (by positivity)
  obtain ⟨L,hL⟩ := hg ρ hρ
  have hstep : 4 * ρ * M ≤ b - a := by
    rw [show 4 * ρ * M = ρ * (4*M) by ring]
    exact (div_mul_cancel₀ _ (by positivity : 4*M ≠ 0)).le
  have h := tree_bound β γ hD hab hb hstep hL
  have hs : 0 < scale k D := by unfold scale; positivity
  exact le_of_not_gt fun h' =>
    h.not_gt (add_lt_add_right (mul_lt_mul_of_pos_right h' hs) _)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
