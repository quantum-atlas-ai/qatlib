/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Tent
public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Round a bounded real coefficient to a finite signed grid

The expected rounded coefficient is exact, its second moment
cannot decrease and every possible outcome differs from the true
coefficient by at most the grid spacing.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Greedy

/-- A weight in the allowed interval. No restriction to a discrete law. -/
abbrev Input (B : ℝ) := Set.Icc (-B) B

variable {B : ℝ} {N : ℕ}

/-- Fractional index of the true signed weight. -/
def index (N : ℕ) (w : Input B) := (N:ℝ) * ((w:ℝ) + B) / (2*B)

/-- The real coefficient assigned to a grid point. -/
def weight (B : ℝ) (j : Fin (N+1)) := 2*B*(j.val:ℝ)/N - B

/-- Continuous positions stay inside the grid. -/
theorem index_mem (hB : 0 < B) (N : ℕ) (w : Input B) :
    index N w ∈ Set.Icc (0:ℝ) N := by
  have ha : 0 ≤ (w:ℝ)+B := by linarith [w.property.1]
  have hb : (w:ℝ)+B ≤ 2*B := by linarith [w.property.2]
  rw [index]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))⟩

/-- The image grid has the original amplitude bound. -/
theorem weight_bound (hB : 0 < B) (hN : 0 < N) (j : Fin (N+1)) : |weight B j| ≤ B := by
  have hj : (j.val:ℝ) ≤ N := by exact_mod_cast (show j.val ≤ N by omega)
  have he : 2*B*(j.val:ℝ)/N ≤ 2*B :=
    (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hj (by positivity))
  rw [weight,abs_le]
  constructor
  · linarith [show 0 ≤ 2*B*(j.val:ℝ)/N by positivity]
  · linarith

variable (hB : 0 < B) (hN : 0 < N)

/-- Independent random rounding law at a known coefficient. -/
def law (w : Input B) := kernel hN (index N w) (index_mem hB N w)

/-- Exact unbiasedness at every input. -/
theorem unbiased (w : Input B) : (law hB hN w).expect (weight B) = w.val := by
  obtain ⟨i,hl,hu⟩ := cell hN (index_mem hB N w)
  change (∑ j, tent (index N w) j * weight B (N := N) j) = _
  rw [interpolate i hl hu,weight,weight,Fin.val_succ,Fin.val_castSucc,index]
  push_cast
  field_simp
  ring

include hB hN in
/-- Multiplying the spacing by the fractional position error
gives the signed coefficient error. -/
theorem error_eq (w : Input B) (j : Fin (N+1)) :
    |weight B j - w.val| = (2*B/N)*|index N w - j.val| := by
  have he : weight B j - w.val = -(2*B/N * (index N w - j.val)) := by
    unfold weight index
    field_simp
    ring
  rw [he,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*B/N)]

/-- Uniform deterministic bound whenever the chosen point is possible. -/
theorem error (w : Input B) {j : Fin (N+1)} (hj : 0 < (law hB hN w).prob j) :
    |weight B j - w.val| ≤ 2*B/N := by
  rw [error_eq hB hN]
  exact mul_le_of_le_one_right (by positivity) (near hj).le

/-- Random rounding does not reduce the second moment. -/
theorem square (w : Input B) :
    w.val^2 ≤ (law hB hN w).expect fun j => weight B j ^ 2 := by
  let L := law hB hN w
  have he (j : Fin (N+1)) :
      2*w.val * weight B j - w.val^2 ≤ weight B j ^ 2 := by
    nlinarith only [sq_nonneg (weight B j - w.val)]
  have h := Avg.mono L he
  rw [Avg.sub,Avg.mul,Avg.constant,unbiased hB hN] at h
  linarith

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Grid
