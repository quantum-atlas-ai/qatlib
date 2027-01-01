/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Allocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuous interpolation between the adjusted and ordinary edge costs
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

/-- Weight one close to the well, decaying linearly to zero in the outer band. -/
def cutoff (p δ u : ℝ) := min 1 (max 0 (2-|u-p|/δ))

/-- Convex combination of the two allocations on an edge. -/
def mix (t a b : ℝ) := t*a+(1-t)*b

/-- The cutoff always lies in the unit interval. -/
theorem cutoff_range (p δ u : ℝ) : cutoff p δ u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

/-- Ordinary edge allocation outside the open outer band. -/
theorem cutoff_off (hδ : 0 < δ) (hu : 2*δ ≤ |u-p|) : cutoff p δ u = 0 := by
  have hh := (le_div_iff₀ hδ).mpr hu
  rw [cutoff,max_eq_left (sub_nonpos.mpr hh),min_eq_right zero_le_one]

/-- Adjusted edge allocation throughout the closed inner band. -/
theorem cutoff_on (hδ : 0 < δ) (hu : |u-p| ≤ δ) : cutoff p δ u = 1 := by
  have hh := (div_le_one hδ).mpr hu
  exact min_eq_left ((show 1 ≤ 2-|u-p|/δ by linarith only [hh]).trans (le_max_right _ _))

/-- Continuity of the switching coefficient at the two seams. -/
theorem cutoff_cont (p δ : ℝ) : Continuous (cutoff p δ) := by
  unfold cutoff
  fun_prop

/-- Each endpoint contribution is nonnegative. -/
theorem mix_nonneg (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mix t a b :=
  add_nonneg (mul_nonneg ht.1 ha) (mul_nonneg (sub_nonneg.mpr ht.2) hb)

/-- Convex combination of two strict upper comparisons. -/
theorem mix_lt (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : a < r) (hb : b < r) : mix t a b < r := by
  rcases ht.1.eq_or_lt with he|he
  · subst t
    simpa [mix] using hb
  unfold mix
  linarith only [mul_lt_mul_of_pos_left ha he,mul_le_mul_of_nonneg_left hb.le (sub_nonneg.mpr ht.2)]

/-- Dominate the two-site off-diagonal contribution using a pair with exact product. -/
theorem allocate {A B H : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (he : A*B = H^2) (x y : ℝ) :
    2*H*x*y ≤ A*x^2+B*y^2 := by
  rcases hA.eq_or_lt with h|h
  · subst A
    rw [zero_mul] at he
    have h₀ := sq_eq_zero_iff.mp he.symm
    rw [h₀]
    simpa using mul_nonneg hB (sq_nonneg y)
  apply le_of_mul_le_mul_left _ h
  linarith only [sq_nonneg (A*x-H*y),congrArg (fun z => z*y^2) he]

/-- The interpolation preserves the quadratic lower bound for every edge. -/
theorem mix_allocate {A B H : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (he : A*B = H^2) (x y : ℝ) :
    2*H*x*y ≤ mix t A H*x^2+mix t B H*y^2 := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left (allocate hA hB he x y) ht.1,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hH) (sq_nonneg (x-y))]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
