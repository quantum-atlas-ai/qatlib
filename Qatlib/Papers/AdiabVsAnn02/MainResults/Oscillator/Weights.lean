/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Confinement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact scalar weights of the two-component physical form
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix

/-- The local ground direction is proportional to this root ratio paired with one. -/
def axisRatio (n : ℕ) (s : ℝ) (i : ℕ) := ratio s (argument n i)

/-- The root penalty multiplying the square of the deviation from the ground direction. -/
def penalty (n : ℕ) (s : ℝ) (i : ℕ) := rootHop n s/axisRatio n s i/core n

/-- Coefficient multiplying the squared scaled forward difference. -/
def tension (n : ℕ) (s : ℝ) (i : ℕ) := drive s*(edge n i/N n)

/-- Scaled diagonal weight after subtracting the two scalar links. -/
def weight (n : ℕ) (s β : ℝ) (i : ℕ) :=
  (block n i s-drive s*(prevEdge n i+edge n i)-baseline n s)/core n+β

/-- Normalization of the scaled differences. -/
theorem tension_eq (n i : ℕ) (s : ℝ) :
    tension n s i/mesh n^2 = drive s*edge n i/core n := by
  have he : N n*mesh n^2 = core n := by
    unfold mesh
    linarith only [congrArg (· * core n) (core_cube n)]
  rw [tension,← mul_div_assoc,div_div,he]

/-- The kinetic coefficient is nonnegative at every site. -/
theorem tension_nonneg (hs : s ≤ 1) (n i : ℕ) : 0 ≤ tension n s i :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hs) zero_le_two) (div_nonneg (sqrt_nonneg _) (size_pos _).le)

/-- The local transverse root coupling produces a positive penalty. -/
theorem penalty_pos (hs : s < 1) (n i : ℕ) : 0 < penalty n s i :=
  div_pos (div_pos (mul_pos (half_pos (sub_pos.mpr hs)) (size_pos _)) (ratio_pos hs _))
    (core_pos _)

/-- Convert inverse-size errors in the diagonal to the scaled kinetic mesh. -/
theorem scaled_error (n : ℕ) (x : ℝ) : 1/(N n*x)/core n = mesh n/x := by
  rw [mesh,div_div]
  have hh : N n*x*core n = (N n*core n)*x := by ring
  rw [hh,← div_div]
  congr 1
  apply (div_eq_iff (mul_pos (size_pos _) (core_pos _)).ne').mpr
  linarith only [core_cube n]

/-- Exact finite remainder of the quartic in the physical matrix. -/
theorem weight_eq (hs : s ∈ Set.Ioo (0:ℝ) 1) (hi : i ≤ n) (β : ℝ) :
    weight n s β i =
      localModel s (pos n i) (offset n s) (point n i)+β+
        ((1-s)*deficit n i-correction n i s)/core n := by
  rw [← expansion hs hi,weight,Critical.deficit,Critical.middle,Critical.expanded,valley,drive,Critical.correction]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
