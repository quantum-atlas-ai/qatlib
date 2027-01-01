/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Tensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Single-coordinate actions on the product transform
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Annealing WeightSector Finset Matrix Real

variable {n : ℕ} {d s : ℝ}

variable {p r : ℝ}

private def others (p : ℝ) (z y : Bits n) (i : Fin n) :=
  ∏ j ∈ univ.erase i, localU p (z j) (y j)

private theorem split_site (p : ℝ) (z y : Bits n) (i : Fin n) :
    cube p n z y = localU p (z i) (y i)*others p z y i :=
  (mul_prod_erase _ (fun j => localU p (z j) (y j)) (mem_univ i)).symm

private theorem flip_first (p : ℝ) (z y : Bits n) (i : Fin n) :
    others p (Annealing.flip i z) y i = others p z y i := by
  unfold others
  exact prod_congr rfl fun _ hj => by rw [flip_else (mem_erase.mp hj).1]

private theorem flip_second (p : ℝ) (z y : Bits n) (i : Fin n) :
    others p z (Annealing.flip i y) i = others p z y i := by
  unfold others
  exact prod_congr rfl fun _ hj => by rw [flip_else (mem_erase.mp hj).1]

/-- Longitudinal observable on a single site of the product matrix. -/
theorem coordinate_Z (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hc : p^2+r^2 = 1)
    (z y : Bits n) (i : Fin n) :
    pole (z i)*cube p n z y =
      -p*cube p n z y*pole (y i)+r*cube p n z (Annealing.flip i y) := by
  rw [split_site p z y i,split_site p z (Annealing.flip i y) i,flip_here,flip_second]
  linarith only [congrArg (· * others p z y i) (local_pole hp hr hc (z i) (y i))]

/-- Transverse flip on a single site of the product matrix. -/
theorem coordinate_X (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hc : p^2+r^2 = 1)
    (z y : Bits n) (i : Fin n) :
    cube p n (Annealing.flip i z) y =
      r*cube p n z y*pole (y i)+p*cube p n z (Annealing.flip i y) := by
  rw [split_site p z y i,split_site p z (Annealing.flip i y) i,
    split_site p (Annealing.flip i z) y i,flip_here,flip_here,flip_second,flip_first]
  linarith only [congrArg (· * others p z y i) (local_flip hp hr hc (z i) (y i))]

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
