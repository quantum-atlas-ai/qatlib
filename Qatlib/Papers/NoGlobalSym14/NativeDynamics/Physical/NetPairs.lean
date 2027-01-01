/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.NetLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two ways lines can intersect

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Net

variable {A V : Type} {d : ℕ}

variable (L : Coordinates A V d) [DecidableEq A] [Fintype V]

/-- Lines of different classes meet in one point. -/
theorem transverse {i j : Fin d} (h : i ≠ j) (x y : V) :
    ∑ z, equal L i x z * equal L j y z = 1 := by
  obtain ⟨z,hz⟩ := (L.pair i j h).2 (L.label x i,L.label y j)
  have hi : L.label x i = L.label z i := (congrArg Prod.fst hz).symm
  have hj : L.label y j = L.label z j := (congrArg Prod.snd hz).symm
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · simp [equal,hi,hj]
  intro u _ hu
  by_cases he : L.label x i = L.label u i
  · have hn : L.label y j ≠ L.label u j :=
      fun e => hu ((L.pair i j h).1 (Prod.ext (he.symm.trans hi) (e.symm.trans hj)))
    simp [equal,hn]
  · simp [equal,he]

variable [Fintype A]

/-- Within a single class, two lines coincide or are disjoint. -/
theorem parallel (hd : 2 ≤ d) (i : Fin d) (x y : V) :
    ∑ z, equal L i x z * equal L i y z = Fintype.card A * equal L i x y := by
  by_cases he : L.label x i = L.label y i
  · rw [show equal L i x y = 1 by simp [equal,he],mul_one,← line L hd i x]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : L.label y i = L.label z i <;> simp [equal,he,hz]
  rw [show equal L i x y = 0 by simp [equal,he],mul_zero]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : L.label x i = L.label z i
  · have hn : L.label y i ≠ L.label z i := fun h => he (hz.trans h.symm)
    simp [equal,hn]
  · simp [equal,hz]

/-- A fixed first direction contributes d−1 transverse intersections,
plus its line when the endpoints agree in that coordinate. -/
theorem per_axis (hd : 2 ≤ d) (i : Fin d) (x y : V) :
    ∑ j : Fin d, ∑ z, equal L i x z * equal L j y z =
      Fintype.card A * equal L i x y + (d-1) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),parallel L hd]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => 1)
    (fun j h => transverse L (Ne.symm (Finset.mem_erase.mp h).1) x y)]
  simp

/-- The multiplicity dot product before subtracting the endpoints. -/
theorem raw (hd : 2 ≤ d) (x y : V) :
    ∑ z, count L x z * count L y z =
    Fintype.card A * count L x y + d*(d-1) := by
  simp only [count,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (i : Fin d) : ∑ z, ∑ j : Fin d, equal L i x z * equal L j y z =
      Fintype.card A * equal L i x y + (d-1) :=
    Finset.sum_comm.trans (per_axis L hd i x y)
  simp only [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul]

end Net

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
