/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic

@[expose] public section

/-! Actual finite open-cube lattice distance shells. Translation injects each
positive shell into the difference of two finite integer cubes, so boundary
sites only reduce the shell count. Empty coordinate types are included. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace Qatlib.Concepts.FiniteLattice
open scoped Classical BigOperators

abbrev LatticeSite (d L : ℕ) := Fin d → Fin L

def latticeDist {d L : ℕ} (x y : LatticeSite d L) : ℕ :=
  Finset.univ.sup (fun i => Nat.dist (x i).val (y i).val)

def latticeShell {d L : ℕ} (x : LatticeSite d L) (m : ℕ) : Finset (LatticeSite d L) :=
  Finset.univ.filter (fun y => latticeDist x y = m)

/-- A site belongs to the shell exactly when its maximum-coordinate distance equals the radius. -/
theorem mem_latticeShell {d L : ℕ} (x y : LatticeSite d L) (m : ℕ) :
    y ∈ latticeShell x m ↔ latticeDist x y = m := by
  simp only [latticeShell, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The maximum-coordinate lattice distance is symmetric. -/
theorem latticeDist_comm {d L : ℕ} (x y : LatticeSite d L) :
    latticeDist x y = latticeDist y x := by
  simp only [latticeDist, Nat.dist_comm]

/-- Two sites have distance zero exactly when all their coordinates agree. -/
theorem latticeDist_eq_zero_iff {d L : ℕ} (x y : LatticeSite d L) :
    latticeDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    apply Fin.ext
    apply Nat.eq_of_dist_eq_zero
    have hi : Nat.dist (x i).val (y i).val ≤ latticeDist x y :=
      Finset.le_sup (f := fun j : Fin d => Nat.dist (x j).val (y j).val)
        (Finset.mem_univ i)
    omega
  · intro h
    subst y
    apply Nat.eq_zero_of_le_zero
    exact Finset.sup_le (fun i _ => by simp)

/-- The distance between any two sites is bounded by the coordinate side length minus one. -/
theorem latticeDist_le_diameter {d L : ℕ} (x y : LatticeSite d L) :
    latticeDist x y ≤ L-1 := by
  apply Finset.sup_le
  intro i _
  have hx := (x i).isLt
  have hy := (y i).isLt
  unfold Nat.dist
  omega

/-- The shell of radius zero consists only of its center. -/
theorem latticeShell_zero {d L : ℕ} (x : LatticeSite d L) :
    latticeShell x 0 = {x} := by
  ext y
  simp only [mem_latticeShell, latticeDist_eq_zero_iff, Finset.mem_singleton]
  exact eq_comm

private def integerCube (d m : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(m : ℤ)) (m : ℤ))

private theorem integerCube_card (d m : ℕ) :
    (integerCube d m).card = (2*m+1)^d := by
  rw [integerCube, Fintype.card_piFinset_const, Int.card_Icc]
  have hw : ((m : ℤ)+1 - (-(m : ℤ))).toNat = 2*m+1 := by omega
  rw [hw]

private theorem integerCube_mono (d : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    integerCube d m ⊆ integerCube d n := by
  intro z hz
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
  apply Finset.mem_Icc.mpr
  constructor <;> omega

private def latticeDisplacement {d L : ℕ} (x y : LatticeSite d L) : Fin d → ℤ :=
  fun i => ((y i).val : ℤ) - ((x i).val : ℤ)

private theorem latticeDisplacement_injective {d L : ℕ} (x : LatticeSite d L) :
    Function.Injective (latticeDisplacement x) := by
  intro y z h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  try dsimp only [latticeDisplacement] at hi
  omega

private theorem nat_dist_le_iff (a b m : ℕ) :
    Nat.dist a b ≤ m ↔ -(m : ℤ) ≤ (b : ℤ)-a ∧ (b : ℤ)-a ≤ m := by
  unfold Nat.dist
  omega

private theorem displacement_mem_cube_iff {d L : ℕ} (x y : LatticeSite d L) (m : ℕ) :
    latticeDisplacement x y ∈ integerCube d m ↔
      ∀ i, Nat.dist (x i).val (y i).val ≤ m := by
  simp only [integerCube, Fintype.mem_piFinset, Finset.mem_Icc, latticeDisplacement]
  exact forall_congr' (fun i => (nat_dist_le_iff _ _ _).symm)

/-- The actual positive-radius lattice shell has at most the full integer shell size. -/
theorem latticeShell_card_le {d L : ℕ} (x : LatticeSite d L) (m : ℕ) (hm : 0 < m) :
    (latticeShell x m).card ≤ (2*m+1)^d - (2*m-1)^d := by
  have hmap : Set.MapsTo (latticeDisplacement x) (latticeShell x m)
      (integerCube d m \ integerCube d (m-1) : Finset (Fin d → ℤ)) := by
    intro y hy
    have hdist := (mem_latticeShell x y m).mp hy
    apply Finset.mem_sdiff.mpr
    constructor
    · apply (displacement_mem_cube_iff x y m).mpr
      intro i
      have hi : Nat.dist (x i).val (y i).val ≤ latticeDist x y :=
        Finset.le_sup (f := fun j : Fin d => Nat.dist (x j).val (y j).val)
          (Finset.mem_univ i)
      omega
    · intro hinner
      have hall := (displacement_mem_cube_iff x y (m-1)).mp hinner
      have hsup : latticeDist x y ≤ m-1 :=
        Finset.sup_le (fun i _ => hall i)
      omega
  have hw : 2*(m-1)+1 = 2*m-1 := by omega
  calc
    _ ≤ (integerCube d m \ integerCube d (m-1)).card :=
      Finset.card_le_card_of_injOn _ hmap (latticeDisplacement_injective x).injOn
    _ = _ := by
      rw [Finset.card_sdiff_of_subset (integerCube_mono d (Nat.sub_le m 1)),
        integerCube_card, integerCube_card, hw]

#print axioms LatticeSite
#print axioms latticeDist
#print axioms latticeShell
#print axioms mem_latticeShell
#print axioms latticeDist_comm
#print axioms latticeDist_eq_zero_iff
#print axioms latticeDist_le_diameter
#print axioms latticeShell_zero
#print axioms latticeShell_card_le
end Qatlib.Concepts.FiniteLattice
