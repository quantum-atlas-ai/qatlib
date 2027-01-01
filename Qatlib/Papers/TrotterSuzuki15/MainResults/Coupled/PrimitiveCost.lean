/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Sectors
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The collective position shear uses only the original summands
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}


variable {S : Set (Operator D)} {Y : Operator D}

/-- Each diagonal family contributes at most M elementary shears. -/
theorem diagonal_cost (h : Available S) (hmem : ∀ i, square (x i) ∈ S)
    (hc : ∀ i j, ad (x i) (x j) = 0) :
    Builds S M (diagonalPart x) := by
  have ha (i j) : ad (square (x i)) (square (x j)) = 0 :=
    fixed_square (square_zero (hc i j))
  have hsum := builds_sum Finset.univ (fun i => square (x i))
    (fun i _ => h.unit (hmem i)) (fun i _ j _ => ha i j)
  simpa only [diagonalPart,Finset.card_univ,Fintype.card_fin,mul_one] using hsum

/-- The position part uses one permitted shear per mode. -/
theorem Canonical.positions (c : Canonical x p) (h : Available (primitive x p)) :
    Builds (primitive x p) M (diagonalPart x) :=
  diagonal_cost h (fun i => Or.inl ⟨i,rfl⟩) c.xx

/-- The kinetic part uses one permitted shear per mode. -/
theorem Canonical.momenta (c : Canonical x p) (h : Available (primitive x p)) :
    Builds (primitive x p) M (diagonalPart p) :=
  diagonal_cost h (fun i => Or.inr (Or.inl ⟨i,rfl⟩)) c.pp

/-- Each off-diagonal component has unit charge. The diagonal
slots are zero and incur no actual operations. -/
theorem pair_cost (h : Available (primitive x p)) (i j : Fin M) :
    Builds (primitive x p) 1 (Complex.I • pairTerm x i j) := by
  by_cases he : i = j
  · rw [pairTerm,ite_eq_left he,smul_zero]
    exact zero_cost _ _
  rw [pairTerm,ite_eq_right he]
  exact h.unit (Or.inr (Or.inr ⟨i,j,he,rfl⟩))

/-- A generator commuting with the individual coordinates
commutes with every cross component. -/
theorem fixed_pair (hy : ∀ i, ad Y (x i) = 0) (i j : Fin M) :
    ad Y (Complex.I • pairTerm x i j) = 0 := by
  rw [right_scalar,pairTerm]
  split
  · rw [map_zero,smul_zero]
  rw [derivation,hy,hy,zero_mul,mul_zero,zero_add,smul_zero]

/-- Different position interactions commute in all patterns of
shared mode indices. -/
theorem Canonical.pairs (c : Canonical x p) (i j k l : Fin M) :
    ad (Complex.I • pairTerm x i j) (Complex.I • pairTerm x k l) = 0 :=
  fixed_pair (fun n => reversed_zero (fixed_pair (c.xx n) i j)) k l

/-- The full off-diagonal sum has a list of at most M² elementary
position couplings, with either sign of evolution time. -/
theorem Canonical.interactions (c : Canonical x p) (h : Available (primitive x p)) :
    Builds (primitive x p) (M^2) (Complex.I • interaction x) := by
  let F := fun i j => Complex.I • pairTerm x i j
  have hr (i) : Builds (primitive x p) M (∑ j, F i j) := by
    have hh := builds_sum Finset.univ (F i) (fun j _ => pair_cost h i j)
      (fun j _ k _ => c.pairs i j i k)
    simpa only [Finset.card_univ,Fintype.card_fin,mul_one] using hh
  have hc (i j) : ad (∑ k, F i k) (∑ l, F j l) = 0 := by
    rw [left_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [map_sum]
    exact Finset.sum_eq_zero (fun l _ => c.pairs i k j l)
  have he := builds_sum Finset.univ (fun i => ∑ k, F i k) (fun i _ => hr i)
    (fun i _ j _ => hc i j)
  simpa only [interaction,Finset.smul_sum,sq,Finset.card_univ,Fintype.card_fin] using he

/-- A collective position shear is obtained by combining the
diagonal family and all cross terms. -/
theorem Canonical.center_positions (c : Canonical x p) (h : Available (primitive x p)) :
    Builds (primitive x p) (M+M^2) (collective x) := by
  rw [collective_formula]
  apply Builds.smul
  apply (c.positions h).add ((c.interactions h).smul _)
  have he : ad (diagonalPart x) (Complex.I • interaction x) = 0 := by
    rw [interaction,Finset.smul_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.smul_sum,map_sum]
    exact Finset.sum_eq_zero fun j _ => fixed_pair (diagonal_fixed c.xx) i j
  rw [map_smul,he,smul_zero]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
