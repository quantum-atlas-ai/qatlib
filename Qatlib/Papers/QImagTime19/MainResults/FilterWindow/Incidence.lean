/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterWord.Localized
public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.CycleLayout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Bounding the number of interacting time labels from the physical incidence
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterWindow

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Away)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op mean overlap)
open Qatlib.Papers.QImagTime19.MainResults.FilterWord (supports updates path keep)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction (Load schedule touches)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry (Diameter)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)

variable {N d m n k r w L v : ℕ} {S T : Finset (Fin N)}
  {p : Fin N ↪ (Fin d → ℤ)} {s : Fin L → Finset (Fin N)}
  {A : Op N} {ψ : State (Bits N)} {τ β : ℝ}

/-- Count time indices, including a possible update's own index,
by summing the actual visit counts over the selected sites. -/
theorem touching (h : Load s v) (S : Finset (Fin N)) (i : Option (Fin L)) :
    (overlap (supports S s) (updates L) i).card ≤ (supports S s i).card * v := by
  let Q := supports S s i
  have hu : overlap (supports S s) (updates L) i ⊆
      (Q.biUnion (touches s)).image some := by
    intro j hj
    obtain ⟨hh,hd⟩ := mem_filter.mp hj
    obtain ⟨j,_,rfl⟩ := mem_image.mp hh
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hd
    exact mem_image.mpr ⟨j,mem_biUnion.mpr
      ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hx'⟩⟩,rfl⟩
  calc
    _ ≤ (Q.biUnion (touches s)).card := (card_le_card hu).trans card_image_le
    _ ≤ ∑ x ∈ Q, (touches s x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ Q, v := sum_le_sum fun x _ => h x
    _ = _ := by simp [Q]

theorem term_degree (h : Load s v) (hk : ∀ i, (s i).card ≤ k)
    (S : Finset (Fin N)) (i : Fin L) :
    (overlap (supports S s) (updates L) (some i)).card ≤ k*v :=
  (touching h S (some i)).trans (Nat.mul_le_mul_right _ (hk i))

theorem root_degree (h : Load s v) (hk : 0 < k) (S : Finset (Fin N)) :
    (overlap (supports S s) (updates L) none).card ≤ k*v*S.card := by
  refine (touching h S none).trans ?_
  rw [supports,mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hk)

theorem physical_time (hn : 0 < n) (ht : 192*k*r*|β| ≤ 1) :
    192*(k*(n*r):ℕ)*|β/n| ≤ 1 := by
  rw [abs_div,Nat.abs_cast]
  push_cast
  have hp : (n:ℝ) ≠ 0 := by positivity
  convert ht using 1
  field_simp

end Qatlib.Papers.QImagTime19.MainResults.FilterWindow
