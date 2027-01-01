/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Segment accuracy for the unprojected physical word
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {x p A B : Operator D} {q n m : ℕ}
variable {E : ℝ → Set D} {s u : ℝ} {g : Flow D}
open UniformSpace (Completion)
variable {U : ℝ → Gate (Completion D)}


/-- Integrating the actual derivative defect over a positive
duration. Only the trial word must keep its states in D. -/
theorem segment_bound (h : Generated A U) (xs : List (Flow D)) (v : D)
    {d C : ℝ} (hd : 0 ≤ d)
    (hb : ∀ t ∈ Icc 0 d, ‖(left xs t - A) (run xs t v)‖ ≤ C) :
    ‖U d (v : Completion D) - (run xs d v : Completion D)‖ ≤ C*d := by
  have hi := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := d) (C := C)
    (fun u _ => (product_variation h xs v u).hasDerivWithinAt) (by
      intro t ht
      rw [LinearIsometryEquiv.norm_map,Completion.norm_coe]
      exact hb t (Ico_subset_Icc_self ht)) d ⟨hd,le_rfl⟩
  rw [neg_zero,run_zero,h.zero,sub_zero,← dist_eq_norm,← (U d).dist_map,← h.add,
    add_neg_cancel,h.zero,dist_comm,dist_eq_norm] at hi
  exact hi

/-- A single recursive segment on the completed space is
the exact extension of the product on D. -/
theorem one_block (gs : List (Flow D)) (k : ℕ) (t : ℝ) (v : D) :
    product (execution gs k 1 t) (v : Completion D) =
      (run (block gs k) t v : Completion D) := by
  rw [execution,product_coe,Nat.cast_one,div_one]
  simp [repeatBlock]

/-- Local physical accuracy of the unprojected word, uniform
in scale and duration at each fixed recursion order. -/
theorem ControlledClass.segment (h : ControlledClass x p q E)
    (hc : Relation x p) (hq : 2 ≤ q)
    (gs : List (Flow D)) (ha : ∀ f ∈ gs, Direction x p q f.gen) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ d : ℝ, Short q s d →
      ∀ v ∈ E s, ∀ U, Generated (gs.map Flow.gen).sum U →
        ‖U d (v : Completion D) - product (execution gs k 1 d) (v : Completion D)‖ ≤
        C*d^(2*(k+1)+1)*s^(2*q+2*(k+1)*(q-2)) := by
  obtain ⟨C,hC,hb⟩ := h.displaced_defect hc hq gs ha k
  refine ⟨C,hC,fun s hs d hd v hv U hu => ?_⟩
  have hs₀ := zero_le_one.trans hs
  rw [one_block]
  have ht (t : ℝ) (ht : t ∈ Icc 0 d) :
      ‖(left (block gs k) t - (gs.map Flow.gen).sum) (DomainFlow.run (block gs k) t v)‖ ≤
      C*d^(2*(k+1))*s^(2*q+2*(k+1)*(q-2)) := by
    refine (hb s hs t (hd.down hs ht) v hv).trans ?_
    have ht₀ := ht.1
    gcongr
    exact ht.2
  exact (segment_bound hu _ v hd.1 ht).trans_eq (by rw [pow_succ]; ring)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
