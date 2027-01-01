/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Commutators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A weight bound for every coefficient of the adjoint word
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


/-- Each commutator with one of the two pulse directions
adds at most q−2 to the weight, independently of the word. -/
theorem Direction.bracket (h : Direction x p q A) (hc : Relation x p)
    (hq : 2 ≤ q) (hb : Weighted x p q n B) :
    Weighted x p q (n+(q-2)) (ad A B) := by
  induction hb with
  | zero => rw [map_zero]; exact .zero _
  | one =>
    have he : ad A 1 = 0 := by
      change A*1 - 1*A = 0
      rw [mul_one,one_mul,sub_self]
    rw [he]
    exact .zero _
  | pos => exact (h.position hc hq).1
  | mom => exact (h.momentum hc hq).1
  | add _ _ ih jh => rw [map_add]; exact .add ih jh
  | scale c _ ih => rw [right_scalar]; exact ih.scale c
  | @mul n m Y Z hy hz ih jh =>
    rw [derivation]
    refine .add ?_ ?_
    · exact .relax (by omega) (ih.mul hz)
    exact .relax (by omega) (hy.mul jh)
  | relax he _ ih => exact .relax (Nat.add_le_add_right he _) ih

/-- Weight of a repeated bracket with a single generator. -/
theorem Direction.iterated (h : Direction x p q A) (hc : Relation x p)
    (hq : 2 ≤ q) (hb : Weighted x p q n B) (j : ℕ) :
    Weighted x p q (n+j*(q-2)) (iterate A j B) := by
  induction j with
  | zero => rw [zero_mul,add_zero]; exact hb
  | succ j ih =>
    rw [iterate_succ,Nat.succ_mul,← add_assoc]
    exact h.bracket hc hq ih

/-- Scaling a physical summand, in either time direction,
retains its polynomial form. -/
theorem fraction_direction {gs : List (Flow D)} {g : Flow D}
    (hs : ∀ g ∈ gs, Direction x p q g.gen) (h : Fraction gs g) :
    Direction x p q g.gen := by
  obtain ⟨f,hf,a,_,rfl⟩ := h
  exact (hs f hf).scale a

/-- Weight of each Taylor coefficient for conjugation by a
word of allowed directions. No convergence claim is involved. -/
theorem jet_weight (hc : Relation x p) (hq : 2 ≤ q)
    (gs : List (Flow D)) (hs : ∀ g ∈ gs, Direction x p q g.gen)
    (hb : Weighted x p q n B) (j : ℕ) :
    Weighted x p q (n+j*(q-2)) (jet (gs.map Flow.gen) B j) := by
  induction gs generalizing j with
  | nil =>
    cases j with
    | zero => rw [zero_mul,add_zero]; exact hb
    | succ j => exact .zero _
  | cons g gs ih =>
    rw [List.map_cons,jet]
    refine .sum _ _ fun a _ => .real ?_ _
    have ht := ih (fun f hf => hs _ (List.mem_cons_of_mem _ hf)) (j-a.val)
    have hh := (hs g List.mem_cons_self).iterated hc hq ht a.val
    rw [add_assoc,← Nat.add_mul,Nat.sub_add_cancel (by omega)] at hh
    exact hh

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
