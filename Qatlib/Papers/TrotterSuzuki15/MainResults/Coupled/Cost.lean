/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform pulse costs for linear combinations and changes of frame
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- A generator admits a uniform synthesis at every real time,
including negative time. -/
def Builds (S : Set (Operator D)) (n : ℕ) (X : Operator D) :=
  ∃ g : Flow D, g.gen = X ∧ ∀ t, Written S n (g.act t)

variable {S : Set (Operator D)} {n m : ℕ} {X Y : Operator D} {G : Gate D}

/-- A specified physical summand has unit cost. -/
theorem unit_cost (g : Flow D) (h : g.gen ∈ S) : Builds S 1 g.gen := by
  refine ⟨g,rfl,fun t => ⟨[g.act t],le_rfl,?_,by simp⟩⟩
  intro F hF
  rw [List.mem_singleton.mp hF]
  exact ⟨g,h,t,rfl⟩

/-- A zero generator needs no time-dependent gates. -/
theorem zero_cost (S : Set (Operator D)) (n : ℕ) : Builds S n 0 :=
  ⟨trivialFlow D,rfl,fun _ => empty_word _ _⟩

/-- Every synthesizable generator is skew on the common domain. -/
theorem Builds.skew (h : Builds S n X) : Skew X := by
  obtain ⟨g,rfl,_⟩ := h
  exact g.skew

/-- A larger cost bound preserves implementability. -/
theorem Builds.mono (h : Builds S n X) (hm : n ≤ m) : Builds S m X := by
  obtain ⟨g,rfl,hg⟩ := h
  exact ⟨g,rfl,fun t => (hg t).mono hm⟩

/-- A real scalar coefficient changes the duration but never
requires an additional pulse. -/
theorem Builds.smul (h : Builds S n X) (a : ℝ) : Builds S n (a • X) := by
  obtain ⟨g,rfl,hg⟩ := h
  exact ⟨g.scale a,rfl,fun t => hg (a*t)⟩

/-- The sum of commuting operators can be synthesized by
concatenating their lists without approximation. -/
theorem Builds.add (hx : Builds S n X) (hy : Builds S m Y) (hz : ad X Y = 0) :
    Builds S (n+m) (X+Y) := by
  obtain ⟨g,rfl,hg⟩ := hx
  obtain ⟨h,rfl,hh⟩ := hy
  exact ⟨combine g h hz,rfl,fun t => (hg t).mul (hh t)⟩

/-- A difference of commuting generators costs their combined
counts, since all signed durations are permitted. -/
theorem Builds.sub (hx : Builds S n X) (hy : Builds S m Y) (hz : ad X Y = 0) :
    Builds S (n+m) (X-Y) := by
  have hn : Builds S m (-Y) := by simpa only [neg_one_smul] using hy.smul (-1)
  rw [sub_eq_add_neg]
  exact hx.add hn (by rw [map_neg,hz,neg_zero])

/-- A finite family of commuting generators, each at the same
uniform cost, contributes at most the cardinality times this cost. -/
theorem builds_sum {I : Type} (s : Finset I) (F : I → Operator D)
    (h : ∀ i ∈ s, Builds S n (F i)) (hc : ∀ i ∈ s, ∀ j ∈ s, ad (F i) (F j) = 0) :
    Builds S (s.card*n) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact zero_cost _ _
  | @insert a s ha ih =>
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem ha,Finset.sum_insert ha,Nat.succ_mul,Nat.add_comm]
    apply (h a (Finset.mem_insert_self _ _)).add hs
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi =>
      hc a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)

/-- A change of frame of cost m adds at most 2m pulses. Both
the forward and reverse frame changes are charged. -/
theorem Builds.frame (hx : Builds S n X) (hg : Written S m G)
    (he : ∀ v, G (X v) = Y (G v)) : Builds S (m+n+m) Y := by
  obtain ⟨g,rfl,hg'⟩ := hx
  exact ⟨inFrame g G Y he,rfl,fun t => (hg.mul (hg' t)).mul hg.inverse⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
