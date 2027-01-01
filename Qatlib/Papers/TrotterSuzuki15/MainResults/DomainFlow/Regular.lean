/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Block
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Jet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Common-domain differentiability and closure under active brackets
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- An operator Y has the expected strong derivative along g on
the invariant domain, including when neither generator is bounded. -/
def Compatible (g : Flow D) (Y : Operator D) : Prop :=
  ∀ v t, HasDerivAt (fun s => Y (g.act s v)) (Y (g.gen (g.act t v))) t

/-- The compatibility condition is linear in the observed operator. -/
def tests (g : Flow D) : Submodule ℝ (Operator D) where
  carrier := {Y | Compatible g Y}
  zero_mem' := by
    intro v t
    simpa only [LinearMap.zero_apply] using hasDerivAt_const t (0 : D)
  add_mem' := by
    intro Y Z hY hZ v t
    exact (hY v t).add (hZ v t)
  smul_mem' := by
    intro c Y hY v t
    exact (hY v t).const_smul c

/-- Compatibility is unchanged by real time rescaling of the group. -/
theorem Compatible.scale {g : Flow D} {Y : Operator D} (h : Compatible g Y) (a : ℝ) :
    Compatible (g.scale a) Y := by
  intro v t
  have ha := (hasDerivAt_id' t).const_mul a
  have hd := (h v (a*t)).scomp t ha
  simp only [Flow.scale,LinearMap.smul_apply]
  rw [show Y (a • g.gen (g.act (a*t) v)) = a • Y (g.gen (g.act (a*t) v))
    from map_smul (Y.restrictScalars ℝ) _ _]
  simpa only [Function.comp_def,mul_one] using hd

/-- A real linear family of observables on the common invariant
domain. Brackets with active generators stay in the family, and
each individual active group differentiates all its members. -/
structure Regular (hs : List (Flow D)) (V : Submodule ℝ (Operator D)) : Prop where
  /-- Each summand is represented. -/
  member : ∀ g ∈ hs, g.gen ∈ V
  /-- The action of every active generator by brackets is defined internally. -/
  bracket : ∀ g ∈ hs, ∀ Y ∈ V, ad g.gen Y ∈ V
  /-- A single physical group has the stated derivative on each observed orbit. -/
  derivative : ∀ g ∈ hs, V ≤ tests g

variable {hs : List (Flow D)} {V : Submodule ℝ (Operator D)} {g : Flow D} {Y : Operator D}

/-- A real rescaling in the outer slot scales the bracket. -/
theorem ad_scale (a : ℝ) (A B : Operator D) : ad (a • A) B = a • ad A B := by
  simp [ad,smul_sub]

/-- Fractional summands belong to the same linear family. -/
theorem Regular.scaled (h : Regular hs V) (hg : Fraction hs g) : g.gen ∈ V := by
  obtain ⟨f,hf,a,_,rfl⟩ := hg
  exact V.smul_mem a (h.member f hf)

/-- Fractional summands preserve the same bracket closure. -/
theorem Regular.comm (h : Regular hs V) (hg : Fraction hs g) (hy : Y ∈ V) :
    ad g.gen Y ∈ V := by
  obtain ⟨f,hf,a,_,rfl⟩ := hg
  change ad (a • f.gen) Y ∈ V
  rw [ad_scale]
  exact V.smul_mem a (h.bracket f hf Y hy)

/-- Each fractional summand has the same strong compatibility property. -/
theorem Regular.test (h : Regular hs V) (hg : Fraction hs g) (hy : Y ∈ V) :
    Compatible g Y := by
  obtain ⟨f,hf,a,_,rfl⟩ := hg
  exact Compatible.scale (h.derivative f hf hy) a

/-- Repeated brackets of the generator with any member stay in
the same real subspace. -/
theorem Regular.iterate_mem (h : Regular hs V) (hg : Fraction hs g) (hy : Y ∈ V)
    (n : ℕ) : iterate g.gen n Y ∈ V := by
  induction n with
  | zero => exact hy
  | succ n ih => rw [iterate_succ]; exact h.comm hg ih

/-- Every algebraic Taylor coefficient belongs to the declared
space of regular observables. -/
theorem Regular.jet_mem (h : Regular hs V) (xs : List (Flow D))
    (hx : ∀ g ∈ xs, Fraction hs g) (hy : Y ∈ V) (n : ℕ) :
    jet (xs.map Flow.gen) Y n ∈ V := by
  induction xs generalizing n with
  | nil => cases n with
    | zero => exact hy
    | succ => exact V.zero_mem
  | cons g xs ih =>
    rw [List.map_cons,jet]
    refine V.sum_mem fun j _ => V.smul_mem _ ?_
    exact h.iterate_mem (hx g List.mem_cons_self)
      (ih (fun f hf => hx _ (List.mem_cons_of_mem _ hf)) _) _

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
