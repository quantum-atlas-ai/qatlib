/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Active
public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Shifted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normal form of every signed pulse word in the finite polynomial family
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

/-- The precise restriction to the two active signed flows. -/
def legal (d : ℕ) (G : Gate (Completion Packet)) :=
  Physical {A | A ∈ (summands d).map Flow.gen} G

/-- Every allowed full-space gate restricts to one of the
specified signed pulses on the common domain. -/
theorem alternatives {d : ℕ} {G : Gate (Completion Packet)} (h : legal d G) :
    ∃ t : ℝ, (∀ v : Packet, G (v : Completion Packet) =
      (translation t v : Completion Packet)) ∨
      ∀ v : Packet, G (v : Completion Packet) = ((backward d).act t v : Completion Packet) := by
  obtain ⟨X,hX,t,U,⟨hu,_,rfl⟩,_⟩ := h
  change X ∈ (summands d).map Flow.gen at hX
  simp only [summands,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hX
  refine ⟨t,?_⟩
  rcases hX with rfl|rfl
  · exact Or.inl fun v => hu.agrees v t
  exact Or.inr fun v => hu.agrees v t

/-- Appending on the right acts on the input before the
previous list, in the product convention of (3). -/
theorem append_one (w : List (Gate (Completion Packet))) (G : Gate (Completion Packet))
    (z : Completion Packet) : product (w++[G]) z = product w (G z) := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,product,LinearIsometryEquiv.trans_apply,ih]

/-- Any legal list acts by a single translation and a phase
from at most twice as many signed sample sites. The same sites
and net displacement work for all domain inputs. -/
theorem normal_form (d : ℕ) (w : List (Gate (Completion Packet)))
    (hw : ∀ G ∈ w, legal d G) :
    ∃ (l : Nodes) (s : ℝ), Light l ∧ l.length ≤ 2*w.length ∧ ∀ v : Packet,
      product w (v : Completion Packet) =
        (kick (polynomial d l) (translation s v) : Completion Packet) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨[],0,by simp [Light],by simp,fun v => ?_⟩
    have hz : kick (polynomial d []) (translation 0 v) = v := by
      apply Packet.ext
      intro x
      simp [polynomial,kick_apply]
    rw [hz]
    rfl
  | append_singleton w G ih =>
    obtain ⟨l,s,hl,hn,hp⟩ := ih fun x hx => hw x (List.mem_append_left _ hx)
    obtain ⟨t,ht|ht⟩ := alternatives (hw G (by simp))
    · refine ⟨l,s+t,hl,by simp;omega,fun v => ?_⟩
      rw [append_one,ht,hp,show translation (s+t) v = translation s (translation t v)
        from drift.add s t v]
    let m : Nodes := (s,1)::(s-t,-1)::l
    have hm : Light m := by
      intro a ha
      simp only [m,List.mem_cons] at ha
      rcases ha with rfl|rfl|ha
      · norm_num
      · norm_num
      exact hl _ ha
    refine ⟨m,s-t,hm,by simp [m];omega,fun v => ?_⟩
    have he : polynomial d m =
        polynomial d l + (taylor s (power d) - taylor (s-t) (power d)) := by
      simp only [m,polynomial,power,one_smul,neg_one_smul]
      abel
    rw [append_one,ht,hp,one_reverse,he,kick_add]

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
