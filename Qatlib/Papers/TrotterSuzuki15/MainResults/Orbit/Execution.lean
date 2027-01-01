/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Pulses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact pulse counts and admissibility of the physical circuit

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The full list charges every exponential in all r identical passes. -/
def sequence (ps : List (Pulse D)) (k r : ℕ) (t : ℝ) :=
  (List.replicate r ((pass ps k).map (fun p => p.act (t/r)))).flatten

/-- The number of actual gates is r times Nₚ. -/
theorem length (ps : List (Pulse D)) (k r : ℕ) (t : ℝ) :
    (sequence ps k r t).length = r*(2*ps.length*5^k) := by
  simp [sequence,pass_length,List.length_flatten]

/-- Every gate belongs to a supplied group, with time equal to a
signed coefficient times the same segment duration. -/
theorem allowed (ps : List (Pulse D)) (k r : ℕ) (t : ℝ)
    (G : Gate (Completion D)) (hg : G ∈ sequence ps k r t) :
    ∃ p ∈ ps, ∃ a : ℝ, G = p.act (a*(t/r)) := by
  obtain ⟨xs,hx,hh⟩ := List.mem_flatten.mp hg
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hh
  obtain ⟨p,hp,a,rfl⟩ := pass_member ps k q hq
  exact ⟨p,hp,a,rfl⟩

/-- Evaluating a concatenation composes the two unitary actions
without a domain restriction on the intermediate vector. -/
theorem compose (xs ys : List (Gate D)) (v : D) :
    product (xs ++ ys) v = product xs (product ys v) := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    simp only [List.cons_append,product,LinearIsometryEquiv.trans_apply,ih]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
