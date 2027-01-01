/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Velocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stacking the algebraic generators on the common dense domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}

/-- Coordinatewise application of the algebraic generators
on the common finitely supported test space. -/
def stack (A : (n : ℕ) → Operator (Test (width n))) : Module.End ℂ Domain :=
  DFinsupp.mapRange.linearMap A

/-- The infinitesimal action has the expected component. -/
theorem stack_eval (A : (n : ℕ) → Operator (Test (width n))) (f : Domain) (n : ℕ) :
    stack A f n = A n (f n) := rfl

/-- The common test domain is invariant under every algebraic
generator, and a single-channel test remains in that channel. -/
theorem stack_one (A : (n : ℕ) → Operator (Test (width n))) (n : ℕ) (w : Test (width n)) :
    stack A (DFinsupp.single n w) = DFinsupp.single n (A n w) := by
  apply DFinsupp.ext
  intro j
  rw [stack_eval]
  by_cases h : j = n
  · subst j
    rw [DFinsupp.single_eq_same,DFinsupp.single_eq_same]
  rw [DFinsupp.single_eq_of_ne h,DFinsupp.single_eq_of_ne h,map_zero]

/-- A strongly continuous physical group with the required
generator on the common algebraic domain. -/
def Presents (X : Module.End ℂ Domain) (G : ℝ → Gate Space) :=
  (∀ z, Continuous (fun t => G t z)) ∧ (∀ z, G 0 z = z) ∧
  (∀ s t z, G (s+t) z = G s (G t z)) ∧ ∀ w, Moves G (embed w) (embed (X w))

/-- Every simultaneous group carries the specified derivative
on the entire dense common algebraic domain. -/
theorem presents (h : ∀ n, Realizes (A n) (U n)) :
    Presents (stack A) (action U) := by
  refine ⟨full_continuous (fun n => (h n).1),action_zero (fun n => (h n).2.1),
    action_add (fun n => (h n).2.2.1),fun w => (moves_iff h).mpr (fun n => ?_)⟩
  rw [embed_eval,embed_eval,stack_eval]
  exact (h n).2.2.2 _

/-- The pairing used by the adjoint graph at an isolated channel. -/
theorem channel_inner (n : ℕ) (a : Ambient) (z : Space) :
    inner ℂ (channel n a) z = inner ℂ a (z n) := by
  rw [channel,lp.singleContinuousLinearMap_apply,lp.inner_single_left]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
