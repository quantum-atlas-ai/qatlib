/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Logic.Equiv.Defs

/-!
# Indexed computation trees and reversible prefixes

[Vihrovs2025ComputationTrees], Section 2.2 and the padded final block in
Section 3.3. The transition interface uses reversible maps on abstract
workspace states and retains the stop index used to undo padding.
-/

@[expose] public section

namespace Qatlib.Concepts.ReversibleTree.Transitions

/-- A rooted tree given by indexed child generation, with one parent for every
non-root vertex and marked vertices restricted to leaves. -/
structure ComputationTree (V : Type) where
  root : V
  childCount : V → Nat
  child : ∀ v, Fin (childCount v) → V
  depth : V → Nat
  depthBound : Nat
  rootDepth : depth root = 0
  childDepth : ∀ v i, depth (child v i) = depth v + 1
  withinDepth : ∀ v, depth v ≤ depthBound
  parentExists : ∀ v, v ≠ root → ∃ u i, child u i = v
  childInjective : Function.Injective fun a : Σ v, Fin (childCount v) => child a.1 a.2
  transitionTime : V → Nat
  rootTime : transitionTime root = 0
  childTime : ∀ v, v ≠ root → 0 < transitionTime v
  marked : V → Bool
  markedLeaf : ∀ v, marked v = true → childCount v = 0

/-- The parent together with the input index for its child generator. -/
abbrev ChildAddress {V : Type} (tree : ComputationTree V) :=
  Σ v, Fin (tree.childCount v)

/-- The child count and mark oracles preserve the vertex label
when writing their values into the initially blank registers. -/
structure LocalOracles {V : Type} (tree : ComputationTree V) where
  count : (V × Nat) ≃ (V × Nat)
  marking : (V × Bool) ≃ (V × Bool)
  countOnBlank : ∀ v, count (v, 0) = (v, tree.childCount v)
  markOnBlank : ∀ v, marking (v, false) = (v, tree.marked v)

/-- Known times give a reversible readout on the parent and child index. -/
structure KnownTimes {V : Type} (tree : ComputationTree V) where
  timeOracle : (ChildAddress tree × Nat) ≃ (ChildAddress tree × Nat)
  timeOnBlank : ∀ a,
    timeOracle (a, 0) = (a, tree.transitionTime (tree.child a.1 a.2))

/-- Separate forward and inverse transition access is represented by
an equivalence at each address and time. Completion is only reported
at or after the actual transition time. -/
structure TransitionOracle {V : Type} (tree : ComputationTree V) (W : Type) where
  step : ChildAddress tree → Nat → W ≃ W
  workingState : ChildAddress tree → Nat → W
  blank : W
  decodeVertex : W → V
  startsBlank : ∀ address, workingState address 0 = blank
  finishesChild : ∀ address,
    decodeVertex (workingState address (tree.transitionTime (tree.child address.1 address.2))) =
      tree.child address.1 address.2
  followsStep : ∀ address t, t < tree.transitionTime (tree.child address.1 address.2) →
    step address t (workingState address t) = workingState address (t + 1)
  completion : ChildAddress tree → Nat → W → Bool
  completionOnTrace : ∀ address t,
    completion address t (workingState address t) = true ↔
      tree.transitionTime (tree.child address.1 address.2) ≤ t

/-- The first `count` steps of an indexed reversible transition. -/
def prefixAction {W : Type} (step : Nat → W ≃ W) : Nat → W ≃ W
  | 0 => Equiv.refl W
  | count + 1 => (prefixAction step count).trans (step count)

/-- The reversible prefix reproduces the certified workspace states up
to completion. -/
theorem prefix_follows_trace {V W : Type} {tree : ComputationTree V}
    (oracle : TransitionOracle tree W) (address : ChildAddress tree) (t : Nat)
    (within : t ≤ tree.transitionTime (tree.child address.1 address.2)) :
    prefixAction (oracle.step address) t (oracle.workingState address 0) =
      oracle.workingState address t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change oracle.step address t (prefixAction (oracle.step address) t
      (oracle.workingState address 0)) = oracle.workingState address (t + 1)
    rw [ih (by omega)]
    exact oracle.followsStep address t (by omega)

/-- Executing a certified prefix through the known stop index produces the child. -/
theorem completed_trace_decodes_child {V W : Type} {tree : ComputationTree V}
    (oracle : TransitionOracle tree W) (address : ChildAddress tree) :
    oracle.decodeVertex
      (prefixAction (oracle.step address) (tree.transitionTime (tree.child address.1 address.2))
        oracle.blank) = tree.child address.1 address.2 := by
  rw [← oracle.startsBlank address, prefix_follows_trace oracle address _ (Nat.le_refl _)]
  exact oracle.finishesChild address

/-- Slots after the recorded stop index apply the identity. -/
def paddedAction {W : Type} (step : Nat → W ≃ W) (stop slots : Nat) : W ≃ W :=
  prefixAction step (min stop slots)

/-- The stored stop index suffices to uncompute the whole padded block. -/
theorem padded_roundtrip {W : Type} (step : Nat → W ≃ W) (stop slots : Nat) (initial : W) :
    (paddedAction step stop slots).symm (paddedAction step stop slots initial) = initial :=
  (paddedAction step stop slots).symm_apply_apply initial

/-- A sufficiently long padded block agrees with the actual completed prefix. -/
theorem padded_action_eq_completed {W : Type} (step : Nat → W ≃ W)
    {stop slots : Nat} (fits : stop ≤ slots) :
    paddedAction step stop slots = prefixAction step stop := by
  simp [paddedAction, Nat.min_eq_left fits]

end Qatlib.Concepts.ReversibleTree.Transitions
