/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Resource accounting for parallel forward and inverse replay

[GrasslEtAl2015], Section 3.4 ([arXiv v1](https://arxiv.org/pdf/1512.04965v1#page=10)),
counts copies of a supplied reversible layered computation. Tagging each copy's
gate occurrences by its lane gives a concrete schedule for the forward and reverse
passes. A gate weight invariant under reversal counts either all occurrences or
one class of gates. The wire allocation gives each lane its own register and
reserves an extra flag.

These are schedule-level identities. The supplied operation labels and weights
are abstract, and the comparison operation has its own resource cost.
-/

namespace Qatlib.Papers.GroverAES15.ReplayResources

/-- Replicate one layer across the listed lanes. -/
def parallelLayer {G : Type} {r : ℕ} (lanes : List (Fin r)) (layer : List G) :
    List (Fin r × G) :=
  lanes.flatMap fun lane => layer.map fun gate => (lane, gate)

/-- Tag each operation with its lane and run the copies layer by layer. -/
def parallelLayers {G : Type} (r : ℕ) (layers : List (List G)) : List (List (Fin r × G)) :=
  layers.map (parallelLayer (List.finRange r))

/-- Append the reverse pass and use the same lanes for both passes. -/
def replayLayers {G : Type} (r : ℕ) (inverse : G → G) (layers : List (List G)) :
    List (List (Fin r × G)) :=
  parallelLayers r (layers ++ layers.reverse.map (List.map inverse))

/-- Sum an operation weight across one layer. -/
def layerCost {G : Type} (cost : G → ℕ) (layer : List G) : ℕ :=
  (layer.map cost).sum

/-- Sum a weight over the actual operation occurrences in every layer. -/
def scheduleCost {G : Type} (cost : G → ℕ) (layers : List (List G)) : ℕ :=
  (layers.map (layerCost cost)).sum

/-- Each lane contributes one copy of the source layer's cost. -/
private theorem layer_cost_parallel {G : Type} {r : ℕ} (lanes : List (Fin r))
    (cost : G → ℕ) (layer : List G) :
    layerCost (cost ∘ Prod.snd) (parallelLayer lanes layer) =
      lanes.length * layerCost cost layer := by
  induction lanes with
  | nil => simp [parallelLayer, layerCost]
  | cons lane rest ih =>
    change layerCost (cost ∘ Prod.snd)
        (layer.map (fun gate => (lane, gate)) ++ parallelLayer rest layer) =
      (rest.length + 1) * layerCost cost layer
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    simp only [layerCost, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    exact congrArg (fun n => (layer.map cost).sum + n) ih

/-- Parallel copies multiply the weight without changing the number of layers. -/
private theorem schedule_cost_parallel {G : Type} (r : ℕ) (cost : G → ℕ)
    (layers : List (List G)) :
    scheduleCost (cost ∘ Prod.snd) (parallelLayers r layers) = r * scheduleCost cost layers := by
  induction layers with
  | nil => simp [parallelLayers, scheduleCost]
  | cons layer rest ih =>
    change layerCost (cost ∘ Prod.snd) (parallelLayer (List.finRange r) layer) +
      scheduleCost (cost ∘ Prod.snd) (parallelLayers r rest) =
        r * (layerCost cost layer + scheduleCost cost rest)
    rw [layer_cost_parallel, List.length_finRange, ih, Nat.mul_add]

/-- An adjoint-invariant weight costs twice the number of lanes times the original cost. -/
theorem replay_cost {G : Type} (r : ℕ) (inverse : G → G) (cost : G → ℕ)
    (sameCost : ∀ gate, cost (inverse gate) = cost gate) (layers : List (List G)) :
    scheduleCost (cost ∘ Prod.snd) (replayLayers r inverse layers) =
      2 * r * scheduleCost cost layers := by
  have hcost (layer : List G) :
      layerCost cost (layer.map inverse) = layerCost cost layer := by
    simp [layerCost, List.map_map, Function.comp_def, sameCost]
  have hrev : scheduleCost cost (layers.reverse.map (List.map inverse)) =
      scheduleCost cost layers := by
    simp only [scheduleCost, List.map_map, Function.comp_def, hcost, List.map_reverse,
      List.sum_reverse]
  unfold replayLayers
  rw [schedule_cost_parallel]
  have happ (a b : List (List G)) :
      scheduleCost cost (a ++ b) = scheduleCost cost a + scheduleCost cost b := by
    simp [scheduleCost]
  rw [happ, hrev]
  rw [Nat.mul_add, Nat.mul_assoc]
  omega

/-- The forward and reverse passes occupy twice the source schedule's layer slots. -/
theorem replay_depth {G : Type} (r : ℕ) (inverse : G → G) (layers : List (List G)) :
    (replayLayers r inverse layers).length = 2 * layers.length := by
  simp only [replayLayers, parallelLayers, List.length_map, List.length_append, List.length_reverse]
  omega

/-- A lane-tagged wire, together with the separate flag represented by none. -/
abbrev ReplayWire (r s : ℕ) := Option (Fin r × Fin s)

/-- Wire addresses in different lanes are distinct. -/
theorem lane_wires_distinct {r s : ℕ} {i j : Fin r} (different : i ≠ j) (a b : Fin s) :
    (some (i, a) : ReplayWire r s) ≠ some (j, b) := by
  intro h
  exact different (congrArg Prod.fst (Option.some.inj h))

/-- The allocated wire type has one register per lane and one separate flag. -/
theorem replay_width (r s : ℕ) : Fintype.card (ReplayWire r s) = r * s + 1 := by
  simp [ReplayWire]

end Qatlib.Papers.GroverAES15.ReplayResources
